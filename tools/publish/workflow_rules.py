#!/usr/bin/env python3
"""Check the repository's hosted workflow boundary."""

import argparse
from pathlib import Path
import re
import sys

import yaml


HOSTED_RUNNERS = frozenset(("ubuntu-24.04", "ubuntu-22.04", "ubuntu-latest",
                            "windows-2022", "windows-2025", "windows-latest",
                            "macos-14", "macos-15", "macos-latest"))
ACTION = re.compile(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_./-]+)?@[0-9a-fA-F]{40}")
FORBIDDEN_EVENTS = frozenset(("pull_request_target", "workflow_run"))
FULL_CONDITION = "${{ needs.decision.outputs.mode == 'full' }}"
HEAVY_JOBS = frozenset(("clippy", "archive", "test", "account"))
WEEKLY_CRON = "27 4 * * 2"
FAULT_LANE = "tools/publish/ci_checks.py faults"
BV_PRODUCTS = {"plain": "test_bv_product.BvProductTests.test_default_product_executes_private_bv_path",
               "certify": "test_bv_product.BvProductTests.test_certify_product_executes_checked_bv_path"}


class RulesError(ValueError):
    pass


class WorkflowLoader(yaml.BaseLoader):
    def compose_node(self, parent, index):
        if self.check_event(yaml.AliasEvent):
            raise RulesError("workflow aliases are unsupported")
        return super().compose_node(parent, index)


def mapping(loader, node):
    result = {}
    for key_node, value_node in node.value:
        key = loader.construct_object(key_node)
        if not isinstance(key, str) or key in result or key == "<<":
            raise RulesError("duplicate or unsupported workflow key")
        result[key] = loader.construct_object(value_node)
    return result


WorkflowLoader.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, mapping)


def load(path):
    try:
        result = yaml.load(path.read_text(), Loader=WorkflowLoader)
    except (yaml.YAMLError, UnicodeError) as error:
        raise RulesError("invalid workflow YAML") from error
    if not isinstance(result, dict):
        raise RulesError("workflow must be a mapping")
    return result


def contains(value, needle):
    if isinstance(value, str):
        return needle in value
    if isinstance(value, dict):
        return any(contains(key, needle) or contains(item, needle) for key, item in value.items())
    if isinstance(value, list):
        return any(contains(item, needle) for item in value)
    return False


def permissions(value):
    return isinstance(value, dict) and all(key == "contents" and item == "read"
                                            for key, item in value.items())


def dependencies(value: object) -> list[str] | None:
    value = [value] if isinstance(value, str) else value
    if (not isinstance(value, list) or any(not isinstance(item, str) or not item for item in value)
            or len(value) != len(set(value))):
        return None
    return value


def check(path):
    workflow = load(path)
    errors = []
    events = workflow.get("on")
    if isinstance(events, str):
        events = [events]
    valid_events = (isinstance(events, (dict, list)) and bool(events)
                    and all(isinstance(event, str) and event for event in events))
    if not valid_events:
        errors.append("missing or invalid workflow events")
    elif any(event in FORBIDDEN_EVENTS for event in events):
        errors.append("forbidden workflow event")
    if workflow.get("permissions") != {"contents": "read"}:
        errors.append("top-level permissions must be contents: read")
    jobs = workflow.get("jobs")
    if not isinstance(jobs, dict) or not jobs:
        return errors + ["missing jobs"]
    tiered = path.stem == "ci" and "decision" in jobs
    outside = {key: value for key, value in workflow.items() if key != "jobs"}
    if contains(outside, "DENY_TERMS"):
        errors.append("private terms outside scan job")
    for name, job in jobs.items():
        if not isinstance(job, dict):
            errors.append(f"{name}: job must be a mapping")
            continue
        runner = job.get("runs-on")
        if not isinstance(runner, str) or runner not in HOSTED_RUNNERS:
            errors.append(f"{name}: runner must be one allowed GitHub-hosted label")
        decision_access = (tiered and name == "decision"
                           and job.get("permissions") == {"contents": "read", "actions": "read"})
        if "permissions" in job and not permissions(job["permissions"]) and not decision_access:
            errors.append(f"{name}: broader job permissions")
        allowed_scan = path.stem == "publication" and name == "scan"
        if not allowed_scan and contains(job, "DENY_TERMS"):
            errors.append(f"{name}: private terms outside scan job")
        if name == "scan" and contains(job, "DENY_TERMS") and job.get("name") != "scan":
            errors.append("scan: display name must be scan")
        if "uses" in job:
            errors.append(f"{name}: reusable jobs are unsupported")
        steps = job.get("steps")
        if not isinstance(steps, list) or not steps:
            errors.append(f"{name}: missing steps")
            continue
        for step in steps:
            if not isinstance(step, dict):
                errors.append(f"{name}: invalid step")
            elif "uses" in step:
                action = str(step["uses"])
                if not ACTION.fullmatch(action):
                    errors.append(f"{name}: action must use a full commit SHA")
                if "nscloud-cache-action" in action.lower():
                    errors.append(f"{name}: nscloud-cache-action is forbidden")
    aggregate = path.stem
    if aggregate in ("ci", "publication"):
        final = jobs.get(aggregate, {})
        needed = dependencies(final.get("needs", []))
        if (final.get("name") != aggregate or needed is None or set(needed) != set(jobs) - {aggregate}
                or final.get("if") not in ("always()", "${{ always() }}")):
            errors.append("aggregate must always depend on every job")
        for name, job in jobs.items():
            conditional_full = (tiered and name in HEAVY_JOBS and isinstance(job, dict)
                                and job.get("if") == FULL_CONDITION)
            if name != aggregate and isinstance(job, dict) and "if" in job and not conditional_full:
                errors.append(f"{name}: job-level conditions are forbidden")
        expected_events = ({"push", "schedule", "workflow_dispatch"} if tiered else
                           {"push", "pull_request"})
        if (not isinstance(events, dict) or set(events) != expected_events
                or events.get("push") != {"branches": ["relay/*"]}):
            errors.append("tiered CI triggers must cover relay pushes, weekly schedule and dispatch" if tiered else
                          "workflow triggers must cover only relay pushes and pull requests")
        if tiered:
            if set(jobs) != {"decision", "checks", "clippy", "archive", "test", "account", "python", "ci"}:
                errors.append("tiered CI requires the complete fast and full job graph")
            decision_job = jobs["decision"] if isinstance(jobs["decision"], dict) else {}
            if decision_job.get("permissions") != {"contents": "read", "actions": "read"}:
                errors.append("decision must have only contents: read and actions: read")
            event_map = events if isinstance(events, dict) else {}
            if (event_map.get("schedule") != [{"cron": WEEKLY_CRON}]
                    or event_map.get("workflow_dispatch") != {}):
                errors.append("tiered CI requires the weekly schedule and full on-demand dispatch")
            for name in HEAVY_JOBS:
                job = jobs.get(name, {})
                job = job if isinstance(job, dict) else {}
                needed = dependencies(job.get("needs", []))
                if job.get("if") != FULL_CONDITION or needed is None or "decision" not in needed:
                    errors.append(f"{name}: full jobs must depend on the decision and its exact full condition")
            clippy = jobs["clippy"] if isinstance(jobs.get("clippy"), dict) else {}
            if not contains(clippy.get("steps"), FAULT_LANE):
                errors.append("clippy: the job must run the fault-injection lane")
            rows = clippy.get("strategy", {}).get("matrix", {}).get("include", [])
            if {row["feature"]: row["bv_test"] for row in rows if row.get("bv_test")} != BV_PRODUCTS:
                errors.append("clippy: each BV product row must run its own product test")
            for name in ("checks", "python"):
                job = jobs.get(name, {})
                needed = dependencies(job.get("needs", [])) if isinstance(job, dict) else None
                if needed is None or "decision" not in needed:
                    errors.append(f"{name}: fast jobs must depend on the decision")
        if contains(events, "paths"):
            errors.append("path filters are forbidden")
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    args = parser.parse_args()
    failures = 0
    paths = sorted((args.root / ".github/workflows").glob("*.y*ml"))
    if not paths:
        raise RulesError("no workflows found")
    for path in paths:
        for error in check(path):
            print(f"{path.name}: {error}")
            failures += 1
    print(f"workflow rules: files {len(paths)} failures {failures}")
    return bool(failures)


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, RulesError) as error:
        print(f"workflow rules: {error}", file=sys.stderr)
        raise SystemExit(1)
