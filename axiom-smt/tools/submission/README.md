---
type: sop
---

# Build an SMT-COMP submission archive

The solver maintainer prepares a reviewed source checkout, its revision, an offline prover toolchain, and an unused
output directory. Run the builder inside that toolchain; it needs Python 3.11 or newer, Cargo, taskset, ldd, and
readelf. The toolchain must target x86-64 GNU/Linux. No network access is used.

1. Regenerate [THIRD-PARTY-NOTICES.txt](THIRD-PARTY-NOTICES.txt) with
   `python3 /ABSOLUTE/CHECKOUT/axiom-smt/tools/submission/notices.py --source-dir /ABSOLUTE/CHECKOUT/axiom-smt --output /ABSOLUTE/CHECKOUT/axiom-smt/tools/submission/THIRD-PARTY-NOTICES.txt`.
   The generator uses locked, offline Cargo metadata and checksum-verified cached crate archives. It inventories every
   locked external package, including build and target-specific packages, without copying author metadata. Missing
   archives, graph differences, missing license declarations or missing notice files stop generation. The file records
   declared license expressions, upstream notice hashes, and verbatim upstream license and copyright texts. Upstream
   legal attributions are retained; package author metadata is excluded. Review redistribution obligations separately
   before distribution.
2. Review [system-description.md](system-description.md) and its two-page [PDF](system-description.pdf). Keep the PDF
   synchronized with its source. Complete the required author/affiliation and website fields before submission. Review
   the archive's [LICENSE](LICENSE) slot: it is explicitly a placeholder, not a grant. The developer chooses terms that
   permit both public redistribution and free academic evaluation; neither permission replaces the other. Third-party
   terms remain independently applicable, including native libraries outside Cargo.lock.
3. Regenerate [participations.json](participations.json) and its [evidence table](participations-evidence.tsv) with
   [participations.py](participations.py) using the command below. The generator probes every official track/logic pair
   with packaged binaries, replays each applicable organizer CI fixture, and checks up to ten selection files per pair
   with a twenty-second solver limit. Model Validation SAT responses require Dolmen acceptance; Unsat Core UNSAT
   responses require a well-formed core containing only source assertion names. A core that cvc5 finds satisfiable
   excludes the pair; an unconfirmed core remains entered with a warning and an unconfirmed-response count. Files
   without a declared status use cvc5 as the reference. Core subsets use single-query reference mode, with a five-minute
   retry when the twenty-second check is undecided. Unconfirmed decided responses receive a five-minute cvc5 retry, then
   a five-minute Z3 check when supplied. Inspect excluded pairs and the added/removed entries in the output evidence.
   The `provisional` field stays true; entries require developer review. Admitted logics can contain fragments that
   return `unknown`; membership does not claim complete decision support.
4. Use the generator's `package-final` directory for the archive with validated binaries and generated metadata. For
   separate packaging, [build.py](build.py) accepts absolute `--source-dir` (the checkout's `axiom-smt` directory),
   `--target-dir`, and `--output` paths, plus `--commit` and `--cores`. The caller supplies the prepared revision; the
   builder records that label and hashes the solver source. It does not inspect history or verify the label against it.
5. Inspect `axiom-smt.tar.gz`, `axiom-smt.json`, and `archive-sha256.json` in the output. The archive contains both
   release binaries, the GNU loader and transitive shared libraries, five executable launchers, participation data, a
   build receipt, the system-description source and PDF, dependency notices, the LICENSE slot, and hashes of every
   payload file except the hash manifest itself. Incremental uses the default binary. Single Query, Model Validation,
   Unsat Core, and Parallel use the certify binary.
6. Replace the five developer placeholder groups: contributors, contact, website, system description, and archive URL.
   Keep the archive hash from the build. No actual contact address is supplied by the builder. Validate the JSON against
   the official 2026 schema and test each participation in the organizers' Ubuntu 24.04 environment before submitting.
   `final` remains false; publishing and distribution terms are separate maintainer actions.

The root JSON command selects Parallel. Other participations select their own launcher. Each launcher computes its
archive directory, invokes the bundled loader with only bundled libraries, and forwards arguments unchanged to the
appropriate `--competition` profile. The runner appends the benchmark filename.

## Rebuild the system description PDF

Use the offline toolchain's Python with `markdown_it`, Pango's `pango-view`, and Poppler's `pdfinfo` and `pdfunite`. Set
`DESCRIPTION` to the absolute path of `system-description.md`, `DESCRIPTION_BUILD` to an absolute scratch directory, and
`DESCRIPTION_PANGO`, `DESCRIPTION_PDFINFO` and `DESCRIPTION_PDFUNITE` to the absolute executable paths. The source
contains exactly one explicit page break. This renderer keeps that two-page layout, checks that both text layouts fit
A4, and writes the adjacent PDF only after both pages render. Keep the identity and license fields as placeholders until
the developer supplies them.

```sh
python3 - "$DESCRIPTION" "$DESCRIPTION_BUILD" "$DESCRIPTION_PANGO" "$DESCRIPTION_PDFINFO" "$DESCRIPTION_PDFUNITE" <<'PY'
from html import escape
from pathlib import Path
import re
import subprocess
import sys
from markdown_it import MarkdownIt

source, work, pango, pdfinfo, pdfunite = map(Path, sys.argv[1:])
if not all(path.is_absolute() for path in (source, work, pango, pdfinfo, pdfunite)):
    raise ValueError("all description paths must be absolute")
work.mkdir(parents=True, exist_ok=True)
pages, heading, row, headers, header = [[]], None, None, [], False
tags = {"strong_open": "<b>", "strong_close": "</b>", "em_open": "<i>", "em_close": "</i>"}

def inline(token):
    result = []
    for child in token.children:
        if child.type in tags:
            result.append(tags[child.type])
        elif child.type in ("softbreak", "hardbreak"):
            result.append(" ")
        elif child.type == "code_inline":
            result.append("<tt>" + escape(child.content) + "</tt>")
        elif child.type == "text":
            result.append(escape(child.content))
        else:
            raise ValueError("unsupported inline token: " + child.type)
    return "".join(result)

for token in MarkdownIt("commonmark", {"html": True}).enable("table").parse(source.read_text()):
    if token.type == "html_block" and 'class="page"' in token.content:
        pages.append([])
    elif token.type == "heading_open":
        heading = token.tag
    elif token.type == "heading_close":
        heading = None
    elif token.type == "thead_open":
        header = True
    elif token.type == "thead_close":
        header = False
    elif token.type == "tr_open":
        row = []
    elif token.type == "tr_close":
        if header:
            headers = row
        else:
            pages[-1].append("<b>" + row[0] + "</b>: " +
                "; ".join(label + ": " + value for label, value in zip(headers[1:], row[1:], strict=True)))
        row = None
    elif token.type == "inline":
        text = inline(token)
        if row is not None:
            row.append(text)
        elif heading:
            size = 17408 if heading == "h1" else 11264
            pages[-1].append('<span size="' + str(size) + '"><b>' + text + "</b></span>")
        else:
            pages[-1].append(text)
if len(pages) != 2 or not all(pages):
    raise ValueError("description must contain exactly two nonempty pages")
rendered = []
for number, blocks in enumerate(pages, 1):
    markup = work / ("page-" + str(number) + ".pango")
    markup.write_text("\n\n".join(blocks))
    measured = work / ("page-" + str(number) + "-measure.pdf")
    command = [str(pango), "--no-display", "--markup", "--font=DejaVu Serif 10",
               "--width=510", "--margin=42", "--dpi=72", str(markup)]
    subprocess.run(command + ["--output=" + str(measured)], check=True)
    info = subprocess.check_output([str(pdfinfo), str(measured)], text=True)
    match = re.search(r"Page size:\s+([\d.]+) x ([\d.]+)", info)
    if match is None or float(match[1]) > 595.3 or float(match[2]) > 842:
        raise ValueError("page exceeds A4; shorten the source")
    page = work / ("page-" + str(number) + ".pdf")
    subprocess.run(command + ["--height=758", "--output=" + str(page)], check=True)
    rendered.append(str(page))
subprocess.run([str(pdfunite), *rendered, str(source.with_suffix(".pdf"))], check=True)
print(subprocess.check_output([str(pdfinfo), str(source.with_suffix(".pdf"))], text=True))
PY
```

Check that `pdfinfo` reports two A4 pages, extract text to verify content, and inspect both rendered pages for clipping
or unreadable text. An overflow stops the build; shorten the description instead of reducing the font.

## Re-derive participations

The generator needs rootless Podman, the cached Ubuntu rootfs and fixture evidence from the submission packaging
verification, the official selection manifest and adjacent inputs, the scrambler, Dolmen, and cvc5. It uses private
container state, disables container networking, and mounts only the package and inputs read-only. Run it inside the
offline toolchain with absolute paths:

```sh
python3 /ABSOLUTE/CHECKOUT/axiom-smt/tools/submission/participations.py \
  --source-dir /ABSOLUTE/CHECKOUT/axiom-smt \
  --target-dir /ABSOLUTE/CHECKOUT/axiom-smt/target/submission \
  --output /ABSOLUTE/EVIDENCE/derivation \
  --container-state /ABSOLUTE/CHECKOUT/.submission-container \
  --prior-evidence /ABSOLUTE/EVIDENCE/submitpkg1-out \
  --selection-manifest /ABSOLUTE/SELECTION/selection-manifest.json \
  --scrambler /ABSOLUTE/TOOLS/scrambler \
  --dolmen /ABSOLUTE/TOOLS/dolmen \
  --reference /ABSOLUTE/TOOLS/cvc5 \
  --z3 /ABSOLUTE/TOOLS/z3-bin \
  --commit PREPARED_HEXADECIMAL_REVISION --cores ASSIGNED_CPUS
```

The prior evidence directory contains `ubuntu24.04-rootfs.tar`, `logs/official-ci-replay.json`, and
`benchmarks/official-ci/`. The generator builds with [build.py](build.py) unless `--package` names an existing archive.
It verifies the prepared revision label, solver source hashes, and payload hashes before probing. Competition errors
hide diagnostic detail; an ordinary-protocol probe of the same build identifies unsupported-logic errors. The generator
verifies the original CI fixture bytes and extends their track/status templates to each new candidate logic. Official CI
tests SQ with SAT and UNSAT fixtures, MV with SAT fixtures, and skips the other three tracks. CI requires the expected
answer exactly: an `unknown` response fails these fixtures even though it is sound.

The output contains per-cell commands and raw responses, validation results, the participation delta, and a final
archive with the generated configuration and the same frozen binaries. Wrong answers, protocol errors, fixture failures,
invalid models, and missing, malformed, foreign-name or reference-satisfiable cores after UNSAT exclude a pair. A core
reference that returns unknown, times out or fails leaves the pair entered with an unconfirmed-response count and a
`core unconfirmed by reference` warning. A decided answer without a reference verdict also remains entered. Preparation
failures are harness warnings and leave the pair entered when its remaining checks pass. A timeout or an `unknown`
response does not assert a logical answer. Artifact refusal after `unknown` supplies no model or core. Inspect every
exclusion and warning before developer review; the generator does not fix solver findings.

Input preparation has a separate five-minute cap for large Incremental files. Prepared scripts stay in raw files; the
JSON logs record their hashes and paths. This preparation limit does not extend the twenty-second solver screen. The
evidence table distinguishes selected inputs from executed solver runs when preparation fails.

Use an unused output directory. After an interrupted run, `--resume` reuses results only when command, input, binary,
rootfs, and saved-output hashes match. Missing or truncated logs force a rerun. A different final package requires an
unused output directory. Configuration publication follows validation and final packaging. Run
[test_participations.py](test_participations.py) alongside the existing builder tests with an absolute writable
`TMPDIR`. For a bounded policy refresh, repeat `--only TRACK:LOGIC` with `--resume`. The generator requires complete
evidence with matching frozen inputs for other cells. Preserve the previous final package elsewhere before refreshing
its metadata.

For a bounded solver revision refresh, add `--refresh` to `--only` and `--resume`. Copy the complete earlier evidence
and per-cell results into an unused output directory, leaving its unpacked and final package directories absent. Keep
the earlier package and raw logs at their original paths. The generator requires the same rootfs, official divisions,
selection manifest, CI source pins, and fixture coverage. Refreshed cells use the new package; retained cells keep their
original embedded command identities. The output's top-level identity describes the new package. This mixed evidence
supports a bounded review; regenerate all cells without `--only` for a single-revision submission freeze. An existing
final archive must match both participation data and the current binary receipt.

For `build.py`, the output directory must not exist. The builder refuses missing or empty documents, an invalid PDF
header, and notices whose recorded lockfile hash differs from Cargo.lock. It packages the reviewed documents; it does
not regenerate the PDF, select distribution terms, or certify legal compliance. A configuration, document, build, or
dependency error stops packaging. Packaging failures remove the incomplete output; existing output is preserved. Correct
the cause and rerun with an unused directory. Tar entries, ordering, ownership, permissions, and gzip timestamps are
deterministic for identical payload bytes. The build receipt includes compiler versions and binary hashes; identical
source alone does not pin the toolchain.

Run [test_build.py](test_build.py) and [test_notices.py](test_notices.py) with `TMPDIR` set to an absolute writable
scratch directory. They check track/build binding, launchers, library and document refusals, locked notice provenance,
deterministic archiving, hashes, and failure cleanup. Existing submission metadata keeps the description URL as a
developer placeholder; the packaged PDF does not choose its eventual public URL.
