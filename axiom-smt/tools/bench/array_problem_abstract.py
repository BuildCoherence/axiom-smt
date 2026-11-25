#!/usr/bin/env python3
"""Preserve constant-array constructors and their admission roles.

The pinned reference representation stays unchanged. Chain inputs use this
builder so a constructor is never replaced by an unconstrained array constant.
"""
import argparse
from pathlib import Path
import array_reference_vectors as reference


class Builder(reference.abstract.Builder):
    def __init__(self, text):
        super().__init__(text)
        self.constructors = {}

    def _reg_const(self, type_term):
        key = reference.reader.canon(type_term)
        self.reg_sort(type_term)
        if key not in self.constructors:
            self.constructors[key] = "kon_%d" % len(self.constructors)
        return self.constructors[key]

    def xform(self, term):
        if (isinstance(term, list) and len(term) == 2
                and isinstance(term[0], list) and len(term[0]) == 3
                and term[0][:2] == ["as", "const"]):
            return [self._reg_const(term[0][2]), self.xform(term[1])]
        return super().xform(term)

    def build(self):
        text, roles = super().build()
        known = set(self.orig_sorts) | set(self.const_types)
        if set(self.constructors.values()) & known:
            raise ValueError("constructor name clash")
        declarations = []
        for key, name in self.constructors.items():
            element = reference.abstract.emit(self.xform(self.sort_forms[key][2]))
            declarations.append("(declare-fun %s (%s) %s)" % (name, element, self.names[key]))
        lines = text.splitlines()
        position = next(i for i, line in enumerate(lines)
                        if line.startswith("(assert") or line == "(check-sat)")
        lines[position:position] = declarations
        rows = []
        for key, line in zip(self.sort_forms, roles.splitlines()):
            rows.append(line + "\t" + self.constructors.get(key, "none"))
        return "\n".join(lines) + "\n", "\n".join(rows) + "\n"


def build_abstract(original, destination):
    original, destination = Path(original), Path(destination)
    destination.mkdir(parents=True, exist_ok=True)
    text, roles = Builder(original.read_text()).build()
    abstract = destination / original.name
    role_path = abstract.with_suffix(".roles")
    abstract.write_text(text)
    role_path.write_text(roles)
    return abstract, role_path


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("original")
    parser.add_argument("--out-dir", required=True)
    args = parser.parse_args()
    build_abstract(args.original, args.out_dir)
