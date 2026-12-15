#!/usr/bin/env python3
"""Checks of the Core definition against the Isabelle theories.

Run by `make check` from docs/core-spec, after the document is built.

(a) Every name quoted from the theories exists there. The names are the
    arguments of \\isa{..}, \\fn{..}, the first argument of \\fld{..}{..},
    the second argument of \\corr and \\corrfn, and the pair of \\isain{name}{Theory}
    and of \\corrthm{label}{name}{Theory} (the name must be defined in that
    theory).
(b) Every constructor of the datatypes of the syntax, of values and of
    the state is
    named somewhere in the document. A datatype listed in
    check/pending.txt is exempt (the chapter that covers it is not
    written yet); the file is empty when the document is finished.
(c) Every rule of the document (\\Rule{name}..) has exactly one row in the
    correspondence table (\\corr{name}..), and the other way round; the
    same for the index of rules (\\idxrule{name}); every \\rref{name}
    names a rule.
(d) The LaTeX log has no undefined reference, no multiply defined label
    and no box that is overfull by more than a few points.
"""

import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DOC = os.path.dirname(HERE)
ISABELLE = os.path.normpath(os.path.join(DOC, "..", "..", "isabelle"))
LOG = os.path.join(DOC, "build", "core-spec.log")
OVERFULL_LIMIT_PT = 3.0

COVERED_DATATYPES = [
    "CoreType", "CorePattern", "CoreTerm", "CoreStatement",
    "CoreValue", "CoreUnop", "CoreBinop", "LValuePath", "DecreasesEntry",
]

COMMANDS = (
    "definition|fun|function|primrec|abbreviation|lemma|theorem|corollary|"
    "datatype|record|type_synonym|inductive|locale|lemmas|consts|"
    "partial_function|nominal_datatype"
)
NAME = r"[A-Za-z][A-Za-z0-9_']*"
CONTINUE = {"and", "where", "for", "fixes", "assumes", "shows", "obtains", "defines"}


def strip_comments(text):
    """Remove (* ... *) comments, which may nest."""
    out = []
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        if text.startswith("(*", i):
            depth += 1
            i += 2
        elif text.startswith("*)", i) and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            i += 1
    return "".join(out)


def theory_names(text):
    """The names a theory text defines, and its datatypes' constructors."""
    names = set()
    ctors = {}
    text = strip_comments(text)
    # Formal comments, which may stand before a constructor of a datatype.
    text = re.sub(r"\\<comment>\s*\\<open>.*?\\<close>", " ", text, flags=re.S)
    lines = text.split("\n")
    head = re.compile(r"^(%s)\b\s*(?:\([^)]*\)\s*)?(.*)$" % COMMANDS)
    i = 0
    while i < len(lines):
        line = lines[i]
        m = head.match(line)
        if not m:
            i += 1
            continue
        cmd, rest = m.group(1), m.group(2)
        # The block of the command: up to the next line that starts a new
        # outer command (a lower-case word in column 0 that is not one of
        # the words that continue a definition or a statement).
        j = i + 1
        block = [rest]
        while j < len(lines):
            mm = re.match(r"[a-z_]+", lines[j])
            if mm and mm.group(0) not in CONTINUE:
                break
            block.append(lines[j])
            j += 1
        body = "\n".join(block)
        if cmd in ("datatype", "record", "type_synonym"):
            # Skip type parameters: 'a, ('a, 'b).
            decl = re.sub(r"^\s*(\([^)]*\)|'[a-z]+)\s*", "", rest)
            mm = re.match(NAME, decl)
            tyname = mm.group(0) if mm else None
            if tyname:
                names.add(tyname)
            if cmd == "datatype" and tyname:
                noq = re.sub(r'"[^"]*"', " ", body)
                eq = noq.find("=")
                cs = []
                if eq >= 0:
                    for alt in noq[eq + 1:].split("|"):
                        mm = re.match(r"\s*(%s)" % NAME, alt)
                        if mm:
                            cs.append(mm.group(1))
                # Mutually recursive datatypes ("and Name = ...") are not
                # used by the theories this document covers.
                ctors[tyname] = cs
                names.update(cs)
            if cmd == "record":
                for mm in re.finditer(r"^\s*(%s)\s*::" % NAME, body, re.M):
                    names.add(mm.group(1))
        else:
            mm = re.match(NAME, rest)
            if mm:
                names.add(mm.group(0))
            # "and name ::" (mutual recursion), "and name:" / "and name [..]:",
            # and the named parts of a statement ("shows name:").
            for mm in re.finditer(
                    r"^\s*(?:and|shows)\s+(%s)\s*(?:::|\[[^\]]*\]\s*:|:)" % NAME, body, re.M):
                names.add(mm.group(1))
        i = j
    return names, ctors


def load_theories():
    by_theory = {}
    all_names = set()
    all_ctors = {}
    for root, _dirs, files in os.walk(ISABELLE):
        if os.sep + "export" in root:
            continue
        for f in files:
            if not f.endswith(".thy"):
                continue
            with open(os.path.join(root, f), encoding="utf-8") as fh:
                names, ctors = theory_names(fh.read())
            by_theory.setdefault(f[:-4], set()).update(names)
            all_names.add(f[:-4])
            all_names |= names
            all_ctors.update(ctors)
    return by_theory, all_names, all_ctors


def braced(text, pos):
    """The contents of the {..} group that starts at text[pos]."""
    assert text[pos] == "{"
    depth = 0
    for k in range(pos, len(text)):
        if text[k] == "{":
            depth += 1
        elif text[k] == "}":
            depth -= 1
            if depth == 0:
                return text[pos + 1:k], k + 1
    raise ValueError("unbalanced braces")


def macro_args(text, macro, nargs):
    """All argument tuples of \\macro{..}{..} in text."""
    res = []
    for m in re.finditer(r"\\%s(?![A-Za-z])\s*\{" % macro, text):
        pos = m.end() - 1
        args = []
        try:
            for _ in range(nargs):
                while pos < len(text) and text[pos] in " \n\t":
                    pos += 1
                if pos >= len(text) or text[pos] != "{":
                    raise ValueError
                arg, pos = braced(text, pos)
                args.append(arg)
        except ValueError:
            continue
        res.append(tuple(args))
    return res


def unescape(name):
    return name.replace("\\_", "_").replace("\\allowbreak", "").strip()


def main():
    errors = []
    by_theory, all_names, all_ctors = load_theories()

    tex = {}
    for f in sorted(os.listdir(DOC)):
        if f.endswith(".tex"):
            with open(os.path.join(DOC, f), encoding="utf-8") as fh:
                # Drop TeX comments.
                tex[f] = re.sub(r"(?<!\\)%.*", "", fh.read())

    quoted = {}   # name -> first file

    def note(name, f):
        name = unescape(name)
        if "#" in name:      # a macro definition, not a use
            return
        quoted.setdefault(name, f)

    rules = {}
    corrs = {}
    idxs = {}
    for f, text in tex.items():
        for (a,) in macro_args(text, "isa", 1):
            note(a, f)
        for (a,) in macro_args(text, "fn", 1):
            note(a, f)
        for (a, _b) in macro_args(text, "fld", 2):
            note(a, f)
        pairs = macro_args(text, "isain", 2)
        pairs += [(a, thy) for (_l, a, thy) in macro_args(text, "corrthm", 3)]
        for (a, thy) in pairs:
            a, thy = unescape(a), unescape(thy)
            if "#" in a:
                continue
            note(a, f)
            if thy not in by_theory:
                errors.append("%s: no theory %s.thy (for %s)" % (f, thy, a))
            elif a not in by_theory[thy]:
                errors.append("%s: %s is not defined in %s.thy" % (f, a, thy))
        for (r, _p, _c) in macro_args(text, "Rule", 3):
            if "#" in r:
                continue
            rules.setdefault(r, []).append(f)
        for (r,) in macro_args(text, "idxrule", 1):
            if "#" not in r:
                idxs.setdefault(r, []).append(f)
        for (r, c, _cl) in macro_args(text, "corr", 3):
            if "#" in r:
                continue
            corrs.setdefault(r, []).append(f)
            note(c, f)
        for (_n, c, _w) in macro_args(text, "corrfn", 3):
            if "#" in c:
                continue
            note(c, f)

    # (a)
    for name in sorted(quoted):
        if name not in all_names:
            errors.append("%s: `%s' is not defined in the theories"
                          % (quoted[name], name))

    # (b)
    pending = set()
    ppath = os.path.join(HERE, "pending.txt")
    if os.path.exists(ppath):
        with open(ppath) as fh:
            pending = {l.strip() for l in fh if l.strip() and not l.startswith("#")}
    for dt in COVERED_DATATYPES:
        if dt not in all_ctors:
            errors.append("datatype %s was not found in the theories" % dt)
            continue
        missing = [c for c in all_ctors[dt] if c not in quoted]
        if missing and dt not in pending:
            errors.append("constructors of %s not named in the document: %s"
                          % (dt, ", ".join(missing)))
        if not missing and dt in pending:
            errors.append("%s is fully covered: remove it from check/pending.txt" % dt)

    # (c)
    for r, fs in sorted(rules.items()):
        if len(fs) > 1:
            errors.append("rule %s is defined %d times (%s)" % (r, len(fs), ", ".join(fs)))
        if r not in corrs:
            errors.append("rule %s (%s) has no row in the correspondence table" % (r, fs[0]))
    for r, fs in sorted(corrs.items()):
        if len(fs) > 1:
            errors.append("rule %s has %d rows in the correspondence table" % (r, len(fs)))
        if r not in rules:
            errors.append("correspondence row %s: there is no such rule" % r)

    for r, fs in sorted(rules.items()):
        if r not in idxs:
            errors.append("rule %s (%s) is not in the index of rules" % (r, fs[0]))
    for r, fs in sorted(idxs.items()):
        if len(fs) > 1:
            errors.append("rule %s is %d times in the index of rules" % (r, len(fs)))
        if r not in rules:
            errors.append("index of rules, %s: there is no such rule" % r)

    # Every reference to a rule names a rule.
    for f, text in tex.items():
        for (r,) in macro_args(text, "rref", 1):
            if "#" not in r and r not in rules:
                errors.append("%s: \\rref{%s}: there is no such rule" % (f, r))

    # (d)
    if not os.path.exists(LOG):
        errors.append("no LaTeX log at %s: build the document first" % LOG)
    else:
        with open(LOG, encoding="latin-1") as fh:
            log = fh.read()
        for m in re.finditer(r"LaTeX Warning: (Reference|Hyper reference|Citation) `([^']*)'"
                             r"[^\n]*undefined", log):
            errors.append("undefined reference: %s" % m.group(2))
        for m in re.finditer(r"LaTeX Warning: Label `([^']*)' multiply defined", log):
            errors.append("multiply defined label: %s" % m.group(1))
        for m in re.finditer(r"destination with the same identifier \(name\{([^}]*)\}\)", log):
            errors.append("duplicate link target: %s" % m.group(1))
        for m in re.finditer(r"Overfull \\hbox \(([0-9.]+)pt too wide\)([^\n]*)", log):
            if float(m.group(1)) > OVERFULL_LIMIT_PT:
                errors.append("overfull box, %spt%s" % (m.group(1), m.group(2)))

    nrules = len(rules)
    print("names quoted from the theories: %d; rules: %d; pending datatypes: %s"
          % (len(quoted), nrules, ", ".join(sorted(pending)) or "none"))
    if errors:
        for e in errors:
            print("ERROR: " + e)
        print("%d error(s)" % len(errors))
        return 1
    print("all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
