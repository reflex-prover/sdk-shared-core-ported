#!/usr/bin/env python3
"""Compare the port with the pinned upstream, function by function, and check that every difference is accounted for.

  scripts/restate/port_diff.py <upstream src> [--show [name]]

Both sides are read as tokens, without comments, attributes and tests. On the port's side what Verus erases is
removed first: contracts, proof blocks, ghost lets and arguments, specification functions. The tables of
docs/ghost-log/restate/port-audit.md say which function of the port stands for which of upstream:

- every function of upstream's `src/vm` (and the comparisons in `service_protocol/messages.rs`) has a row, with the
  functions of the port that stand for it, or `not ported`;
- a function that is upstream's token for token has the row `as upstream`, and any other carries a `[port, T<n>]` or
  `[fix F<n>]` tag in the code for each kind of change, the same tags as its row;
- every function of the port is named by a row, and those with no counterpart upstream by a row `own`, with their tags.
"""
import difflib
import fnmatch
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CASE = os.path.join(HERE, "..", "..")
PORT = os.path.join(CASE, "src/ports/restate")
AUDIT = os.path.join(CASE, "docs/ghost-log/restate/port-audit.md")
UPSTREAM = ["vm/mod.rs", "vm/async_results_state.rs", "vm/context.rs", "vm/run_state.rs", "vm/ephemeral_commands.rs", "vm/errors.rs",
            "vm/transitions/async_results.rs", "vm/transitions/ephemeral.rs", "vm/transitions/input.rs", "vm/transitions/journal.rs",
            "vm/transitions/mod.rs", "vm/transitions/terminal.rs", "service_protocol/messages.rs"]
# stand-ins for libraries and for upstream's error texts: every function is the port's own
WHOLE = ["base.rs", "errors.rs", "order.rs"]
# not port code: the journal, and the driver that the claim runs (port-audit.md, "The driver")
DRIVERS = ["vm_log.rs", "endpoint.rs", "exec_bridge.rs", "published.rs", "contracts.rs", "twins.rs", "trees.rs", "guide.rs"]
TOKEN = re.compile(r"""b?"(?:\\.|[^"\\])*"|b?'(?:\\.[^']*|[^'\\])'|'\w+|\d[\w.]*(?<!\.)|\w+|=>|->|::|==|!=|<=|>=|&&|\|\||\.\.=?|[-+*/%]=|\S""", re.S)
# Upstream's text is read with these applied: names of types that the port writes out, and log lines.
READINGS = [
    (r"\b(NotificationHandle|EphemeralCompletionId|CompletionId)\b(?!::)", "u32"),
    (r"\bVMResult<((?:[^<>]|<[^<>]*>)*)>", r"Result<\1, Error>"),
    (r"\bVersion::V(\d)\b", r"V\1"),
    (r"(?:tracing::)?\b(?:trace|debug|warn|error|invocation_debug_logs)!\((?:[^()\"]|\"(?:\\.|[^\"\\])*\"|\((?:[^()]|\([^()]*\))*\))*\);", ""),
]
TAG = re.compile(r"\[port, ((?:T\d+(?:, )?)+)\]|\[fix (F\d+)")
CLOSED = {"(": ")", "[": "]", "{": "}"}


def tags_of(text):
    return {t for a, b in TAG.findall(text) for t in (a.split(", ") if a else [b])}


def strip_comments(text):
    return re.sub(r'("(?:\\.|[^"\\])*")|//[^\n]*', lambda m: m[1] or "", text)


def close(t, i):
    """The index after the bracket that closes the one at i."""
    depth = 0
    while True:
        depth += (t[i] in "([{") - (t[i] in ")]}")
        i += 1
        if depth == 0:
            return i


def erase_contracts(text):
    """Drop requires / ensures / invariant / decreases up to the line that opens the body (`{` alone, by the port's layout)."""
    out, skipping = [], False
    for line in text.split("\n"):
        if re.match(r"\s*(requires|ensures|invariant|invariant_except_break|decreases)\b", line):
            skipping = True
        if skipping and re.match(r"\s*\{\s*$", line):
            skipping = False
        if not skipping:
            out.append(line)
    return "\n".join(out)


def erase_proofs(text):
    while m := re.search(r"\bproof \{", text):
        i, depth = m.end(), 1
        while depth:
            depth += (text[i] == "{") - (text[i] == "}")
            i += 1
        text = text[:m.start()] + text[i:]
    return text


def erase_ghost(t):
    out, i = [], 0
    while i < len(t):
        if t[i] == "let" and t[i + 1] == "ghost":
            while t[i] != ";":
                i = close(t, i) if t[i] in "([{" else i + 1
            i += 1
        elif t[i] == "Ghost" and t[i + 1] == "(":
            i = close(t, i + 1)
            if i < len(t) and t[i] == ":":  # a parameter: its type goes too
                depth = 0
                while not (depth == 0 and t[i] in ",)"):
                    depth += (t[i] in "<(") - (t[i] in ">)")
                    i += 1
            if out[-1] == ",":
                out.pop()
        elif t[i] == "->" and t[i + 1] == "(" and t[i + 3] == ":":
            end = close(t, i + 1)
            out += ["->"] + t[i + 4:end - 1]
            i = end
        else:
            out.append(t[i])
            i += 1
    return out


def normal(t):
    """Layout only: trailing commas."""
    return [x for i, x in enumerate(t) if not (x == "," and i + 1 < len(t) and t[i + 1] in ")]}")]


def functions(root, path, port):
    """{"<file>: <owner>::<name>": (tokens, tags)}. The owner of a transition is its event."""
    text = open(os.path.join(root, path)).read()
    if not port:
        text = re.split(r"\n#\[cfg\(test\)\]\nmod \w+ \{", text)[0]
    lines, found, owner, i = text.split("\n"), {}, "", 0
    while i < len(lines):
        line = lines[i]
        if re.match(r"(impl|(pub(\(\w+\))? )?trait)\b", line):
            j = i
            while not re.search(r"[{]\s*(\}|$)", lines[j]):
                j += 1
            head = " ".join(lines[i:j + 1])
            m = re.search(r"Transition(?:AndReturn)?<\s*Context,\s*(\w+)", head) or re.search(r"trait (\w+)", head) or re.search(r"([\w:]+)(?:<[^{]*>)?\s*(?:where.*)?\{", re.sub(r"^.*? for (?!<)", "", head) if " for " in head else re.sub(r"^impl(<.*?>)? ", "", head))
            owner = m[1].split("::")[-1]
            i = j + 1 if not re.search(r"\{\s*\}", lines[j]) else j + 1
            continue
        if re.match(r"\}", line):
            owner = ""
        m = re.match(r"(\s*)(?:pub(?:\(\w+\))? )?((?:open |closed |uninterp |broadcast )*(?:spec|proof) )?fn (\w+)", line)
        if m:
            j = i
            while not (re.match(re.escape(m[1]) + r"\}", lines[j]) or (j == i and re.search(r"[;}]\s*$", line)) or (j > i and re.search(r"\) (-> .*)?;\s*$|;\s*$", lines[j]) and "{" not in "".join(lines[i:j + 1])) or (j > i and re.match(re.escape(m[1]) + r"\S.*\}\s*$", lines[j]))):
                j += 1
            top = i
            while top > 0 and re.match(r"\s*(//|#\[)", lines[top - 1]):
                top -= 1
            if not m[2]:
                code = strip_comments("\n".join(lines[i:j + 1]))
                if not port:
                    for a, b in READINGS:
                        code = re.sub(a, b, code)
                else:
                    code = re.sub(r"\b(hide|assert)\([^\n]*\);", "", erase_contracts(erase_proofs(code)))
                tokens = TOKEN.findall(re.sub(r"#\[[^\n]*\]", "", code))
                name = f"{path}: {owner + '::' if owner else ''}{m[3]}"
                if port:
                    try:
                        tokens = erase_ghost(tokens)
                    except IndexError:
                        sys.exit(f"{name}: unbalanced\n{code}")
                if tokens[0] == "pub":
                    tokens = tokens[close(tokens, 1) if tokens[1] == "(" else 1:]
                if name in found:
                    name += "'"
                found[name] = (normal(tokens), tags_of("\n".join(lines[top:j + 1])), i + 1)
            i = j
        i += 1
    return found


def audited(up):
    """[(upstream names, port names, tags or word)] from the tables of port-audit.md: | `upstream` | `port` | tags | ... |"""
    rows = []
    for line in open(AUDIT):
        c = [x.strip() for x in line.strip().strip("|").split("|")]
        if re.match(r"\| (`|own)", line) and len(c) >= 3:
            theirs = ["own"] if c[0] == "own" else re.findall(r"`([^`]+)`", c[0])
            if c[2] == "not ported":  # `file: *::name` stands for all such functions
                theirs = [n for x in theirs for n in (fnmatch.filter(up, x) if "*" in x else [x])]
            rows.append((theirs, re.findall(r"`([^`]+)`", c[1]), c[1] if theirs and theirs[0] in WHOLE else c[2]))
    return rows


def pretty(t):
    return re.sub(r" ([,;.)\]?:])", r"\1", re.sub(r"([(\[.&!]) ", r"\1", " ".join(t))).replace(" :: ", "::")


def main():
    up_dir, show = sys.argv[1], "--show" in sys.argv
    only = sys.argv[-1] if show and sys.argv[-1] != "--show" else ""
    up, port, errors = {}, {}, []
    for f in UPSTREAM:
        up.update(functions(up_dir, f, False))
    for f in sorted(os.listdir(PORT)):
        if f.endswith(".rs") and f not in WHOLE + DRIVERS + ["mod.rs"]:
            port.update(functions(PORT, f, True))
    if "--list" in sys.argv:
        for side, x in (("upstream", up), ("port", port)):
            for n, (t, g, line) in x.items():
                print(side, n, len(t), sorted(g))
        return
    whole = set()
    seen_up, seen_port, same, changed, absent, own = set(), set(), 0, 0, 0, 0
    for theirs, ours, what in audited(up):
        if theirs and theirs[0] in WHOLE:
            whole.add(theirs[0])
            head = open(os.path.join(PORT, theirs[0])).read().split("\nuse ")[0]
            if tags_of(head) != set(re.findall(r"[TF]\d+", what)):
                errors.append(f"{theirs[0]}: tags {sorted(tags_of(head))}, audited as {what}")
            continue
        for n in theirs:
            if n != "own" and n not in up:
                errors.append(f"{n}: a row, and upstream has no such function")
            seen_up.add(n)
        for n in ours:
            if n not in port:
                errors.append(f"{n}: a row, and the port has no such function")
            seen_port.add(n)
        if any(n != "own" and n not in up for n in theirs) or any(n not in port for n in ours):
            continue
        if what == "not ported":
            absent += len(theirs)
            if ours:
                errors.append(f"{theirs}: not ported, and yet {ours}")
            continue
        if what.startswith("as upstream"):
            same += 1
            if len(theirs) != 1 or len(ours) != 1 or up[theirs[0]][0] != port[ours[0]][0]:
                errors.append(f"{theirs}: not as upstream")
        else:
            want = set(re.findall(r"[TF]\d+", what))
            got = set().union(*(port[n][1] for n in ours)) if ours else set()
            if not want or want != got or any(not port[n][1] for n in ours):
                errors.append(f"{theirs} {ours}: tags {sorted(got)}, audited as {what}")
            if theirs == ["own"]:
                own += len(ours)
            else:
                changed += 1
                if len(theirs) == len(ours) == 1 and up[theirs[0]][0] == port[ours[0]][0]:
                    errors.append(f"{theirs}: does not differ")
        if show and only in " ".join(theirs + ours) and not what.startswith("as upstream"):
            print(f"--- {', '.join(theirs)} / {', '.join(ours)}: {what}")
            a, b = [x for n in theirs if n != "own" for x in up[n][0]], [x for n in ours for x in port[n][0]]
            for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(a=a, b=b, autojunk=False).get_opcodes():
                if tag != "equal":
                    print(f"    - {pretty(a[i1:i2])}\n    + {pretty(b[j1:j2])}")
    errors += [f"{f}: no row" for f in WHOLE if f not in whole]
    errors += [f"{n}: upstream's, and no row" for n in up if n not in seen_up]
    errors += [f"{n}: the port's, and no row" for n in port if n not in seen_port]
    print(f"{same} functions as upstream, {changed} changed, {own} only in the port, {absent} of upstream not ported")
    if show:
        return
    if errors or same + changed == 0:
        sys.exit("\n".join(errors) or "nothing compared")


main()
