#!/usr/bin/env python3
"""Extract definitions / theorem statements from the library into challenge modules.

Usage: extract_challenge.py OUT "import A;import B" "header comment" [--drop-open=N1,N2]
                            FILE:name1,name2 [FILE:...]
From each FILE (relative to lean/), the structural lines (namespace, open, variable, section,
end) outside of comments are copied in order together with the named declarations, and so
are the one-line `notation` commands (also `local` or `scoped`) whose token occurs in the copied
text. A one-line
`variable ... in` directly before a named declaration (or its docstring) is copied with it. A
definition is copied verbatim; the proof of a theorem is replaced by `sorry`. A line
`attribute [...] n₁ n₂ …` is copied if one of the `nᵢ` is a declaration copied before it from the
same file, or a field `D.f` of such a declaration `D` (for instance the instance attribute of the
fields of a structure). The name `instance` selects the anonymous instances of the file. A
declaration may carry an attribute `@[...]` on its line.

In the `open` lines, a name is dropped if it denotes a namespace of the library (below
`ConservationLaws`) which neither the challenge itself nor the challenge modules it imports
declare, and which Mathlib does not declare at the root either (a name `_root_.N` denotes the
namespace `N`); so are the names listed with
`--drop-open` (namespaces of Mathlib modules which the challenge does not import). An `open`
line with nothing left is dropped.
"""
import glob, re, subprocess, sys

STRUCT = re.compile(r'^(namespace|open|variable|end|section)\b')
DECL = re.compile(r'^(?:@\[[^\]]*\] )?(?:noncomputable )?(def|abbrev|structure|inductive|theorem|instance)'
                  r'(?: \(priority := [^)]*\))? (\S+)')
ATTR = re.compile(r'^attribute \[[^\]]*\] (.*)$')
NOTATION = re.compile(r'^(local |scoped )?notation\b')

def cut_statement(lines):
    """Return the statement of a theorem: text up to the first `:=` at depth 0, a final `where`,
    or the first alternative `| …` of a definition by pattern matching. A `:=` at depth 0 that
    belongs to a `let` of the statement does not end it."""
    out, depth, lets = [], 0, 0
    for ln in lines:
        if out and depth == 0 and ln.lstrip().startswith('| '):
            return out
        i = 0
        while i < len(ln):
            c = ln[i]
            if c in '([{⟨': depth += 1
            elif c in ')]}⟩': depth -= 1
            elif depth == 0 and ln.startswith('let ', i) and (i == 0 or not (ln[i-1].isalnum()
                                                                  or ln[i-1] in '_.')):
                lets += 1
            elif depth == 0 and ln.startswith(':=', i) and lets:
                lets -= 1
                i += 1
            elif depth == 0 and ln.startswith(':=', i):
                out.append(ln[:i].rstrip())
                return [l for l in out if l.strip()] 
            i += 1
        if depth == 0 and ln.rstrip().endswith(' where'):
            out.append(ln.rstrip()[:-len(' where')])
            return out
        out.append(ln)
    raise SystemExit('no := found')

def comment_lines(L):
    """For each line, whether it starts inside a block comment or docstring (`/- … -/`, nested)."""
    inside, depth = [], 0
    for ln in L:
        inside.append(depth > 0)
        i = 0
        while i < len(ln):
            if depth == 0 and ln.startswith('--', i):
                break
            if ln.startswith('/-', i):
                depth += 1
                i += 2
            elif depth > 0 and ln.startswith('-/', i):
                depth -= 1
                i += 2
            else:
                i += 1
    return inside

def extract(path, names):
    L = open(path).read().split('\n')
    inside = comment_lines(L)
    res, found, i, n = [], set(), 0, len(L)
    while i < n:
        ln = L[i]
        if STRUCT.match(ln) and not inside[i]:
            j = i + 1
            while j < n and L[j].startswith('  ') and L[j].strip():
                j += 1
            if not L[j-1].rstrip().endswith(' in'):
                res += L[i:j] + ['']
            i = j
            continue
        if NOTATION.match(ln) and not inside[i]:
            res += [('notation', ln), '']
            i += 1
            continue
        a = ATTR.match(ln)
        if a and not inside[i] and any(x in found or x.split('.')[0] in found
                                       for x in a.group(1).split()):
            res += [ln, '']
            i += 1
            continue
        m = DECL.match(ln)
        key = m and ('instance' if m.group(1) == 'instance' and m.group(2)[0] in '([{:'
                     else m.group(2))
        if m and key in names:
            found.add(key)
            s = i
            if s > 0 and L[s-1].rstrip().endswith('-/'):
                s -= 1
                while not L[s].startswith('/--'):
                    s -= 1
            # a one-line `variable (G) in` (or similar) belongs to the declaration
            while s > 0 and STRUCT.match(L[s-1]) and L[s-1].rstrip().endswith(' in'):
                s -= 1
            if m.group(1) == 'theorem':
                st = cut_statement(L[i:])
                res += L[s:i] + st[:-1] + [st[-1] + ' := sorry', '']
                i += 1
            else:
                j = i
                while j < n and L[j].strip():
                    j += 1
                res += L[s:j] + ['']
                i = j
            continue
        i += 1
    missing = set(names) - found
    if missing:
        raise SystemExit(f'{path}: not found: {missing}')
    # a notation is kept only if its token occurs in the copied text of the file
    text = '\n'.join(x for x in res if isinstance(x, str))
    out = []
    for x in res:
        if isinstance(x, tuple):
            tok = re.search(r'"([^"]*)"', x[1])
            if tok and re.search(r'(?<![\w.])' + re.escape(tok.group(1)) + r'(?![\w.])', text):
                out.append(x[1])
        else:
            out.append(x)
    return out

def tidy(lines):
    """Drop namespace/section blocks that contain nothing but structural lines."""
    changed = True
    while changed:
        changed = False
        stack = []
        for idx, ln in enumerate(lines):
            m = re.match(r'^(namespace|section)\b', ln)
            if m: stack.append(idx)
            elif ln.startswith('end ') and stack:
                s = stack.pop()
                body = lines[s+1:idx]
                if all((not b.strip()) or re.match(r'^(open|variable|local notation|scoped notation|notation)\b', b) or b.startswith('  ') for b in body) \
                   and not any(DECL.match(b) for b in body):
                    del lines[s:idx+1]
                    changed = True
                    break
    out = []
    for ln in lines:
        if not ln.strip() and out and not out[-1].strip():
            continue
        out.append(ln)
    return out

def namespaces(lines, acc):
    """Add to `acc` the namespaces declared in `lines`, including the prefixes of dotted
    declaration names."""
    stack = []
    for ln in lines:
        m = re.match(r'^namespace (\S+)', ln)
        if m:
            stack.append(m.group(1).split('.'))
            cur = sum(stack, [])
            for k in range(1, len(cur) + 1):
                acc.add('.'.join(cur[:k]))
            continue
        m = re.match(r'^section\b', ln)
        if m:
            stack.append([])
            continue
        if re.match(r'^end\b', ln) and stack:
            stack.pop()
            continue
        m = DECL.match(ln)
        if m and '.' in m.group(2):
            cur = sum(stack, []) + m.group(2).split('.')[:-1]
            for k in range(1, len(cur) + 1):
                acc.add('.'.join(cur[:k]))
    return acc

def in_mathlib(x):
    """Whether Mathlib declares the root namespace `x` (then `open x` also opens it)."""
    files = subprocess.run(['grep', '-rlE', '^namespace ' + re.escape(x) + '( |$)',
                            '.lake/packages/mathlib/Mathlib'],
                           capture_output=True, text=True).stdout.split()
    return any(x in namespaces(open(f).read().split('\n'), set()) for f in files)

def filter_opens(body, imports, drop):
    lib = set()
    for f in glob.glob('ConservationLaws/**/*.lean', recursive=True):
        namespaces(open(f).read().split('\n'), lib)
    lib = {n for n in lib if n.startswith('ConservationLaws.')}
    chal = namespaces(body, set())
    for imp in imports.split(';'):
        if imp.startswith('ComparatorChallenges.'):
            namespaces(open(imp.replace('.', '/') + '.lean').read().split('\n'), chal)
    out, stack = [], []
    for ln in body:
        m = re.match(r'^namespace (\S+)', ln)
        if m: stack.append(m.group(1).split('.'))
        elif re.match(r'^section\b', ln): stack.append([])
        elif re.match(r'^end\b', ln) and stack: stack.pop()
        m = re.match(r'^open( scoped)? (.*)$', ln)
        if m and not ln.rstrip().endswith(' in'):
            cur = sum(stack, [])
            keep = []
            for x in m.group(2).split():
                if x.startswith('_root_.'):
                    cands = [x[len('_root_.'):]]
                else:
                    cands = ['.'.join(cur[:k] + [x]) for k in range(len(cur), -1, -1)]
                if x in drop or (any(c in lib for c in cands) and not any(c in chal for c in cands)
                                 and not in_mathlib(x)):
                    continue
                keep.append(x)
            if not keep:
                continue
            ln = 'open' + (m.group(1) or '') + ' ' + ' '.join(keep)
        out.append(ln)
    return out

out, imports, header = sys.argv[1], sys.argv[2], sys.argv[3]
drop, specs = set(), []
for arg in sys.argv[4:]:
    if arg.startswith('--drop-open='):
        drop |= set(arg[len('--drop-open='):].split(','))
    else:
        specs.append(arg)
body = []
for spec in specs:
    f, names = spec.split(':', 1)
    body += extract(f, names.split(','))
body = tidy(filter_opens(tidy(body), imports, drop))
with open(out, 'w') as fh:
    fh.write('/-\n' + header + '\n-/\n')
    for imp in imports.split(';'):
        fh.write('import ' + imp + '\n')
    fh.write('\n' + '\n'.join(body).rstrip('\n') + '\n')
