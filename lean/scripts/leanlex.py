"""Minimal Lean 4 lexer: split a source text into code and comment segments.

Handles line comments (`--`), nested block comments (`/- ... -/`, including doc comments
`/-- ... -/` and module docs `/-! ... -/`), string literals and character literals.
`segments(text)` yields (kind, start_offset, text) with kind in
{'code', 'line', 'block', 'doc', 'moddoc', 'string'}.
"""

def segments(s):
    n = len(s); i = 0; code_start = 0
    out = []
    def flush(j):
        nonlocal code_start
        if j > code_start:
            out.append(('code', code_start, s[code_start:j]))
    while i < n:
        c = s[i]
        if c == '-' and s.startswith('--', i):
            flush(i)
            j = s.find('\n', i)
            j = n if j < 0 else j
            out.append(('line', i, s[i:j])); i = j; code_start = i
        elif c == '/' and s.startswith('/-', i):
            flush(i)
            kind = 'doc' if s.startswith('/--', i) else ('moddoc' if s.startswith('/-!', i) else 'block')
            depth = 1; j = i + 2
            while j < n and depth:
                if s.startswith('/-', j): depth += 1; j += 2
                elif s.startswith('-/', j): depth -= 1; j += 2
                else: j += 1
            out.append((kind, i, s[i:j])); i = j; code_start = i
        elif c == '"':
            flush(i)
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == '\\' else 1
            j = min(j + 1, n)
            out.append(('string', i, s[i:j])); i = j; code_start = i
        elif c == "'" and i + 2 < n and (s[i + 2] == "'" or (s[i + 1] == '\\' and i + 3 < n and s[i + 3] == "'")) \
                and not (i > 0 and (s[i - 1].isalnum() or s[i - 1] in "_'")):
            i += 4 if s[i + 1] == '\\' else 3   # char literal: stays in code, skip so '"' is not a string
        else:
            i += 1
    flush(n)
    return out

def code_only(s):
    """Source with comments and string literals blanked out (newlines kept)."""
    res = []
    for kind, _, t in segments(s):
        res.append(t if kind == 'code' else ''.join(ch if ch == '\n' else ' ' for ch in t))
    return ''.join(res)

def comments(s):
    """Yield (kind, line_number, text) for every comment segment."""
    for kind, off, t in segments(s):
        if kind in ('line', 'block', 'doc', 'moddoc'):
            yield kind, s.count('\n', 0, off) + 1, t
