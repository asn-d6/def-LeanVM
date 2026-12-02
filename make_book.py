#!/usr/bin/env python3
"""Build the web book (mdBook): src/ from intro.md, text.md.in, lean/*.lean and hints.py.

  python3 make_book.py            writes src/
  python3 make_book.py --build    also runs `mdbook build` (output in book/)
  python3 make_book.py --serve    also runs `mdbook serve` (http://localhost:3000)

This script writes into src/ only. The Lean is coloured with highlight.py, from the cached
semantic tokens (lean/Foundations.sem.json); the Lean server is never started here. After
a change of lean/Foundations.lean, run `python3 highlight.py` to refresh them.

Needs node: the formulas are typeset with KaTeX (katex/) when the book is made, and
an error in a formula stops the build.

The book has no page with the Lean file in full: a Lean name that the text does not
show is not linked, and its preview says so.

Blocks. Every definition or statement that has Lean is one block ("pair"): the
mathematics, its Lean, the helper structures and the notes on leanVM. The web page lets
the reader show or hide each of these parts (theme/spec.js).
"""
import argparse
import html
import io
import json
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BOOK = HERE                          # the folder of book.toml
SRC = os.path.join(HERE, "src")
KATEX = os.path.join(HERE, "katex")
sys.dont_write_bytecode = True   # importing highlight.py leaves no __pycache__
sys.path.insert(0, HERE)
import highlight as hl  # noqa: E402  (no side effects on import)
import hints  # noqa: E402


def read(path):
    with io.open(path, encoding="utf-8") as f:
        return f.read()


def write(path, text):
    with io.open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)


def esc(s):
    return html.escape(s, quote=True)


# ===================================================================== formulas (KaTeX)

MATH = []          # (tex, display); the text holds \x00M<index>\x00 in their place


def math_ph(tex, display):
    MATH.append((tex, display))
    return "\x00M%d\x00" % (len(MATH) - 1)


MD_SPECIAL = {c: "&#%d;" % ord(c) for c in "\\*_`[]|~{}$#!<>"}
MD_SPECIAL["&"] = "&amp;"
MD_SPECIAL["\n"] = "&#10;"


def md_safe(fragment):
    """KaTeX output made inert for Markdown: the characters that Markdown reads are
    written as entities, in the text between tags only."""
    parts = re.split(r"(<[^>]*>)", fragment)
    for i in range(0, len(parts), 2):
        # KaTeX has already escaped < > & in its text; undo, then escape all at once
        t = html.unescape(parts[i])
        parts[i] = "".join(MD_SPECIAL.get(c, c) for c in t)
    for i in range(1, len(parts), 2):
        parts[i] = parts[i].replace("\n", " ")     # e.g. the path of an SVG
    return "".join(parts)


def render_math():
    node = shutil.which("node")
    if not node:
        sys.exit("make_book.py: node is needed to typeset the formulas (KaTeX)")
    proc = subprocess.run([node, os.path.join(KATEX, "render.js")],
                          input=json.dumps(MATH).encode("utf-8"), capture_output=True)
    if proc.returncode:
        sys.exit(proc.stderr.decode("utf-8"))
    return [md_safe(h) for h in json.loads(proc.stdout.decode("utf-8"))]


# ===================================================================== Lean

CLS = {"K": "lk", "T": "lt", "V": "lv", "P": "lp", "D": "ld", "DT": "ld lt", "N": "ln",
       "S": "ls", "C": "lc"}


def tok_html(text, cls):
    return '<span class="%s">%s</span>' % (CLS[cls], esc(text)) if cls else esc(text)


def is_ident(text):
    return bool(text) and hl.is_start(text[0])


class LeanFile:
    def __init__(self, fname):
        path = os.path.join(HERE, "lean", fname)
        text = read(path)
        self.fname = fname
        self.lines = text.split("\n")
        self.elaborated = fname in hl.ELABORATED
        sem = (hl.semantic_tokens(path, text, hl.DEFAULT_PROJECT, False)
               if self.elaborated else None)
        self.sem_ok = sem is not None
        self.toks = hl.highlight(self.lines, sem)
        self.snippets = {}                      # name -> (first line, end line)
        start = name = None
        for n, line in enumerate(self.lines):
            if line.startswith("-- %<"):
                name, start = line[5:].strip(), n + 1
            elif line.startswith("-- %>") and name:
                self.snippets[name] = (start, n)
                name = None
        self.ns = [()] * len(self.lines)        # namespaces open at each line
        stack = []
        for n, line in enumerate(self.lines):
            m = re.match(r"namespace\s+(\S+)", line)
            if m:
                stack.append(m.group(1))
            m = re.match(r"end\s+(\S+)\s*$", line)
            if m and stack and stack[-1] == m.group(1):
                stack.pop()
            self.ns[n] = tuple(x for x in stack if x != "Foundations")

    def snippet_of(self, n):
        for name, (a, b) in self.snippets.items():
            if a <= n < b:
                return name
        return None


class Decl:
    def __init__(self, name, line, i0, i1, kind):
        self.name, self.line, self.i0, self.i1, self.kind = name, line, i0, i1, kind
        self.snippet = None
        self.doc = ""
        self.sig = ""


def find_decls(lf):
    """The declarations of an elaborated file: full name -> Decl. Constructors of an
    inductive type are left out."""
    decls = {}
    for n, toks in enumerate(lf.toks):
        line = lf.lines[n]
        if not line[:1].strip() or line.lstrip().startswith("|"):
            continue
        i0 = next((i for i, (_, c) in enumerate(toks) if c in ("D", "DT")), None)
        if i0 is None:
            continue
        parts, i1 = [toks[i0][0]], i0 + 1
        while (i1 + 1 < len(toks) and toks[i1][0] == "." and toks[i1 + 1][1] in ("D", "DT")):
            parts.append(toks[i1 + 1][0])
            i1 += 2
        words = [w for w in line.split() if w not in hl.MODIFIERS]
        name = ".".join(lf.ns[n] + tuple(parts))
        d = Decl(name, n, i0, i1, words[0])
        d.snippet = lf.snippet_of(n)
        # docstring just above
        k = n - 1
        if k >= 0 and lf.lines[k].rstrip().endswith("-/"):
            j = k
            while j >= 0 and not lf.lines[j].lstrip().startswith("/--"):
                j -= 1
            if j >= 0:
                doc = " ".join(x.strip() for x in lf.lines[j:k + 1])
                d.doc = doc.strip()[3:-2].strip()
        decls[name] = d
    return decls


def field_names(lf):
    """Names of the fields of all structures in the file."""
    names, inside = set(), False
    for line in lf.lines:
        if line[:1].strip():
            inside = bool(re.match(r"(?:\S+\s+)*structure\b.*\bwhere\s*$", line))
            continue
        if inside:
            m = re.match(r"  ([^\s:\[\]()]+)\s*:(?!=)", line)
            if m:
                names.add(m.group(1))
    return names


# Projections that Lean's library also defines on common types (`o.bind f` for an Option):
# never linked by their last part alone.
STD_NAMES = {"bind", "map", "pure", "seq", "run", "get", "set", "val", "toNat", "length",
             "find", "filter", "foldl", "foldr", "sum", "prod", "update", "fst", "snd",
             "out", "some", "none", "elim", "rec", "mk", "default", "card", "sup", "inf"}


class Linker:
    """Links from uses of a name in the Lean to its declaration. Only exact matches:
    a dotted name, or a name that the current namespace completes, or a projection
    `x.name` whose last part belongs to exactly one declaration and to no field."""

    def __init__(self, decls, fields, uses=True):
        self.decls = decls
        self.uses = uses    # link uses of names (needs Lean's own tokens for local variables)
        last = {}
        for name in decls:
            if "." in name:
                last.setdefault(name.rsplit(".", 1)[1], []).append(name)
        self.suffix = {k: v[0] for k, v in last.items()
                       if len(v) == 1 and k not in fields and k not in STD_NAMES}

    def resolve(self, chain, ns):
        for j in range(len(chain), 0, -1):
            cand = ".".join(chain[:j])
            for k in range(len(ns), -1, -1):
                full = ".".join(ns[:k] + (cand,))
                if full in self.decls:
                    return j, full
        return 0, None


def lean_lines_html(lf, a, b, page_of, linker, mode):
    """HTML of lines a..b-1 of lf. mode 'snip': declarations get the id lean-<name>;
    mode 'plain': no ids and no links."""
    decl_at = {}
    if linker and mode != "plain":
        for d in linker.decls.values():
            decl_at[d.line] = d
    out = []
    for n in range(a, b):
        toks = lf.toks[n]
        parts, i = [], 0
        d = decl_at.get(n)
        while i < len(toks):
            text, cls = toks[i]
            if d is not None and i == d.i0:
                inner = "".join(tok_html(t, c) for t, c in toks[d.i0:d.i1])
                anchor = "lean-" + d.name
                href = "#" + anchor
                parts.append('<a class="lean-decl" id="%s" href="%s" data-decl="%s">%s</a>'
                             % (esc(anchor), esc(href), esc(d.name), inner))
                i = d.i1
                continue
            if linker and linker.uses and mode != "plain" and is_ident(text) and cls in (None, "T") and not (
                    i > 0 and toks[i - 1][0] == "."):
                chain, j = [text], i
                while (j + 2 < len(toks) and toks[j + 1][0] == "." and is_ident(toks[j + 2][0])
                       and toks[j + 2][1] in (None, "T", "P")):
                    chain.append(toks[j + 2][0])
                    j += 2
                k, full = linker.resolve(chain, lf.ns[n])
                if full and not (d is not None and full == d.name):
                    end = i + 2 * k - 1
                    inner = "".join(tok_html(t, c) for t, c in toks[i:end])
                    parts.append(ref_html(full, inner, page_of, mode))
                    i = end
                    continue
            if (linker and linker.uses and mode != "plain" and cls == "P" and i > 0 and toks[i - 1][0] == "."
                    and text in linker.suffix):
                parts.append(ref_html(linker.suffix[text], tok_html(text, cls), page_of, mode))
                i += 1
                continue
            parts.append(tok_html(text, cls))
            i += 1
        body = "".join(parts).rstrip()
        ind = len(lf.lines[n]) - len(lf.lines[n].lstrip(" "))
        # an empty line holds a space, so that copying keeps it
        out.append('<span class="line"%s>%s</span>' % (' style="--i:%d"' % ind if ind else "",
                                                       body or " "))
    return "\n".join(out)


def decl_href(d, page_of):
    """Where the text shows the declaration d, or None if it does not show it."""
    if d.snippet and d.snippet in page_of:
        return "%s.html#lean-%s" % (page_of[d.snippet], d.name)
    return None


def href_attr(href):
    return ' href="%s"' % esc(href) if href else ""


def ref_html(full, inner, page_of, mode):
    href = decl_href(DECLS[full], page_of)
    return '<a class="lean-ref"%s data-decl="%s">%s</a>' % (href_attr(href), esc(full), inner)


def code_block(lines_html, quoted):
    cls = "lean-code quoted" if quoted else "lean-code"
    return '<pre class="%s"><code class="nohighlight">%s</code></pre>' % (cls, lines_html)


# ===================================================================== Markdown text

LABEL_RE = re.compile(r"\*\*(Definition|Theorem|Corollary|Construction) (\d+\.\d+) \(([^)]*)\)\.\*\*")
XREF_RE = re.compile(r"(?<!\*\*)\b(Definition|Theorem|Corollary|Construction)(s?) (\d+\.\d+)"
                     r"(?![.\d]*\d)(?:( and )(\d+\.\d+)(?![.\d]*\d))?")
PART_RE = re.compile(r"\bPart ([1-6])\b")
LEAN_HEAD_RE = re.compile(r"^\*\*Lean 4:?\s*([^*]*)\*\*\s*(.*)$")
PH_RE = re.compile(r"^\{\{(lean|leansmall|hint):([^}]*)\}\}\s*$")

NOLINK = "\x01"  # first character of a code span that is never linked
LABELS = {}     # "Definition 1.2" -> dict(page, id, title, kind)
DECLS = {}      # full name -> Decl (of lean/Foundations.lean)


def label_id(kind, num):
    return "%s-%s" % (kind.lower(), num.replace(".", "-"))


def code_html(content, page, link=True):
    if content.startswith(NOLINK):
        content, link = content[1:], False
    if link and content in DECLS:
        d = DECLS[content]
        return '<a class="lean-ref"%s data-decl="%s"><code>%s</code></a>' % (
            href_attr(decl_href(d, PAGE_OF)), esc(content), esc(content))
    return "<code>%s</code>" % esc(content)


def xref_html(kind, num, text, page):
    key = "%s %s" % (kind, num)
    lab = LABELS.get(key)
    if not lab:
        return text
    href = ("" if lab["page"] == page else lab["page"] + ".html") + "#" + lab["id"]
    return '<a class="xref" href="%s" data-ref="%s">%s</a>' % (href, key, text)


def link_refs(text, page):
    """Links for 'Definition 1.3', 'Definitions 1.1 and 1.2', 'Part 3'."""
    def sub(m):
        kind, plural, num, conj, num2 = m.groups()
        s = xref_html(kind, num, "%s%s %s" % (kind, plural, num), page)
        if conj:
            s += conj + xref_html(kind, num2, num2, page)
        return s
    text = XREF_RE.sub(sub, text)

    def part(m):
        n = m.group(1)
        if "part-%s" % n == page:
            return m.group(0)
        return '<a class="xref" href="part-%s.html">Part %s</a>' % (n, n)
    return PART_RE.sub(part, text)


def md(lines_or_text, page, labels=True):
    """Markdown for mdBook: formulas typeset, labels anchored, references linked."""
    text = lines_or_text if isinstance(lines_or_text, str) else "\n".join(lines_or_text)
    codes = []

    def keep_code(m):
        codes.append(m.group(2))
        return "\x00C%d\x00" % (len(codes) - 1)
    text = re.sub(r"(`+)(.+?)\1", keep_code, text)

    def display(m):
        indent = m.group(1)
        return indent + '<div class="math-display">' + math_ph(m.group(2), True) + "</div>\n"
    text = re.sub(r"^([ \t]*)\$\$\n(.*?)\n[ \t]*\$\$[ \t]*$", display, text, flags=re.M | re.S)
    text = re.sub(r"\$([^$\n]+?)\$", lambda m: math_ph(m.group(1), False), text)
    text = link_refs(text, page)
    if labels:
        def label(m):
            kind, num, title = m.groups()
            return ('<strong class="label label-%s" id="%s"><span class="label-kind">%s %s</span>'
                    ' (%s).</strong>' % (kind.lower(), label_id(kind, num), kind, num, title))
        text = LABEL_RE.sub(label, text)
    text = text.replace("**[added]**", '<span class="added" title="Not in the book of '
                        'Chiesa and Yogev">added</span>')
    text = re.sub(r"\x00C(\d+)\x00", lambda m: code_html(codes[int(m.group(1))], page), text)
    return text


def inline_html(s, page, link=True):
    """HTML of one line of simple Markdown: `code`, $math$, **bold**, *italic*."""
    out, pos = [], 0
    for m in re.finditer(r"`([^`]+)`|\$([^$\n]+?)\$", s):
        out.append(text_html(s[pos:m.start()], page))
        out.append(code_html(m.group(1), page, link) if m.group(1) is not None
                   else math_ph(m.group(2), False))
        pos = m.end()
    out.append(text_html(s[pos:], page))
    return "".join(out)


def text_html(t, page):
    t = esc(t)
    t = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", t)
    t = re.sub(r"(?<![\w*])\*(?!\s)(.+?)(?<!\s)\*(?![\w*])", r"<em>\1</em>", t)
    return link_refs(t, page)


# ===================================================================== notes on leanVM

def read_hint(keys):
    """(header, [(ours, text)]) from hints.py; several keys share one header."""
    return hints.HEADER, [item for k in keys for item in hints.H[k]]


def notes_md(keys, page):
    header, items = read_hint(keys)
    if not items:
        return None
    out = ['<div class="notes-head">%s</div>' % inline_html(header.strip("*"), page), ""]
    for ours, text in items:
        # names in the note itself are leanVM's, VCVio's or ArkLib's: no links to ours
        text = re.sub(r"`([^`]+)`", lambda m: "`" + NOLINK + m.group(1) + "`", text)
        out.append("- %s: %s" % (ours, text))
    return md(out, page)


# ===================================================================== structure of the text

class Pair:
    def __init__(self, page, sec, idx, math, head, items):
        self.page, self.sec, self.math, self.head, self.items = page, sec, math, head, items
        self.id = "pair-%s-%d" % (sec[0].replace(".", "-"), idx)
        self.labels = [m.groups() for line in math for m in LABEL_RE.finditer(line)]
        self.label = self.labels[0] if self.labels else None

    def snippets(self, helpers=True):
        for kind, arg in self.items:
            if kind == "lean":
                yield from arg
            elif kind == "leansmall" and helpers:
                yield from arg[1]

    def hint_keys(self):
        return [k for kind, arg in self.items if kind == "hint" for k in arg]

    def title(self):
        if self.label:
            return "; ".join("%s %s (%s)" % lab for lab in self.labels)
        return "%s %s" % self.sec

    def anchor(self):
        return label_id(*self.label[:2]) if self.label else self.id


def label_para(lines, kind, num):
    """HTML of the paragraph that holds the label `kind num`, without the label."""
    for line in lines:
        if "**%s %s (" % (kind, num) in line:
            return inline_html(LABEL_RE.sub("", line).strip(), "", link=False)
    return ""


def parse_placeholder(line):
    kind, arg = PH_RE.match(line).groups()
    if kind == "leansmall":
        title, _, names = arg.partition("|")
        return kind, (title, names.split(","))
    return kind, arg.split(",")


def parse_part(lines, page, partno):
    """Blocks of one part: ('h', number, title) | ('prose', lines) | ('pair', Pair)."""
    blocks, buf, i = [], [], 0
    sec, count = (str(partno), ""), 0

    def flush():
        while buf and not buf[0].strip():
            buf.pop(0)
        while buf and not buf[-1].strip():
            buf.pop()
        if buf:
            blocks.append(("prose", list(buf)))
        buf.clear()

    while i < len(lines):
        line = lines[i]
        m = re.match(r"^### (\d+\.\d+) (.*)$", line)
        if m:
            flush()
            sec, count = (m.group(1), m.group(2)), 0
            blocks.append(("h", m.group(1), m.group(2)))
            i += 1
            continue
        if line.strip() == "---":
            i += 1
            continue
        if LEAN_HEAD_RE.match(line) or PH_RE.match(line):
            head = None
            if LEAN_HEAD_RE.match(line):
                head = ("lean",) + LEAN_HEAD_RE.match(line).groups()
                i += 1
            else:
                k = max((j for j, x in enumerate(buf) if x.strip()), default=None)
                if (k is not None and buf[k].rstrip().endswith(":")
                        and (k == 0 or not buf[k - 1].strip())):
                    head = ("caption", buf[k].strip().rstrip(":"), "")
                    del buf[k:]
            items = []
            while i < len(lines) and (not lines[i].strip() or PH_RE.match(lines[i])):
                if lines[i].strip():
                    items.append(parse_placeholder(lines[i]))
                i += 1
            while buf and not buf[0].strip():
                buf.pop(0)
            while buf and not buf[-1].strip():
                buf.pop()
            count += 1
            blocks.append(("pair", Pair(page, sec, count, list(buf), head, items)))
            buf.clear()
            continue
        buf.append(line)
        i += 1
    flush()
    return blocks


# ===================================================================== pages

def snippet_html(names, quoted_files, files, linker):
    parts = []
    quoted = False
    for name in names:
        for lf in files:
            if name in lf.snippets:
                a, b = lf.snippets[name]
                parts.append(lean_lines_html(lf, a, b, PAGE_OF,
                                             linker if lf.elaborated else None, "snip"))
                quoted = quoted or lf.fname in quoted_files
                break
        else:
            sys.exit("make_book.py: no snippet %r in lean/*.lean" % name)
    return code_block('\n<span class="line"> </span>\n'.join(parts), quoted)


def pair_md(p, files, linker):
    page = p.page
    has_table = any(x.lstrip().startswith("|") for x in p.math)
    cls = "pair" + (" has-table" if has_table else "") + ("" if p.math else " lean-only")
    cls += "" if p.hint_keys() and read_hint(p.hint_keys())[1] else " no-notes"
    names = [DECLS_BY_SNIPPET.get(s, []) for s in p.snippets(helpers=False)]
    names = [n for group in names for n in group]
    chips = "".join('<a class="chip" href="#lean-%s" data-decl="%s"><code>%s</code></a>'
                    % (esc(n), esc(n), esc(n)) for n in names)
    if p.labels:
        bm = "".join('<a class="bridge-math label-%s" href="#%s"><span class="label-kind">%s %s</span>%s</a>'
                     % (kind.lower(), label_id(kind, num), kind, num,
                        " " + esc(title) if len(p.labels) == 1 else "")
                     for kind, num, title in p.labels)
    else:
        bm = '<span class="bridge-math">%s %s</span>' % (esc(p.sec[0]), esc(p.sec[1]))
    out = ['<section class="%s" id="%s">' % (cls, p.id),
           '<div class="pair-bridge">%s<span class="bridge-sep" aria-hidden="true">⇄</span>'
           '<span class="bridge-lean"><span class="lean-tag">Lean</span>%s</span></div>'
           % (bm, chips), ""]
    if p.math:
        out += ['<div class="pair-math">', "", md(p.math, page), "", "</div>", ""]
    out += ['<div class="pair-side">', "", '<div class="pair-lean">', ""]
    if p.head:
        kind, title, more = p.head
        tag = "Lean 4" if kind == "lean" else "leanVM"
        h = '<div class="lean-head"><span class="lean-tag%s">%s</span> %s' % (
            "" if kind == "lean" else " quoted", tag, inline_html(title, page))
        if more:
            h += ' <span class="lean-head-more">%s</span>' % inline_html(more, page)
        out += [h + "</div>", ""]
    for kind, arg in p.items:
        if kind == "lean":
            out += [snippet_html(arg, QUOTED, files, linker), ""]
        elif kind == "leansmall":
            title, names_ = arg
            out += ['<details class="lean-helper">',
                    '<summary><span class="helper-tag">helper</span> %s</summary>'
                    % inline_html(title, page), "",
                    snippet_html(names_, QUOTED, files, linker), "", "</details>", ""]
    out += ["</div>", ""]
    keys = p.hint_keys()
    if keys:
        notes = notes_md(keys, page)
        if notes:
            out += ['<aside class="pair-notes">', "", notes, "", "</aside>", ""]
    out += ["</div>", "", "</section>", ""]
    return "\n".join(out)


def part_md(partno, title, blocks, files, linker):
    page = "part-%d" % partno
    out = ["# %d %s {#part-%d}" % (partno, title, partno), ""]
    for b in blocks:
        if b[0] == "h":
            out += ["## %s %s {#sec-%s}" % (b[1], b[2], b[1].replace(".", "-")), ""]
        elif b[0] == "prose":
            wide = any(x.lstrip().startswith("|") for x in b[1])
            out += ['<div class="prose%s">' % (" has-table" if wide else ""), "",
                    md(b[1], page), "", "</div>", ""]
        else:
            out += [pair_md(b[1], files, linker), ""]
    return "\n".join(out)


def intro_md():
    """The introduction page, from intro.md."""
    title, _, rest = read(os.path.join(HERE, "intro.md")).partition("\n")
    return "%s\n\n%s\n" % (title, md(rest.strip(), "index"))


def decls_js(pairs, linker, lf):
    data = {}
    for name, d in DECLS.items():
        p = PAIR_OF.get(d.snippet)
        a = d.line
        b = a + 1
        while b < min(a + 5, len(lf.lines)) and not re.search(r":=|\bwhere\b", lf.lines[b - 1]):
            b += 1
        sig = lean_lines_html(lf, a, b, PAGE_OF, None, "plain")
        entry = {"k": d.kind, "s": sig, "h": decl_href(d, PAGE_OF)}
        if d.doc:
            entry["d"] = inline_html(d.doc, "", link=False)
        if p:
            entry["sec"] = "%s %s" % p.sec
            entry["m"] = p.title()
            entry["mh"] = "%s.html#%s" % (p.page, p.anchor())
        data[name] = entry
    labels = {k: {"h": "%s.html#%s" % (v["page"], v["id"]), "t": v["title"],
                  "p": v["page"], "x": v["x"]} for k, v in LABELS.items()}
    return {"decls": data, "labels": labels}


# ===================================================================== main

PAGE_OF = {}            # snippet -> page
PAIR_OF = {}            # snippet -> Pair
DECLS_BY_SNIPPET = {}   # snippet -> [declared names, in order]
QUOTED = set()


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--build", action="store_true", help="run `mdbook build` after")
    ap.add_argument("--serve", action="store_true", help="run `mdbook serve` after")
    args = ap.parse_args()

    files = [LeanFile(f) for f in sorted(os.listdir(os.path.join(HERE, "lean")))
             if f.endswith(".lean")]
    main_lf = next(f for f in files if f.elaborated)
    quoted = [f for f in files if not f.elaborated]
    QUOTED.update(f.fname for f in quoted)
    DECLS.update(find_decls(main_lf))
    if not main_lf.sem_ok:
        print("make_book.py: lean/Foundations.sem.json does not match the source (run "
              "highlight.py); the uses of Lean names are not linked")
    linker = Linker(DECLS, field_names(main_lf), uses=main_lf.sem_ok)
    for d in sorted(DECLS.values(), key=lambda d: d.line):
        if d.snippet:
            DECLS_BY_SNIPPET.setdefault(d.snippet, []).append(d.name)

    # the text: the parts
    src = read(os.path.join(HERE, "text.md.in")).split("\n")
    heads = [i for i, x in enumerate(src) if re.match(r"^## \d+ ", x)]
    parts = []
    for k, h in enumerate(heads):
        m = re.match(r"^## (\d+) (.*)$", src[h])
        body = src[h + 1:heads[k + 1] if k + 1 < len(heads) else len(src)]
        partno = int(m.group(1))
        parts.append((partno, m.group(2), parse_part(body, "part-%d" % partno, partno)))

    pairs = [b[1] for _, _, blocks in parts for b in blocks if b[0] == "pair"]
    for p in pairs:
        for s in p.snippets():
            PAGE_OF[s] = p.page
            PAIR_OF[s] = p
        for kind, num, title in p.labels:
            LABELS["%s %s" % (kind, num)] = {"page": p.page, "id": label_id(kind, num),
                                             "title": title, "x": label_para(p.math, kind, num)}
    # labels that are not inside a block
    for partno, _, blocks in parts:
        for b in blocks:
            if b[0] == "prose":
                for line in b[1]:
                    for m in LABEL_RE.finditer(line):
                        kind, num, title = m.groups()
                        LABELS.setdefault("%s %s" % (kind, num), {
                            "page": "part-%d" % partno, "id": label_id(kind, num),
                            "title": title, "x": label_para(b[1], kind, num)})

    pages = {"index": intro_md()}
    for partno, title, blocks in parts:
        pages["part-%d" % partno] = part_md(partno, title, blocks, files, linker)
    data = decls_js(pairs, linker, main_lf)

    # typeset the formulas, then put them in place
    rendered = render_math()

    def fill(s):
        s = re.sub(r"\x00M(\d+)\x00", lambda m: rendered[int(m.group(1))], s)
        assert "\x00" not in s
        return s

    if os.path.isdir(SRC):
        shutil.rmtree(SRC)
    os.makedirs(SRC)
    shutil.copytree(KATEX, os.path.join(SRC, "katex"), ignore=shutil.ignore_patterns("*.js"))
    for name, text in pages.items():
        write(os.path.join(SRC, name + ".md"), fill(text))
    js = re.sub(r"\\u0000M(\d+)\\u0000",
                lambda m: json.dumps(rendered[int(m.group(1))], ensure_ascii=False)[1:-1],
                json.dumps(data, ensure_ascii=False))
    assert "\\u0000" not in js
    write(os.path.join(SRC, "decls.js"), "window.LVF = " + js + ";\n")
    summary = ["# Summary", "", "[Introduction](index.md)", ""]
    summary += ["- [%s](part-%d.md)" % (t, n) for n, t, _ in parts] + [""]
    write(os.path.join(SRC, "SUMMARY.md"), "\n".join(summary))
    print("src: %d pages, %d blocks, %d formulas, %d declarations"
          % (len(pages), len(pairs), len(MATH), len(DECLS)))

    if args.build or args.serve:
        mdbook = shutil.which("mdbook")
        if not mdbook:
            sys.exit("make_book.py: mdbook is not installed")
        if args.build:
            shutil.rmtree(os.path.join(HERE, "book"), ignore_errors=True)
        subprocess.run([mdbook, "serve" if args.serve else "build", BOOK], check=True)


if __name__ == "__main__":
    main()
