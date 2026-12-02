"""Colour Lean text for the book: the classes of every token of lean/*.lean.

  python3 highlight.py     refreshes lean/Foundations.sem.json after a change of
                           lean/Foundations.lean (runs the Lean server)

Where the classes come from.
  * Comments, strings and numbers: read off the text.
  * Keywords, local variables, fields and projections: Lean's own semantic tokens, the
    ones an editor shows. They are asked from the Lean language server
    (`lake serve`, run in a project that has Mathlib built) and kept in
    lean/<file>.sem.json together with a hash of the source, so the server runs only
    when the source has changed. Use `--project DIR` to name the project.
  * Types: a constant that is not a local variable and starts with a capital letter is
    coloured as a type. This is Mathlib's naming convention, not a fact Lean reports.
  * A file that the server cannot elaborate is coloured from the text alone: a keyword
    list, and binder names found by pattern.
"""
import argparse
import hashlib
import io
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def find_project(name="lean-vanillavm"):
    """The Lake project `name` beside one of the folders above this one."""
    folder = HERE
    while True:
        parent = os.path.dirname(folder)
        if parent == folder:
            return os.path.join(HERE, "..", "..", name)
        if os.path.isdir(os.path.join(parent, name)):
            return os.path.join(parent, name)
        folder = parent


DEFAULT_PROJECT = find_project()
# Files that are Lean on their own (type-checked against Mathlib); the others are quotes.
ELABORATED = {"Foundations.lean"}

DECL = {"def", "abbrev", "structure", "inductive", "axiom", "theorem", "lemma", "class",
        "instance", "opaque"}
MODIFIERS = {"noncomputable", "private", "protected", "partial", "unsafe", "scoped"}
KEYWORDS = DECL | MODIFIERS | {
    "where", "fun", "let", "match", "with", "if", "then", "else", "do", "return",
    "namespace", "end", "open", "section", "variable", "attribute", "import", "deriving",
    "extends", "by", "at", "in", "have", "show", "from", "for", "mut", "unless",
    "universe", "export", "mutual", "set_option", "local", "macro", "syntax", "notation",
    "λ"}
BINDER_SYMBOLS = {"∀", "∃", "λ"}
# Notations that Lean reports as keywords but that denote types.
TYPE_NOTATION = {"ℕ", "ℤ", "ℚ", "ℝ", "ℂ", "ℝ≥0∞", "ℝ≥0"}


# ---------------------------------------------------------------- semantic tokens

def lsp_semantic_tokens(project, path, text):
    """Lean's semantic tokens for `text`: a list of (line, utf16 column, utf16 length,
    type). Raises if the server cannot be run."""
    proc = subprocess.Popen(["lake", "serve"], cwd=project, stdin=subprocess.PIPE,
                            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)

    def send(obj):
        body = json.dumps(obj).encode("utf-8")
        proc.stdin.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
        proc.stdin.flush()

    def recv():
        n = None
        while True:
            line = proc.stdout.readline()
            if not line:
                raise EOFError("the Lean server closed its output")
            line = line.strip()
            if not line:
                break
            if line.lower().startswith(b"content-length:"):
                n = int(line.split(b":")[1])
        return json.loads(proc.stdout.read(n).decode("utf-8"))

    def wait(ident):
        while True:
            msg = recv()
            if msg.get("id") == ident and "method" not in msg:
                if "error" in msg:
                    raise RuntimeError(msg["error"])
                return msg["result"]
            if "method" in msg and "id" in msg:      # a request of the server: decline
                send({"jsonrpc": "2.0", "id": msg["id"], "result": None})

    try:
        uri = "file:///" + os.path.abspath(path).replace("\\", "/").lstrip("/")
        root = "file:///" + os.path.abspath(project).replace("\\", "/").lstrip("/")
        send({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {
            "processId": None, "rootUri": root, "capabilities": {"textDocument": {
                "semanticTokens": {"requests": {"full": True}, "tokenTypes": [],
                                   "tokenModifiers": [], "formats": ["relative"]}}}}})
        legend = wait(1)["capabilities"]["semanticTokensProvider"]["legend"]["tokenTypes"]
        send({"jsonrpc": "2.0", "method": "initialized", "params": {}})
        send({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
            "textDocument": {"uri": uri, "languageId": "lean4", "version": 1,
                             "text": text}}})
        send({"jsonrpc": "2.0", "id": 2, "method": "textDocument/waitForDiagnostics",
              "params": {"uri": uri, "version": 1}})
        wait(2)
        send({"jsonrpc": "2.0", "id": 3, "method": "textDocument/semanticTokens/full",
              "params": {"textDocument": {"uri": uri}}})
        data = wait(3)["data"]
        send({"jsonrpc": "2.0", "id": 4, "method": "shutdown", "params": None})
        wait(4)
        send({"jsonrpc": "2.0", "method": "exit", "params": None})
    finally:
        try:
            proc.wait(timeout=20)
        except subprocess.TimeoutExpired:
            proc.kill()
    tokens, line, col = [], 0, 0
    for i in range(0, len(data), 5):
        dline, dcol, length, kind, _ = data[i:i + 5]
        line += dline
        col = dcol if dline else col + dcol
        tokens.append([line, col, length, legend[kind]])
    return tokens


def semantic_tokens(path, text, project, allow_server):
    """Semantic tokens of an elaborated file, from the cache or from the server; None if
    neither is available."""
    cache = os.path.splitext(path)[0] + ".sem.json"
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    if os.path.exists(cache):
        with io.open(cache, encoding="utf-8") as f:
            stored = json.load(f)
        if stored.get("sha256") == digest:
            return stored["tokens"]
    if not allow_server or not os.path.isdir(project):
        print("  no current semantic tokens for", os.path.basename(path),
              "(source changed, server not run): coloured from the text alone")
        return None
    print("  asking the Lean server for", os.path.basename(path), "(about half a minute)")
    try:
        tokens = lsp_semantic_tokens(project, path, text)
    except Exception as exc:                                    # noqa: BLE001
        print("  the Lean server failed (%s): coloured from the text alone" % exc)
        return None
    with io.open(cache, "w", encoding="utf-8", newline="\n") as f:
        json.dump({"sha256": digest, "tokens": tokens}, f)
    return tokens


def utf16_to_index(line):
    """Map from UTF-16 offsets in `line` to Python string indices."""
    table, off = {}, 0
    for i, ch in enumerate(line):
        table[off] = i
        off += 2 if ord(ch) > 0xFFFF else 1
    table[off] = len(line)
    return table


# ---------------------------------------------------------------- lexing

def is_start(ch):
    return ch == "_" or (ch.isalpha() and ch != "λ") or 0x2100 <= ord(ch) <= 0x214F


def is_cont(ch):
    return is_start(ch) or ch.isalnum() or ch in "'?" or 0x2080 <= ord(ch) <= 0x209C


def atom_end(line, i):
    j = i + 1
    while j < len(line) and is_cont(line[j]):
        j += 1
    return j


def is_capital(word):
    return word[0].isupper()


def comment_spans(lines):
    """Per line, the (start, end, class) spans of comments and strings."""
    spans = [[] for _ in lines]
    depth, start = 0, 0
    for n, line in enumerate(lines):
        i = 0
        if depth:
            start = 0
        while i < len(line):
            if depth:
                if line.startswith("/-", i):
                    depth += 1
                    i += 2
                elif line.startswith("-/", i):
                    depth -= 1
                    i += 2
                    if depth == 0:
                        spans[n].append((start, i, "C"))
                else:
                    i += 1
            elif line.startswith("/-", i):
                depth, start = 1, i
                i += 2
            elif line.startswith("--", i):
                spans[n].append((i, len(line), "C"))
                i = len(line)
            elif line[i] == '"':
                j = i + 1
                while j < len(line) and line[j] != '"':
                    j += 2 if line[j] == "\\" else 1
                spans[n].append((i, min(j + 1, len(line)), "S"))
                i = j + 1
            else:
                i += 1
        if depth:
            spans[n].append((start, len(line), "C"))
    return spans


BINDER_PATTERNS = [
    re.compile(r"[({\[⦃]\s*((?:[^\s:(){}\[\]⦃⦄,]+\s+)*[^\s:(){}\[\]⦃⦄,]+)\s*:(?!=)"),
    re.compile(r"[∀∃λ]\s*((?:[^\s:(){}\[\],]+\s+)*[^\s:(){}\[\],]+)\s*[,:]"),
    re.compile(r"\bfun\s+((?:[^\s:(){}\[\],=]+\s+)*[^\s:(){}\[\],=]+)\s*(?:=>|:)"),
    re.compile(r"\blet\s+([^\s:(){}\[\],←]+)"),
]


def highlight(lines, sem):
    """Per line, a list of (text, class or None)."""
    cspans = comment_spans(lines)
    semantic = [dict() for _ in lines]          # start index -> (end index, type)
    if sem is not None:
        for line, col, length, kind in sem:
            if line < len(lines):
                table = utf16_to_index(lines[line])
                if col in table and col + length in table:
                    semantic[line][table[col]] = (table[col + length], kind)

    def code_only(n):
        """Line n with comments and strings blanked out."""
        chars = list(lines[n])
        for a, b, _ in cspans[n]:
            chars[a:b] = " " * (b - a)
        return "".join(chars)

    # declarations: kind, the lines after `where`, and (without semantic tokens) binders
    forced = [dict() for _ in lines]            # start index -> class
    binders = [set() for _ in lines]
    kind, after_where, names = None, False, set()
    for n in range(len(lines)):
        code = code_only(n)
        words = code.split()
        if code[:1].strip():                    # a line that starts in column 0
            head = [w for w in words if w not in MODIFIERS]
            kind = head[0] if head and head[0] in DECL else None
            after_where, names = False, set()
        if kind is None:
            continue
        if sem is None:
            for pat in BINDER_PATTERNS:
                for m in pat.finditer(code):
                    names.update(w for w in m.group(1).split() if is_start(w[0]))
            binders[n] = names
        if after_where and code.startswith("  ") and code[2:3].strip():
            if kind in ("structure", "class"):
                for m in re.finditer(r"(?:^  |\[)([^\s:\[\]()]+)\s*:(?!=)", code):
                    if is_start(m.group(1)[0]):
                        forced[n][m.start(1)] = "P"
            elif kind in ("def", "instance", "abbrev") and ":=" in code:
                if is_start(code[2]):
                    forced[n][2] = "P"
        if kind == "inductive":
            m = re.match(r"\s+\|\s+(\S+)", code)
            if m and is_start(m.group(1)[0]):
                forced[n][m.start(1)] = "D"
        if re.search(r"\bwhere\b", code):
            after_where = True

    out = []
    for n, line in enumerate(lines):
        toks = []
        spans = {a: (b, c) for a, b, c in cspans[n]}
        i = 0
        decl_name = False       # the next name is the one being declared
        prev = None             # class of the last name, for projections without semantics
        while i < len(line):
            ch = line[i]
            if i in spans:
                end, cls = spans[i]
                toks.append((line[i:end], cls))
                i, prev = end, None
            elif i in semantic[n]:
                end, kind_ = semantic[n][i]
                word = line[i:end]
                if kind_ == "keyword":
                    cls = "T" if word in TYPE_NOTATION else None if word == "_" else "K"
                    decl_name = word in DECL and word != "instance"
                else:
                    cls = {"variable": "V", "property": "P"}.get(kind_)
                    cls = forced[n].get(i, cls)
                toks.append((word, cls))
                i = end
            elif ch in BINDER_SYMBOLS:
                toks.append((ch, "K"))
                i += 1
            elif ch.isdigit():
                j = i + 1
                while j < len(line) and (line[j].isdigit() or (
                        line[j] == "." and line[j + 1:j + 2].isdigit())):
                    j += 1
                after_dot = i > 0 and line[i - 1] == "." and i > 1 and (
                    is_cont(line[i - 2]) or line[i - 2] == ")")
                toks.append((line[i:j], "P" if after_dot else "N"))
                i = j
            elif is_start(ch):
                j = atom_end(line, i)
                word = line[i:j]
                dotted = i > 0 and line[i - 1] == "."
                chained = dotted and i > 1 and (is_cont(line[i - 2]) or line[i - 2] == ")")
                if i in forced[n]:
                    cls = forced[n][i]
                elif decl_name:
                    cls = "DT" if is_capital(word) else "D"
                elif sem is None and word in KEYWORDS and not dotted:
                    cls = "K"
                    decl_name = word in DECL and word != "instance"
                elif sem is None and not dotted and word in binders[n]:
                    cls = "V"
                elif sem is None and chained and (prev in ("V", "P") or line[i - 2] == ")"):
                    cls = "P"
                else:
                    cls = "T" if is_capital(word) else None
                if decl_name and cls in ("D", "DT") and line[j:j + 1] != ".":
                    decl_name = False
                toks.append((word, cls))
                prev = cls
                i = j
            else:
                if ch not in ". ":
                    prev = None
                    if not ch.isspace():
                        decl_name = False
                toks.append((ch, None))
                i += 1
        out.append(toks)
    return out


# ---------------------------------------------------------------- output

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--project", default=DEFAULT_PROJECT,
                    help="Lake project with Mathlib built, in which the server is run")
    args = ap.parse_args()
    for fname in sorted(ELABORATED):
        path = os.path.join(HERE, "lean", fname)
        with io.open(path, encoding="utf-8") as f:
            text = f.read()
        ok = semantic_tokens(path, text, args.project, True) is not None
        print(fname + ":", "tokens current" if ok else "no tokens")
        if not ok:
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
