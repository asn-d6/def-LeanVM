# LeanVM foundations

A web book (mdBook) of the definitions behind LeanVM's security statement, after Chiesa and
Yogev. Each definition has its Lean 4 version beside it, and a note on its analogue in
leanVM.

1. Interactive oracle proofs: syntax, perfect completeness, round-by-round knowledge
   soundness.
2. Non-interactive arguments: syntax, completeness, straight-line knowledge soundness.
3. Compilers from the first to the second, as an interface.

Authors: George Kadianakis, Dmitry Khovratovich, Benedikt Wagner.

## Build

`python3 make_book.py --build`, then open `book/index.html` (`--serve` for a local
server). Needs Python 3, node and mdBook 0.5. A push to `v0_demo` builds the book the same
way and publishes it with GitHub Pages (`.github/workflows/pages.yml`).

## Files

- `text.md.in`: the text, with placeholders for the Lean blocks (`{{lean:name}}`,
  `{{leansmall:title|name}}`) and for the notes (`{{hint:key}}`).
- `lean/Foundations.lean`: the Lean. A placeholder names a snippet of it, marked
  `-- %<name` … `-- %>`. It type-checks against Mathlib (Lean 4.32). It also holds Lean
  that the text does not show (a generic BCS compiler and the LeanVM proof).
- `lean/Foundations.sem.json`: Lean's semantic tokens for the colours, with a hash of the
  source. After a change of `Foundations.lean`, run `python3 highlight.py` (it starts the
  Lean server in a project with Mathlib built; `--project DIR`).
- `hints.py`: the notes on leanVM (pull request 916, head `ab5e5176d`), VCVio and ArkLib.
- `intro.md`: the introduction page.
- `make_book.py`: writes `src/`. `highlight.py`: the colours of the Lean.
- `theme/`: colours, layout of the blocks and the controls. `katex/`: KaTeX 0.16.22 (MIT
  license), which typesets the formulas when the book is made.
- `src/` and `book/` are made files.

## Source and licence

The definitions follow Alessandro Chiesa and Eylon Yogev, *Building Cryptographic Proofs
from Hash Functions*, version 1.2 (25 March 2026). Text marked "added" is not in the book.

- Book: <https://snargsbook.org/>
- Source: <https://github.com/hash-based-snargs-book/hash-based-snargs-book>
- Licence: [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/)

This text is under the same licence.
