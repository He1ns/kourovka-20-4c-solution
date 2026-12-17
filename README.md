# A Unified Computer-Free Counterexample to Kourovka Notebook Problem 20.4(c) for Both \(p=5\) and \(p=7\)

> **Problem:** Kourovka Notebook Problem 20.4(c)  
> **Title:** A Unified Computer-Free Counterexample to Kourovka Notebook Problem 20.4(c) for Both p=5 and p=7  
> **Author:** Gaoli Liu (heins001@qq.com)  
> **Project page:** <https://he1ns.github.io/kourovka-20-4c-solution/>  
> **PDF:** <https://github.com/He1ns/kourovka-20-4c-solution/raw/main/paper/kourovka_20_4c_solution.pdf>  
> **Summary:** A unified, computer-free negative solution to Kourovka Notebook Problem 20.4(c) for both p=5 and p=7: finite solvable cut groups G_5 and G_7 with exp(O_p(G_p)) = p^2 > p, with GAP 4, Python, and Lean 4 verification.

**Author:** Gaoli Liu · **Email:** heins001@qq.com  
**Repository:** <https://github.com/He1ns/kourovka-20-4c-solution>  
**License:** MIT

## Abstract

We answer Problem 20.4(c) of the *Kourovka Notebook* (posed by A. Bächle) in the negative for both \(p=5\) and \(p=7\). For every prime \(p\), let

\[
G_p=(C_p\wr C_p)\rtimes(C_{p-1}\times C_{p-1})
\]

be the affine wreath product of order \(p^{p+1}(p-1)^2\). We give an elementary, completely computer-free proof that \(G_p\) is a finite solvable cut (inverse semi-rational) group if and only if \(p\in\{2,3,5,7\}\), while its largest normal \(p\)-subgroup \(O_p(G_p)\cong C_p\wr C_p\) has exponent \(p^2\). In particular, \(G_5\) and \(G_7\) refute Problem 20.4(c) for \(p=5\) and \(p=7\), respectively. We further show that the complement \(C_{p-1}\times C_{p-1}\) is minimal for the cut property, and that the full upper triangular Borel group \(B_n(\mathbb F_p)\) fails to be cut for all \(p\ge 5\) and \(n\ge 7\).

## Main results

- **Theorem 1.** For every prime \(p\), \(G_p\) is a cut group iff \(p\in\{2,3,5,7\}\), and \(G_p\) is rational iff \(p\in\{2,3\}\).
- **Explicit counterexamples.**
  - \(G_5\) has order \(250{,}000\), with \(\exp O_5(G_5)=25\nmid 5\).
  - \(G_7\) has order \(207{,}532{,}836\), with \(\exp O_7(G_7)=49\nmid 7\).
- **Proposition 3.** For \(p\in\{5,7\}\), no proper subgroup \(K<C_{p-1}\times C_{p-1}\) yields a cut group \((C_p\wr C_p)\rtimes K\).
- **Proposition 4.** For every prime \(p\ge 5\) and integer \(n\ge 7\), the upper triangular Borel group \(B_n(\mathbb F_p)\) is not a cut group.

## Verification summary

The paper's proofs are computer-free. Every result has additionally been checked by independent computational and formal methods.

| Layer | Scope | Result |
|---|---|---|
| Paper | Theorem 1, Corollary 2, Proposition 3, Proposition 4 | Complete elementary proof |
| GAP 4.16.1 | All 115 conjugacy classes and character table of \(G_5\); all 3,689 conjugacy classes of \(G_7\); \(3+7\) minimality witnesses; \(A_7\) obstruction over \(\mathbb F_5,\mathbb F_7,\mathbb F_{11}\) | 67 PASS, 0 errors |
| Python 3.12.14 | Independent class/order audit, cut failures, report SHA-256 | All assertions pass |
| Lean 4 / Mathlib v4.37.0-rc2 | 7 top-level theorems: full `iff` characterizations, \(G_5,G_7\), both \(B_n\) obstruction theorems | Build succeeds; no `sorry`, `admit`, custom `axiom`, or `native_decide`; only standard axioms |

Locked fingerprints:

```text
SCRIPT_SHA256=11685e17eda372ac401f01250b5da7041f1e3aff59c541c37506a63c026d90b0
REPORT_SHA256=6521fddabe57beec0fcea89927e5dd220f84c05167a3828182f4529f5c270283
```

The Lean 4 top-level theorems audited with `#print axioms` all depend only on

```text
propext, Classical.choice, Quot.sound
```

## Repository layout

```text
paper/
  kourovka_20_4c_solution.tex
  kourovka_20_4c_solution.pdf
verification/
  verify_kourovka_20_4c.g
  gap_verification.log
  verify_kourovka_20_4c.py
  verification_report.json
lean/
  lean-toolchain
  lakefile.lean
  Kourovka204c.lean
  Kourovka204c/
    Defs.lean
    SylowExponent.lean
    MainTheorem.lean
    Theorem1Complete.lean
    BorelObstruction.lean
docs/
  index.html
README.md
LICENSE
.gitignore
```

## Reproduction

### GAP

```bash
cd verification
gap -q verify_kourovka_20_4c.g
```

The script prints all assertions and ends with `ALL GAP VERIFICATION ASSERTIONS PASSED!`.

### Python

```bash
cd verification
python3 verify_kourovka_20_4c.py
```

The script regenerates `verification_report.json` and prints the report SHA-256.

### Lean 4

```bash
cd lean
lake update
lake exe cache get   # optional: use prebuilt Mathlib oleans
lake build Kourovka204c
```

The project uses `leanprover/lean4:v4.37.0-rc2` and requires Mathlib `v4.37.0-rc2`. The published `lean/lakefile.lean` points to the upstream Mathlib Git repository; for a local offline Mathlib checkout, replace the `require mathlib` line with the local path.

### Paper

```bash
cd paper
pdflatex -interaction=nonstopmode kourovka_20_4c_solution.tex
pdflatex -interaction=nonstopmode kourovka_20_4c_solution.tex
```

## Citation

```bibtex
@misc{Liu2026Kourovka204c,
  author       = {Gaoli Liu},
  title        = {A Unified Computer-Free Counterexample to Kourovka Notebook Problem 20.4(c) for Both p=5 and p=7},
  year         = {2026},
  howpublished = {Preprint and software release},
  url          = {https://github.com/He1ns/kourovka-20-4c-solution}
}
```

## License

MIT License. Copyright (c) 2026 Gaoli Liu.
