# L(2,1)-Labeling of Subcubic Planar Graphs with Girth at Least 7

**Author:** Zhipeng Li  
**Version:** v2.0.0 (January 2027)

This repository contains a self-contained analytical proof, its complete pure Lean 4.37.1 (Core/Std, no Mathlib) formalization, the updated 9-page manuscript, and deterministic Python cross-check scripts proving that every finite simple planar graph with maximum degree at most 3 and girth at least 7 admits an $L(2,1)$-labeling into the linear palette $\{0, 1, \dots, 9\}$.

## Main Result

**Theorem.** Let $G$ be a finite simple planar graph such that $\Delta(G) \le 3$ and $g(G) \ge 7$ (with the convention $g(G) = +\infty$ if $G$ is acyclic). Then there exists an $L(2,1)$-labeling $f : V(G) \to \{0, 1, \dots, 9\}$; equivalently, $\lambda_{2,1}(G) \le 9$.

In the frozen Lean 4 specification (`Arena/Spec.lean`, v1.2.0), the theorem is stated as `Arena.Spec.Target` over finite componentwise combinatorial maps (`PlaneMap`) with Euler's equation $|V_C| + |F_C| = |E_C| + 2$, and proved by:

```lean
Proof.main_solution : Spec.Target
```

### Proof Outline

- **Local structural reductions:** A minimum-order counterexample is connected, has $\delta(G) \ge 2$ and $|V(G)| \ge 7$, and contains neither adjacent degree-2 vertices nor $2\text{--}3\text{--}2$ paths.
- **Rotation-system discharging:** Assigning initial charges $2\deg_G(v) - 6$ to vertices and $|\partial f| - 6$ to faces (total $-12$) and sending charge $1$ from each face to each incident degree-2 appearance forces a simple $7$-face $z\text{--}a\text{--}b\text{--}w\text{--}c\text{--}d\text{--}e\text{--}z$ with $\deg_G(z) = \deg_G(w) = 2$ and all other five vertices of degree $3$.
- **Fixed-key $7$-cycle list extension:** External list lower bounds $(|Z|, |A|, |B|, |W|, |C_0|, |D|, |E|) \ge (8, 4, 4, 8, 4, 3, 4)$ imply that the long path $e\text{--}d\text{--}c$ admits at least two legal ordered endpoint pairs, while the short-path blocking configurations for $a\text{--}b$ classify into $38$ full-blocking patterns ($14$ with $p = 2$, $24$ with $p = 3$) whose failing witnesses project to a unique key $(A, B)$ recovering $(e, c)$. Hence at least one pair extends to the whole $7$-cycle, a contradiction.

## Repository Layout

```text
.
├── .gitignore
├── CITATION.cff                            # CFF 1.2.0 metadata (type: software + preferred-citation)
├── README.md
├── lean-toolchain                          # Pinned to leanprover/lean4:v4.37.1
├── lakefile.toml                           # Pure Core/Std Lean project (no external packages)
├── Arena/
│   ├── Basic.lean                          # Shared verifier prelude
│   ├── Spec.lean                           # Frozen target specification (v1.2.0)
│   ├── Proof.lean                          # Bundled complete proof (7,988 lines, 345,894 bytes)
│   └── Audit.lean                          # Type-binding and #print axioms audit module
├── paper/
│   ├── planar_girth7_L21_paper.pdf         # Updated English manuscript (9 pages, 616,752 bytes)
│   ├── planar_girth7_L21_paper.html        # KaTeX + inline SVG source matching the PDF
│   ├── main.tex                            # AMS LaTeX + TikZ source
│   ├── references.bib                      # Bibliography (15 entries)
│   └── build.ps1                           # Build script (Chrome/KaTeX default, or Tectonic)
├── scripts/
│   ├── test.py                             # Standalone finite regression check (from attempt_002)
│   ├── girth7_face_certificate_exact.py    # Exact enumeration check of local list lemmas (v1.0.x)
│   └── girth7_fixed_ab_check.py            # Reverse check over all 44,100 fixed (A, B) pairs (v1.0.x)
└── provenance/
    ├── gate_report.json                    # Researcher-mode clean-room gate report (PASS, 2027-01-01)
    ├── problem_manifest.json               # Frozen problem specification manifest (v1.2.0)
    ├── submission_manifest.json            # Candidate bundle manifest (attempt_002)
    └── source_manifest.sha256              # SHA-256 digests of the reproducibility bundle
```

## Verification & Reproduction

### 1. Lean 4.37.1 Kernel Verification (Pure Core/Std, No Mathlib)

Requires Lean 4.37.1 and Lake (no network access or Mathlib download required):

```bash
lake build Arena.Audit
lake env leanchecker Arena.Audit
```

Verified clean-room result:

- Target type check: `Proof.main_solution : Spec.Target`
- Kernel axioms (`#print axioms`): strictly `[propext, Classical.choice, Quot.sound]`
- Zero `sorry`, zero `admit`, zero `sorryAx`, zero custom axioms, zero Mathlib dependency
- `leanchecker` exit code: `0`

### 2. Python Finite Sanity Checks (Standard Library Only)

```bash
python -I -B scripts/test.py
python -B scripts/girth7_face_certificate_exact.py
python -B scripts/girth7_fixed_ab_check.py
```

`scripts/test.py` checks `5,292,000` long-path list triples and `108,900` short-path residual list pairs over `{0, ..., 9}`. These scripts serve solely as finite regression/cross-checks and do not replace the Lean 4 kernel proof.

## File Integrity (SHA-256)

| File | SHA-256 |
| --- | --- |
| `Arena/Basic.lean` | `6e98f19d1cdbfac5b88bd46c3d45f78cf5a3ee8836aee76fed1e16a3d41a3398` |
| `Arena/Spec.lean` | `a440a4e9344b6a8dc039d63b4dcbdc290a4156ad83725232018da7e8edc5069a` |
| `Arena/Proof.lean` | `d12a1a079f868550fd2d006d76ff60c6166bf9757c72c1da001636a7d9ef6898` |
| `Arena/Audit.lean` | `7d35c69f2e3d84d181cd8e5dde271aa696107831638ab7ce4b7011706f259d87` |
| `scripts/test.py` | `5b138605354208934d7066655f4372ae6de2c5700c4799e9a3467f0efcb16e6e` |
| `paper/planar_girth7_L21_paper.pdf` | `6b7a96a7c27b80ed5c259c80a8e4bf2e84e770a204c786623c6fc6d391e542d6` |
| `scripts/girth7_face_certificate_exact.py` | `e536a81e99141149a1117d39e1a24a2c5296c2d4d4573cf6974d71f4b01e752d` |
| `scripts/girth7_fixed_ab_check.py` | `701f5b505eb7878643d9c3c74656fbb02a99f9d165f5241a4f0db386ac462ad4` |

## Scope & Governance Boundaries

- **Girth $g \le 6$ is not covered.** The theorem applies strictly to finite simple planar graphs with $\Delta(G) \le 3$ and $g(G) \ge 7$. The general Griggs–Yeh conjecture for $\Delta = 3$ planar graphs remains untouched.
- **Combinatorial maps vs. geometric planarity.** `Arena.Spec.PlaneMap` encodes planarity as a componentwise finite rotation system with surjective face-orbit codes and Euler's equation $|V_C| + |F_C| = |E_C| + 2$. The classical topological equivalence between such combinatorial maps and cellular sphere embeddings is standard background and is not formalized in Lean.
- **No priority claim.** No claim of priority or novelty in the literature is made.
- **Project review status.** The included `provenance/gate_report.json` records a researcher-mode automated gate `PASS` (dated 2027-01-01). Formal `inbox/P002` submission and an independent `reviews/P002` Gemini audit verdict are pending.

## Declaration of AI-Assisted Tools

Large language model (AI) tools were used to assist with proof exploration, Lean 4 formalization, supplementary finite-enumeration verification scripts, and manuscript drafting. All mathematical arguments in the manuscript form a complete, self-contained analytical proof that stands independently of AI output or computer search, and the formal proof `Arena.Proof.main_solution : Arena.Spec.Target` is machine-checked by the Lean 4.37.1 kernel and `leanchecker` against the frozen specification `v1.2.0` using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The author takes full responsibility for the mathematical correctness, presentation, and integrity of this work.
