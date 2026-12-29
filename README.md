# L(2,1)-Labeling of Subcubic Planar Graphs with Girth at Least 7

**Author:** Zhipeng Li  
**Version:** v1.0.1 (December 2026)

This repository hosts the manuscript and supplementary deterministic verification scripts for a self-contained proof that every finite simple planar graph with maximum degree at most 3 and girth at least 7 admits an $L(2,1)$-labeling into the linear palette $P = \{0, 1, \dots, 9\}$.

## Main Result

**Theorem 1.1.** Let $G$ be a finite simple planar graph such that $\Delta(G) \le 3$ and $g(G) \ge 7$ (with the convention $g(G) = +\infty$ if $G$ is acyclic). Then there exists an $L(2,1)$-labeling $f: V(G) \to \{0, 1, \dots, 9\}$; equivalently, $\lambda_{2,1}(G) \le 9$.

*(The palette $\{0, 1, \dots, 9\}$ is linear—its adjacency structure is the path graph $P_{10}$, not the cyclic group $\mathbb{Z}_{10}$.)*

### Proof Outline

- **Local structural reductions (Section 3):** A minimum-order counterexample $G$ is connected, has minimum degree $\delta(G) \ge 2$ and $|V(G)| \ge 7$, and contains neither adjacent degree-2 vertices nor $2\text{--}3\text{--}2$ paths.
- **Rotation-system discharging (Section 4):** Assigning initial charges $2\deg_G(v) - 6$ to vertices and $|\partial f| - 6$ to faces (total $-12$) and discharging $1$ unit from each face to each incident degree-2 appearance along facial closed walks leaves every face of length $\ge 8$ and every $7$-face with at most one degree-2 vertex with non-negative charge. Thus $G$ must contain a simple $7$-face $z\text{--}a\text{--}b\text{--}w\text{--}c\text{--}d\text{--}e\text{--}z$ with $\deg_G(z) = \deg_G(w) = 2$ and all other five vertices of degree $3$.
- **Fixed-key $7$-cycle list extension (Section 5):** External list lower bounds $(|Z|, |A|, |B|, |W|, |C_0|, |D|, |E|) \ge (8, 4, 4, 8, 4, 3, 4)$ imply analytically that (i) the long path $e\text{--}d\text{--}c$ admits at least two distinct legal ordered endpoint pairs; (ii) the short-path blocking configurations for $a\text{--}b$ classify into exactly $38$ full-blocking patterns ($14$ with $p = 2$ and $24$ with $p = 3$); and (iii) every failing witness projects to the same fixed key $(A, B)$, which uniquely recovers $(e, c)$ from the connected component of $P_{10}[A \cup B]$ intersecting $A \cap B$. Hence at least one long-path pair extends to the entire $7$-cycle, a contradiction.

## Scope & Verification Note

- The theorem applies **strictly** to finite simple planar graphs with $\Delta(G) \le 3$ and $g(G) \ge 7$. It does **not** cover girth $\le 6$, general subcubic planar graphs, or the general Griggs–Yeh conjecture.
- No claim of priority or novelty in the literature is made.
- Sections 2–6 form a complete, self-contained analytical proof that stands independently of computer search. The Python scripts in `scripts/` serve solely as independent cross-checks of the finite local list lemmas over $\{0, \dots, 9\}$.
- Machine-checked formalization in Lean 4 is not included in v1.0.1 and is left for future work.

## Repository Layout

```text
.
├── .gitignore
├── CITATION.cff
├── README.md
├── paper/
│   ├── planar_girth7_L21_paper.pdf     # Publication-ready English manuscript (14 pages)
│   └── planar_girth7_L21_paper.html    # Editable HTML + KaTeX + vector SVG source
└── scripts/
    ├── girth7_face_certificate_exact.py # Exact enumeration check of Lemmas 5.3, 5.6, and 5.7
    └── girth7_fixed_ab_check.py         # Reverse check over all 44,100 fixed (A, B) list pairs
```

## Independent Cross-Check Reproduction

Both scripts use only the Python 3 standard library:

```bash
python -B scripts/girth7_face_certificate_exact.py
python -B scripts/girth7_fixed_ab_check.py
```

Verified outputs:

- `girth7_face_certificate_exact.py`:
  - Long-path $(4, 4, 3)$ tables: `5,292,000`; minimum endpoint pairs: `2`
  - Short-list pairs ($|X|, |Y| \in \{3, 4\}$): `108,900`; no-legal: `0`; single-side: `0, 0`; full-blocking patterns: `{2: 14, 3: 24}`
  - Relaxed bad-endpoint records: `456`; distinct keys `(A, B)`: `408`; max bad pairs per key: `1`
- `girth7_fixed_ab_check.py`:
  - Fixed 4-list pairs `(A, B)`: `44,100`; bad-key count: `408`; max bad `(e, c)` pairs per key: `1`

## File Integrity (SHA-256)

- `paper/planar_girth7_L21_paper.pdf`: `e1d10eae4cf5e068d83112c412f90845a1db2b15a38a4c48cacd5fea1b66f90c`
- `paper/planar_girth7_L21_paper.html`: `9526c43d1558d015d8110ab2fe27edb60f846741ff203464b2473b5d0c459cd9`
- `scripts/girth7_face_certificate_exact.py`: `e536a81e99141149a1117d39e1a24a2c5296c2d4d4573cf6974d71f4b01e752d`
- `scripts/girth7_fixed_ab_check.py`: `701f5b505eb7878643d9c3c74656fbb02a99f9d165f5241a4f0db386ac462ad4`

## Declaration of AI-Assisted Tools

Large language model (AI) tools were used to assist with proof exploration, manuscript drafting, and writing the supplementary finite-enumeration verification scripts. All mathematical results in Sections 2–6 are presented as a complete, self-contained analytical proof that stands independently of any AI output or computer search; in addition, the finite local list lemmas in Section 5 were independently verified by deterministic exact enumeration over $\{0, \dots, 9\}$. The author takes full responsibility for the mathematical correctness, presentation, and integrity of this manuscript.
