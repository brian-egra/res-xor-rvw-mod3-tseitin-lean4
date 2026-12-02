# A Zero-Dependency Lean 4 Formalization of Exponential Lower Bounds for DAG-Like Res(⊕) and Bounded-Top-Fan-In Bipolar Depth-3 Systems on Explicit Constant-Width Mod₃-Tseitin Expanders

**Author:** Brian Daley (`brian@egra.ai`, Egra)  
**Date:** December 2, 2026  
**License:** MIT ([LICENSE](LICENSE))  
**Toolchain:** Lean 4.35.0 (`leanprover/lean4:v4.35.0`), zero Mathlib, zero external imports

---

## Overview

This repository contains a standalone, zero-dependency Lean 4.35.0 formalization (`9,811` lines, `456` proved theorems, standard Lean core axioms `[propext, Classical.choice, Quot.sound]` only) and accompanying paper (`paper/main.tex`, `paper/main.pdf`) mechanizing unconditional exponential proof-size lower bounds on an explicit infinite family of constant-width, linear-size, unsatisfiable Boolean CNFs.

Everything in `lean/ResXorRVWMod3Tseitin.lean` is proved from first principles using only Lean's built-in core library (no Mathlib, no external packages, no real or complex number libraries, and no randomness):

1. **Finite-field & spectral base expander (`LD(32, 8)`):** Direct construction of $\mathbb{F}_{32} = \mathbb{F}_2[t]/(t^5 + t^2 + 1)$, field axioms, character duality, character orthogonality, synthetic division root bounds, exact integer Walsh–Hadamard Parseval identities, and proof of $\lambda(\mathrm{LD}(32, 8)) \le 1/4$ (`ld32Graph_L2NormBound`; denoted $\mathrm{LD}_{32,7}$ in RVW §5.2 following Alon–Goldreich–Håstad–Peralta 1992 and Alon–Roichman 1994, where $7$ is the polynomial degree and the eight coordinates are $a b^0, \dots, a b^7$).
2. **Pure-integer Reingold–Vadhan–Wigderson (2002) zig-zag expanders:** Direct $\mathbb{Z}$-valued $L^2$ operator-norm bounds for graph squaring (`L2NormBound_square`) and zig-zag composition (`L2NormBound_zigzag`), yielding an explicit infinite family $G_k$ on $N_k = (2^{40})^{k+1}$ vertices of constant degree $d = 2^{20}$ with $\lambda(G_k) \le 1/2$ (`rvwExpander_L2NormBound`).
3. **Loop-free extraction, boundary expansion, and constructive spanning trees:** Extraction of loop-free directed graphs $H_k$ (`rotGraphToMod3`), pure-integer Laplacian cut bounds, $(N_k/4, 98304 N_k)$-boundary expansion, anti-degeneracy edge bounds $262{,}140 N_k \le m_E(k) \le 524{,}288 N_k$, and constructive greedy spanning-tree extraction (`exists_spanning_tree_of_cut_pos`).
4. **Grigoriev–BGIP $\mathbb{F}_4$ pseudo-ideals & chord bases:** 1-hot Boolean $\mathrm{Mod}_3$-Tseitin CNFs $\Phi_k$ on $n_k = 2 m_E(k)$ variables, exact 3-ary $\mathbb{F}_4$ Fourier embedding, pseudo-ideal vanishing on degree-$D$ Polynomial Calculus derivations (`mod3_tseitin_pc_deriv_vanishes`), and $\mathbb{F}_2$-linear independence of the spanning-tree chord monomials modulo degree-$D$ PC (`mod3_tseitin_chord_linIndepMod`).
5. **Deterministic common-multiplier DAG collapse & semantic completeness:** Extension-variable-free common-multiplier DAG collapse (`common_multiplier_dag_collapse`), affine-codimension binomial rank (`mul_affine_codim_span_binom`), deterministic bounded-top-fan-in bipolar depth-3 rank bound (`bipolar_depth3_bounded_topfanin_rank_bound`), semantic completeness / non-vacuity (`exists_dagResXor_of_unsat`, `rvwMod3LinCNF_nonempty_refutation`, `rvwMod3CNF_nonempty_bipolar_refutation`), and the unified five-part flagship theorem `resXor_and_bipolar_rvw_mod3_tseitin_main`.

---

## Main Theorem & Explicit Constants

Theorem `ResXorRVWMod3Tseitin.resXor_and_bipolar_rvw_mod3_tseitin_main` proves unconditionally that for every $k \in \mathbb{N}$:

| Parameter / Statement | Exact Formalized Value / Bound |
|---|---|
| Vertex count $N_k = \text{\texttt{rvwSize}}\,k$ | $(2^{40})^{k+1}$ (strictly increasing in $k$) |
| Expander degree $d = \text{\texttt{dExp}}$ | $2^{20} = 1{,}048{,}576$ (constant, independent of $k$) |
| Spectral bound | $4 \|A_{G_k} f\|_2^2 \le d^2 \|f\|_2^2$ for all zero-sum $f \colon \mathrm{Fin}\,N_k \to \mathbb{Z}$ ($\lambda \le 1/2$) |
| Loop-free edge count $m_E(k)$ | $262{,}140\,N_k \le m_E(k) \le 524{,}288\,N_k$ |
| Boolean variables $n_k$ | $2\,m_E(k) = \Theta(N_k)$ |
| Unsatisfiability | $\Phi_k$ is semantically unsatisfiable (`rvwMod3CNF_unsat`) |
| Clause width | $\le 2d = 2^{21} = 2{,}097{,}152$ (constant) |
| Clause count $|\Phi_k|$ | $\le m_E(k) + N_k \cdot 3^{2^{20}} = O(n_k)$ (linear in $n_k$, astronomical constant) |
| Semantic completeness | `Nonempty (DagResXor (rvwMod3LinCNF k))` and existence of a $\Pi_3^\oplus(1)$ semantic proof DAG (non-vacuity) |
| Unrestricted DAG $\mathrm{Res}(\oplus)$ size | $|\pi| \ge 2^{\lfloor N_k / 26215 \rfloor} \approx 2^{n_k / 2^{35}}$ |
| Bounded-top-fan-in bipolar depth-3 $\Pi_3^\oplus(t) \cup \Sigma_3^\oplus(t)$ ($1 \le t \le 1000$) | $|\pi| \cdot t \ge 2^{\lfloor N_k / 26215 \rfloor}$ |

Even at $k = 0$ ($N_0 = 2^{40}$), the proven size lower bound $2^{\lfloor 2^{40}/26215 \rfloor} = 2^{41,942,080}$ exceeds the formula-size upper bound $m_E(0) + N_0 \cdot 3^{2^{20}} \le 2^{1,661,995}$ by a factor exceeding $2^{4 \times 10^7}$, though individual instances $\Phi_k$ are purely asymptotic and far too large to materialize explicitly.

---

## Prior-Art Positioning and Scope

This work is a **formal-verification and mechanized proof-complexity artifact**; it does **not** claim a new proof-system separation beyond the September–November 2026 literature:

- **K. Braun (`arXiv:2609.23015`, Sept 2026)** established the first unconditional exponential lower bound ($2^{\Omega(n/\log^2 n)}$ on $\mathrm{bitPHP}$) for unrestricted DAG-like $\mathrm{Res}(\oplus)$, introduced the common-multiplier method, and provided the first Lean 4 formalization of a general DAG-like $\mathrm{Res}(\oplus)$ lower bound.
- **S. Pang (`arXiv:2610.00837`, Oct 2026)** introduced the extension-variable-free common-multiplier and multiplication-map rank framework showing that linear Polynomial Calculus degree on any constant-width CNF yields $2^{\Omega(n)}$ size lower bounds in $\mathrm{Res}(\mathrm{PC}_r/\mathbb{F}_p)$ (including $\mathrm{Res}(\oplus)$), which combined with Grigoriev (1998) and Buss–Grigoriev–Impagliazzo–Pitassi (2001) already implies $2^{\Omega(n)}$ DAG-like $\mathrm{Res}(\oplus)$ bounds on explicit constant-width $\mathrm{Mod}_3$-Tseitin expanders.
- **J. Conneryd (`arXiv:2610.40397`, Oct 2026)** proved that random $k$-CNFs satisfy a Polynomial Calculus degree lower bound of $n/2 - O(n/\sqrt{k})$ over every field together with a nearly matching upper bound $n/2 - (n \ln k)/(2k) + O(n/k)$, and combined the lower bound with Pang's tradeoff to obtain an $\exp(\Omega(\sqrt{k}\log n))$ size lower bound for depth-2 $\mathrm{AC}^0[p]$-Frege on random $k$-CNFs (super-polynomial up to $k = O(\log n)$), while illuminating the $n/2$ barrier for stronger $\mathrm{AC}^0[p]$-Frege systems.
- **Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, and I. Tzameret (`ECCC TR26-316`, Nov 2026)** proved $2^{\Omega(n)}$ lower bounds for unbounded-fan-in semantic $\Sigma\Pi\Sigma$-PC over $\mathbb{F}_2$ (as well as super-polynomial bounds for $\Sigma\Pi\Sigma\Pi$-PC and depth-$d$ $\mathrm{AC}^0[2]$-Frege on deep formulas). Since any $\Pi_3^\oplus(t) \cup \Sigma_3^\oplus(t)$ line expands into a $\Sigma_{\le 2^t}\Pi\Sigma$ circuit, constant-top-fan-in ($t \le 1000$) bipolar depth-3 systems embed into semantic $\Sigma\Pi\Sigma$-PC with a $2^t$ factor; our deterministic chord-basis argument avoids the $2^t$ factor (losing only linear $t$) on explicit constant-width linear-size CNFs, but structurally requires degree $d > 48 t$ and cannot treat $t = \omega(1)$ on constant-degree expanders.

**Open problems not solved here:** Unrestricted unbounded-top-fan-in depth-3 $\mathrm{AC}^0[2]$-Frege on CNFs and $\mathrm{P} \neq \mathrm{NP}$ remain completely open.

---

## Repository Layout

```text
.
├── LICENSE                         # MIT License (Copyright 2026 Brian Daley)
├── README.md                       # This file
├── SHA256SUMS.txt                  # SHA-256 checksums of all shipped files
├── lean/
│   ├── ResXorRVWMod3Tseitin.lean   # Self-contained Lean 4.35.0 formalization (9,811 lines, 456 theorems)
│   ├── lakefile.lean               # Zero-dependency Lake package manifest
│   ├── lean-toolchain              # leanprover/lean4:v4.35.0
│   └── verify_lean.sh              # Kernel check (-DwarningAsError=true), token audit, #print axioms
├── paper/
│   ├── main.tex                    # LaTeX source (amsart, deterministic build, zero warnings/boxes)
│   └── main.pdf                    # Deterministically compiled PDF (Pass 2 == Pass 3 byte-identical)
└── scripts/
    └── verify_artifact.py          # Stdlib-only Python 3 audit (0 asserts, 5–6 tamper negative controls)
```

---

## Reproducing All Verification Checks

### 1. Checksum Integrity
```bash
shasum -a 256 -c SHA256SUMS.txt     # macOS
# or:
sha256sum -c SHA256SUMS.txt         # Linux
```

### 2. Full Lean 4.35.0 Kernel Compilation, Forbidden-Token Audit, and `#print axioms`
```bash
./lean/verify_lean.sh               # optional: LEAN_JOBS=2 LEAN_BIN=/path/to/lean ./lean/verify_lean.sh
```
Verifies:
- `0` forbidden tokens (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `extern`, `partial`, `import`, `set_option`, `opaque`, `LocalInstance`, `Quot.lift`) in comment-stripped code;
- `lean -j 2 -DwarningAsError=true lean/ResXorRVWMod3Tseitin.lean` exits with code `0`, zero errors, zero warnings (~30–45 s on 2 cores, load-dependent);
- `#print axioms` on all 20 flagship theorems depends strictly on `[propext, Classical.choice, Quot.sound]`.

### 3. Independent Python Audit & Tamper Negative Controls (`PYTHONOPTIMIZE=1` Safe)
```bash
PYTHONOPTIMIZE=1 python3 -O scripts/verify_artifact.py
# To also run live Lean verification + the 6th live-Lean tamper control:
PYTHONOPTIMIZE=1 python3 -O scripts/verify_artifact.py --lean-bin "$(command -v lean)" --lean-jobs 2
```
Checks:
- Self-AST audit confirming zero Python `assert` statements;
- Lean source line count (`9,811`), exact theorem count (`456`, including dotted `F4.*` declarations), flagship declaration inventory (`20/20`), and comment-stripped forbidden-token scan (same 13 tokens as `lean/verify_lean.sh`);
- Independent finite-field arithmetic check for $\mathbb{F}_{32} = \mathbb{F}_2[t]/(t^5 + t^2 + 1)$ (field axioms, dual character, exact orthogonality);
- Independent integer check of the full RVW / BGIP / chord-basis / Bernoulli parameter chain for $k \in \{0, 1, 2, 5, 10\}$ and $t \in \{1, 2, 10, 100, 1000\}$;
- Five static, algebraic, and parameter subprocess tamper negative controls (`sorry`, `axiom`, `native_decide`, corrupted $\mathbb{F}_{32}$ dual, and out-of-range $t = 1021$), plus a sixth live-Lean kernel tamper control when `--lean-bin` is supplied, verifying every tamper attempt is rejected with exit code `1`.

### 4. Reproducible PDF Build
```bash
cd paper
SOURCE_DATE_EPOCH=1764633600 TZ=UTC pdflatex -interaction=nonstopmode -halt-on-error main.tex
SOURCE_DATE_EPOCH=1764633600 TZ=UTC pdflatex -interaction=nonstopmode -halt-on-error main.tex
SOURCE_DATE_EPOCH=1764633600 TZ=UTC pdflatex -interaction=nonstopmode -halt-on-error main.tex
```
Compiles deterministically (Pass 2 == Pass 3 byte-identical) with zero LaTeX warnings and zero Overfull/Underfull boxes.
