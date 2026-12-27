# Breaking the Silver Rate to 13/10 via Cross-Branch Block-Level Coupled PEP (B-PEP)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25663577.svg)](https://doi.org/10.5281/zenodo.25663577)

**Author:** Aitian Zhang ([ORCID: 0009-0004-9968-8868](https://orcid.org/0009-0004-9968-8868), School of Computer Science and Technology, Tongji University, Shanghai, China)  
**Date:** December 27, 2026 (v1.0.1)  
**Zenodo Preprint Concept DOI (always resolves to latest version):** https://doi.org/10.5281/zenodo.25663577 (v1.0.1 DOI: https://doi.org/10.5281/zenodo.25680336; v1.0.0 DOI: https://doi.org/10.5281/zenodo.25663578)  
**Optimization Online:** Submitted (`Pending Review`, EPrint ID `38958`)  
**License:** CC BY 4.0 (manuscript, figures, data) / MIT (Python & Lean 4 code)

## Overview

This repository contains the complete manuscript, exact rational certificates, zero-float independent Python verifiers, pure-kernel **Lean 4.37.1** formalization (zero Mathlib, zero `sorry`, zero `native_decide`), and end-to-end Google Colab numerical benchmark suite for:

> **Breaking the Silver Rate to $13/10$ via Cross-Branch Block-Level Coupled PEP and Deterministic-Horizon Randomized Gradient Descent**

For minimizing any $L$-smooth convex function $f:\mathbb{R}^d\to\mathbb{R}$ ($d \ge 1$) by plain randomized predetermined gradient descent (gradient-only, no function values, no initial distance bound $R$, no momentum, no adaptivity), we establish three dimension-free expected convergence rates strictly improving both the Silver Stepsize barrier $s = \log_2(1+\sqrt{2}) \approx 1.271553$ and Divilkovskiy's (`arXiv:2612.38130`) $p = 51/40 = 1.275$:

| Certified Tree | Exact Exponent $p$ | Gain over Silver vs. D26 | Positively Rational-Weighted Squares | Deterministic Horizon $T$? | Base Threshold $M_{\text{base}}$ | Strongly Convex Restart Complexity |
|---|---:|---:|---:|---|---:|---|
| **5-Block Swap-Sym** | **$32/25 = 1.280$** | **$2.45\times$** | 6 | **Yes (strictly det. $N(M)$, 0 rej.)** | 10 | $O(\kappa^{25/32}(1 + \log_+(L\|x_0-x^\star\|^2/\varepsilon)))$ |
| **4-Block Comb** | **$129/100 = 1.290$** | **$5.35\times$** | **4** | No (Markov $\Pr \ge 1/2$) | 13 | $O(\kappa^{100/129}(1 + \log_+(L\|x_0-x^\star\|^2/\varepsilon)))$ |
| **8-Block Comb** | **$13/10 = 1.300$** | **$8.25\times$** | 10 | No (Markov $\Pr \ge 1/2$) | 21 | **$O(\kappa^{10/13}(1 + \log_+(L\|x_0-x^\star\|^2/\varepsilon)))$** |

## One-Command Independent Verification

### 1. Pure-stdlib Zero-Float Python Verification (`python -O` safe)
```bash
python -O scripts/verify_certificates.py
python -O scripts/verify_from_raw_definition.py
```
- `verify_certificates.py` rejects any float literals in `certificates/certs_exact.json`, checks topological parent-child order (`0 <= p < c`), positive exponents (`p_num > p_den > 0`), exact integer-power cost contractions (with exact upward-rounded display bounds), admissible base constants $K > 0$, Swap-Sym multiset determinism, linear potential matching, full $m\times m$ matrix symmetry, leaf-gradient decoupling, nullspace $S_k u_k = 0$, and exact rational $LDL^\top$ factorizations with strictly positive pivots.
- `verify_from_raw_definition.py` rejects any float literals, enforces nonnegative multipliers, and executes raw multi-step trajectories in $\mathbb{Q}^3$ at three non-unit scales $M \in \{25, 137/3, 1000/7\}$ on both rotated $1$-smooth convex quadratics and an algebraic stress test with arbitrary assigned gradients/values, checking the global pathwise identity with **exact residual `0/1`** across all 18 tests.

### 2. Pure-Kernel Lean 4.37.1 Formalization (zero Mathlib, zero `sorry`, zero `native_decide`)
```bash
cd lean
lake build
```
Kernel-checks all 3 integer-cleared rational certificates (`cert4Block_129_100_verified`, `cert5Block_SwapSym_32_25_verified`, `cert8Block_13_10_verified` in `Certificates.lean`, proved directly by `by decide` via the executable Boolean checker `verifyCert` with full topological/exponent/leaf-uniqueness guards) and 9 supporting algebraic and discrete induction lemmas (`AlgebraCore.lean`, `InductionRate.lean`, including `swapsym_deterministic_horizon` over arbitrary mass index types `α`), printing `#print axioms` to confirm strictly standard axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `Lean.ofReduceBool`). Smooth convex analysis, real-valued trajectories, probabilistic coupling, and end-to-end convergence theorems are proved in `paper/main.pdf`.

### 3. Reproducing Figures & End-to-End Numerical Benchmarks
```bash
python scripts/run_colab_benchmarks.py   # optional (~95s on Colab/CPU); saved output in benchmark_results.json
python scripts/plot_figures.py           # regenerates paper/figures/*.pdf
```

## Repository Layout
- `paper/main.pdf` & `paper/main.tex` — Complete self-contained manuscript and references (`paper/references.bib`).
- `certificates/certs_exact.json` — Exact rational parameters, multipliers, and integer-power bounds for all 3 trees.
- `scripts/` — Zero-float manifest verifier, from-scratch raw trajectory verifier, Lean generator, Colab benchmark script, and figure generator.
- `lean/` — Standalone Lean 4.37.1 project (`BpepGd`).
- `docs/whiteboard_study_guide_zh.md` — Concise Chinese walkthrough of the proof and key ideas.
- `release_preprint/` — Zenodo archival upload bundle, arXiv source tarball, metadata, and SHA-256 checksums.
