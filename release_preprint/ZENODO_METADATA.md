# Zenodo Upload Metadata & Checklist — B-PEP Randomized GD 13/10 (v1.0.1)

**Published Zenodo v1.0.1 Record:** https://zenodo.org/records/25680336 (`https://doi.org/10.5281/zenodo.25680336`, under Concept DOI `https://doi.org/10.5281/zenodo.25663577`).

Archived files uploaded from `release_preprint/` into version `v1.0.1`:

| File | Size | SHA-256 | Role |
|---|---:|---|---|
| `Zhang2026_BPEP_Randomized_GD_13_10.pdf` | 237,884 B | `aa7e1224d4c554c1ee56198b1371cf8742f33e41f6f95887e2d43eb5b88524e8` | Primary 11-page audited manuscript PDF (identical to Optimization Online EPrint ID `38958`, renders directly in Zenodo preview) |
| `BPEP_Randomized_GD_Replication_Archive_v1.0.1.zip` | 389,387 B | `28691fa7484ff7cc08fc946eba950fb1ef97ae28cb507148249069e49de16719` | Complete replication archive (LaTeX, figures, standalone Lean 4.37.1 library `BpepGd`, exact rational certificates JSON, zero-float Python verifiers, Colab benchmark script & data, Chinese study guide, `LICENSE`, `CITATION.cff`) |
| `arxiv_source.tar.gz` | 90,757 B | `ee37f169e54ad987054ba00caf85aaa865ad76703afb58b3e1867893c41fb3ad` | Self-contained arXiv upload tarball (`main.tex`, `main.bbl`, `references.bib`, `figures/*.pdf`) |

---

## Zenodo Form Fields (Copy-Paste Ready)

- **Resource type:** `Publication` -> `Preprint`
- **Title:**
  `Breaking the Silver Rate to 13/10 via Cross-Branch Block-Level Coupled PEP and Deterministic-Horizon Randomized Gradient Descent`
- **Publication date:** `2026-12-27`
- **Creators:** `Zhang, Aitian` *(School of Computer Science and Technology, Tongji University, Shanghai, China)*
- **Version:** `1.0.1`
- **Language:** `English`
- **License (Zenodo selector):** `Creative Commons Attribution 4.0 International` *(dual-licensed in repository: CC BY 4.0 for manuscript/figures/data, MIT for Python and Lean 4 source code)*
- **Related identifier:** `https://github.com/attain104/bpep-randomized-gd-13-10` (`isSupplementedBy`, `Software`)
- **Keywords / Subjects:**
  - `gradient descent`
  - `silver stepsize schedule`
  - `randomized stepsizes`
  - `performance estimation problem`
  - `semidefinite programming`
  - `exact rational certificates`
  - `Lean 4`
  - `smooth convex optimization`

---

## Description (Copy-Paste Ready for Zenodo)

> **Verification & Transparency Note**
> *All convergence proofs in this preprint are self-contained with zero dependency on external unrefereed preprints. All three integer-cleared rational B-PEP certificates (`cert4Block_129_100_verified`, `cert5Block_SwapSym_32_25_verified`, `cert8Block_13_10_verified`) and nine supporting algebraic and discrete induction lemmas are kernel-checked in standalone Lean 4.37.1 (`lean/BpepGd`, 11/11 Lake jobs, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only), while smooth convex analysis, probabilistic coupling, and end-to-end convergence theorems are proved in the manuscript. Two independent exact rational Python verifiers (`python -O scripts/verify_certificates.py` and `python -O scripts/verify_from_raw_definition.py`, 18/18 exact `0/1` residuals in $\mathbb{Q}^3$) further validate all certificates with zero floating-point arithmetic. Proof engineering, symbolic exploration, and adversarial auditing made use of AI assistants under the author's direction.*

**What is new in v1.0.1 (Pre-Submission 3-Way Adversarial Audit Release):**
Synchronized with the Optimization Online submission (EPrint ID `38958`). Zero mathematical errors were found in the proofs or rational certificates; v1.0.1 applies 12 rigor, notation, bibliographic, and verifier-hardening refinements: (i) corrected three BibTeX author first names and the title of Altschuler & Parrilo (2025b); (ii) clarified domain assumptions ($L>0$, $0<\mu\le L$, minimizer existence, $\log_+(0):=0$, explicit $M=1$ base case in Lemma 2.3), resolved a minor index collision in Lemma 3.2, added explicit leading-constant transparency and unrounded machine-epsilon credit audit reporting, and added a standalone AI-Assistance Disclosure & Artifact Availability section; (iii) hardened the Lean 4.37.1 checker `verifyCert` (topological edge order, leaf uniqueness/bounds, exponent positivity) and generalized `ValidSwapTree` / `swapsym_deterministic_horizon` to arbitrary mass index types $\alpha$; (iv) hardened both zero-float Python verifiers (exact upward-rounded decimal display bounds, float rejection, cycle/domain guards); and (v) refined Figures 1(b) and 2(b) labels.

**Abstract.** For minimizing an $L$-smooth convex function $f:\mathbb{R}^d\to\mathbb{R}$ ($L>0$, $d \ge 1$) using plain gradient descent $x_{t+1} = x_t - (h_t/L)\nabla f(x_t)$ (without momentum, function values, or initial distance bounds), deterministic predetermined stepsize schedules are tightly limited to the Silver Stepsize rate $\Theta(T^{-s})$ with $s = \log_2(1+\sqrt{2}) \approx 1.271553$. Very recently, Divilkovskiy (`arXiv:2612.38130`, Dec. 2026) broke this barrier at $p = 51/40 = 1.275$ (a gain of $+0.003447$ over $s$) via an anchored scalar-comparison recursion.

We introduce **Cross-Branch Block-Level Coupled Performance Estimation (B-PEP)**, a self-contained recursive framework that couples counterfactual ("ghost") branches of a prefix-sharing randomized block tree directly through cross-branch smooth convex interpolation inequalities, requiring no anchor bookkeeping and enjoying exact finite-mass homogeneity with zero $O(1/M)$ remainder. Together with exact rational nullspace $LDL^\top$ certification, we establish three dimension-free expected convergence rates for randomized predetermined plain gradient descent:

1. **Deterministic-horizon $p = 32/25 = 1.280$ ($2.45\times$ Divilkovskiy's gain over Silver):** a 5-block *Swap-Sym* tree whose two branches permute identical child-mass multisets, rendering the total iteration count **strictly deterministic** (zero variance in horizon) for all $T \ge 1$ with **zero rejection sampling**, $M_{\text{base}} = 10$, and 6 positively rational-weighted squares ($\mathbb{E}[f(x_T)-f^\star] \le 1.215 L\|x_0-x^\star\|^2 (T+1)^{-32/25}$).
2. **Compact-certificate $p = 129/100 = 1.290$ ($5.35\times$ gain):** a 4-block comb tree with Markov schedule conditioning certified by **4 positively rational-weighted squares** ($M_{\text{base}} = 13$, $K = 2$, bound $\le 5.980 L\|x_0-x^\star\|^2 (T+1)^{-129/100}$).
3. **Record $p = 13/10 = 1.300$ ($8.25\times$ gain):** an 8-block comb tree with Markov schedule conditioning certified by **10 positively rational-weighted squares** ($M_{\text{base}} = 21$, $K = 21/10$, bound $\le 6.460 L\|x_0-x^\star\|^2 (T+1)^{-13/10}$), improving restarted strongly convex plain-GD complexity to $O(\kappa^{10/13}(1 + \log_+(L\|x_0-x^\star\|^2/\varepsilon)))$.

**GitHub Repository:** https://github.com/attain104/bpep-randomized-gd-13-10
