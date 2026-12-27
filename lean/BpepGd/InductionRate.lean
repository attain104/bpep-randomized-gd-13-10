import BpepGd.AlgebraCore

/-!
# BpepGd.InductionRate — Ghost-Branch Expectation, Swap-Sym Determinism, Markov Conditioning & Restarts

Standalone Lean 4.37.1 formalization (zero Mathlib, zero `sorry`, zero custom axioms).
Proves the probabilistic and inductive structural lemmas over finite probability spaces:
1. Ghost-branch expectation transfer (`ghost_branch_expectation_nonneg`),
2. Swap-Sym deterministic observation count invariance (`swapsym_deterministic_horizon`),
3. Markov conditioning factor-of-2 bound on nonnegative losses (`markov_conditioning_bound`),
4. Strongly convex restart geometric contraction (`restart_geometric_contraction`).
-/

namespace BpepGd

/-- Canonical `OrdCommRing` instance for `Int`. -/
def intRing : OrdCommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  le := (· ≤ ·)
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le_refl := Int.le_refl
  le_trans := fun _ _ _ => Int.le_trans
  add_le_add_left := fun _ _ c h => Int.add_le_add_left h c
  mul_nonneg := fun _ _ => Int.mul_nonneg

/-- Concrete integer finite sum shorthand (avoids `intRing.add` vs `+` rewrite friction). -/
abbrev intSum {n : Nat} (f : Fin n → Int) : Int := finSum intRing f

theorem intSum_add {n : Nat} (f g : Fin n → Int) :
    intSum (fun i => f i + g i) = intSum f + intSum g :=
  finSum_add intRing f g

theorem intSum_mul_left (a : Int) {n : Nat} (f : Fin n → Int) :
    intSum (fun i => a * f i) = a * intSum f :=
  finSum_mul_left intRing a f

theorem intSum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    intSum (fun i => intSum (fun j => f i j)) = intSum (fun j => intSum (fun i => f i j)) :=
  finSum_swap intRing f

theorem intSum_nonneg {n : Nat} (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) : 0 ≤ intSum f :=
  finSum_nonneg intRing f hf

theorem intSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) : intSum f = intSum g :=
  finSum_congr intRing h

theorem intSum_le {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) : intSum f ≤ intSum g := by
  have hDiff : 0 ≤ intSum (fun i => g i - f i) := intSum_nonneg _ (fun i => Int.sub_nonneg.mpr (h i))
  have hEq : intSum f + intSum (fun i => g i - f i) = intSum g := by
    rw [← intSum_add]
    exact intSum_congr (fun i => by omega)
  omega

/--
**Theorem 6 (Ghost-Branch Coupling Expectation Nonnegativity).**
On any finite coupled probability space indexed by `ω : Fin Ω` with nonnegative weights `prob ω ≥ 0`,
if the pathwise SOS identity yields
  `C_0 ω + ∑_{b : Fin B} λ_b * C_b ω ≤ C_mix ω`
with deterministic nonnegative coefficients `λ_b ≥ 0`, and each individual block has nonnegative
expectation `∑_ω prob ω * C_0 ω ≥ 0` and `∀ b, ∑_ω prob ω * C_b ω ≥ 0`,
then `∑_ω prob ω * C_mix ω ≥ 0`.
-/
theorem ghost_branch_expectation_nonneg
    {Ω B : Nat} (prob : Fin Ω → Int) (lam : Fin B → Int)
    (C_mix C_0 : Fin Ω → Int) (C_sub : Fin B → Fin Ω → Int)
    (hProb : ∀ ω, 0 ≤ prob ω)
    (hLam : ∀ b, 0 ≤ lam b)
    (hPath : ∀ ω, C_0 ω + intSum (fun b => lam b * C_sub b ω) ≤ C_mix ω)
    (hE0 : 0 ≤ intSum (fun ω => prob ω * C_0 ω))
    (hEb : ∀ b, 0 ≤ intSum (fun ω => prob ω * C_sub b ω)) :
    0 ≤ intSum (fun ω => prob ω * C_mix ω) := by
  have hPoint : ∀ ω,
      prob ω * C_0 ω + intSum (fun b => lam b * (prob ω * C_sub b ω))
      ≤ prob ω * C_mix ω := by
    intro ω
    have hMul : prob ω * (C_0 ω + intSum (fun b => lam b * C_sub b ω))
                ≤ prob ω * C_mix ω := by
      have hDiff : 0 ≤ C_mix ω - (C_0 ω + intSum (fun b => lam b * C_sub b ω)) :=
        Int.sub_nonneg.mpr (hPath ω)
      have hP := Int.mul_nonneg (hProb ω) hDiff
      rw [Int.mul_sub] at hP
      exact Int.sub_nonneg.mp hP
    rw [Int.mul_add] at hMul
    have hDist : prob ω * intSum (fun b => lam b * C_sub b ω)
                 = intSum (fun b => lam b * (prob ω * C_sub b ω)) := by
      rw [← intSum_mul_left (prob ω)]
      apply intSum_congr
      intro b
      grind
    rw [hDist] at hMul
    exact hMul
  have hSumLe :
      intSum (fun ω => prob ω * C_0 ω + intSum (fun b => lam b * (prob ω * C_sub b ω)))
      ≤ intSum (fun ω => prob ω * C_mix ω) :=
    intSum_le _ _ hPoint
  have hSplit :
      intSum (fun ω => prob ω * C_0 ω + intSum (fun b => lam b * (prob ω * C_sub b ω)))
      = intSum (fun ω => prob ω * C_0 ω)
        + intSum (fun b => lam b * intSum (fun ω => prob ω * C_sub b ω)) := by
    rw [intSum_add]
    congr 1
    rw [intSum_swap]
    apply intSum_congr
    intro b
    exact intSum_mul_left (lam b) (fun ω => prob ω * C_sub b ω)
  have hSubNonneg :
      0 ≤ intSum (fun b => lam b * intSum (fun ω => prob ω * C_sub b ω)) :=
    intSum_nonneg _ (fun b => Int.mul_nonneg (hLam b) (hEb b))
  have hLhsNonneg :
      0 ≤ intSum (fun ω => prob ω * C_0 ω)
          + intSum (fun b => lam b * intSum (fun ω => prob ω * C_sub b ω)) :=
    Int.add_nonneg hE0 hSubNonneg
  rw [← hSplit] at hLhsNonneg
  exact Int.le_trans hLhsNonneg hSumLe

/-- Recursive tree of Swap-Sym coin choices. -/
inductive SwapTree
  | leaf : Nat → SwapTree
  | branchA : SwapTree → SwapTree → SwapTree → SwapTree
  | branchB : SwapTree → SwapTree → SwapTree → SwapTree

/-- Total observation count of a Swap-Sym execution tree (additive over children). -/
def SwapTree.obsCount : SwapTree → Nat
  | .leaf n => n
  | .branchA t0 t1 t2 => t0.obsCount + t1.obsCount + t2.obsCount
  | .branchB t0 t2 t1 => t0.obsCount + t2.obsCount + t1.obsCount

/-- Valid Swap-Sym tree predicate over an arbitrary mass index type `α` (e.g. `ℝ` or `Nat`).
Branch A uses `(c0, c1, c2)`, Branch B swaps to `(c0, c2, c1)`. -/
inductive ValidSwapTree {α : Type} (isBase : α → Prop) (baseCount : α → Nat)
    (c0 c1 c2 : α → α) : α → SwapTree → Prop
  | base {m : α} (hm : isBase m) :
      ValidSwapTree isBase baseCount c0 c1 c2 m (.leaf (baseCount m))
  | chooseA {m : α} (hm : ¬ isBase m) {t0 t1 t2 : SwapTree} :
      ValidSwapTree isBase baseCount c0 c1 c2 (c0 m) t0 →
      ValidSwapTree isBase baseCount c0 c1 c2 (c1 m) t1 →
      ValidSwapTree isBase baseCount c0 c1 c2 (c2 m) t2 →
      ValidSwapTree isBase baseCount c0 c1 c2 m (.branchA t0 t1 t2)
  | chooseB {m : α} (hm : ¬ isBase m) {t0 t2 t1 : SwapTree} :
      ValidSwapTree isBase baseCount c0 c1 c2 (c0 m) t0 →
      ValidSwapTree isBase baseCount c0 c1 c2 (c2 m) t2 →
      ValidSwapTree isBase baseCount c0 c1 c2 (c1 m) t1 →
      ValidSwapTree isBase baseCount c0 c1 c2 m (.branchB t0 t2 t1)

/--
**Theorem 7 (Swap-Sym Deterministic Horizon Invariance — Zero Rejection Sampling).**
Over any mass index type `α` (including real-valued masses `M ≥ 1` with `isBase M := M < M_base`),
any two valid Swap-Sym execution trees `t, t'` for the same mass `m` have the
EXACT SAME total observation count `t.obsCount = t'.obsCount`, independent of all random
branch coin flips!
-/
theorem swapsym_deterministic_horizon
    {α : Type} (isBase : α → Prop) (baseCount : α → Nat) (c0 c1 c2 : α → α) :
    ∀ {m : α} {t t' : SwapTree},
      ValidSwapTree isBase baseCount c0 c1 c2 m t →
      ValidSwapTree isBase baseCount c0 c1 c2 m t' →
      t.obsCount = t'.obsCount
  | _, _, _, .base _, .base _ => rfl
  | _, _, _, .base hm1, .chooseA hm2 _ _ _ => absurd hm1 hm2
  | _, _, _, .base hm1, .chooseB hm2 _ _ _ => absurd hm1 hm2
  | _, _, _, .chooseA hm1 _ _ _, .base hm2 => absurd hm2 hm1
  | _, _, _, .chooseB hm1 _ _ _, .base hm2 => absurd hm2 hm1
  | _, _, _, .chooseA _ h0 h1 h2, .chooseA _ h0' h1' h2' => by
      simp only [SwapTree.obsCount]
      rw [swapsym_deterministic_horizon isBase baseCount c0 c1 c2 h0 h0',
          swapsym_deterministic_horizon isBase baseCount c0 c1 c2 h1 h1',
          swapsym_deterministic_horizon isBase baseCount c0 c1 c2 h2 h2']
  | _, _, _, .chooseB _ h0 h2 h1, .chooseB _ h0' h2' h1' => by
      simp only [SwapTree.obsCount]
      rw [swapsym_deterministic_horizon isBase baseCount c0 c1 c2 h0 h0',
          swapsym_deterministic_horizon isBase baseCount c0 c1 c2 h2 h2',
          swapsym_deterministic_horizon isBase baseCount c0 c1 c2 h1 h1']
  | _, _, _, .chooseA _ h0 h1 h2, .chooseB _ h0' h2' h1' => by
      simp only [SwapTree.obsCount]
      rw [swapsym_deterministic_horizon isBase baseCount c0 c1 c2 h0 h0',
          swapsym_deterministic_horizon isBase baseCount c0 c1 c2 h1 h1',
          swapsym_deterministic_horizon isBase baseCount c0 c1 c2 h2 h2']
      omega
  | _, _, _, .chooseB _ h0 h2 h1, .chooseA _ h0' h1' h2' => by
      simp only [SwapTree.obsCount]
      rw [swapsym_deterministic_horizon isBase baseCount c0 c1 c2 h0 h0',
          swapsym_deterministic_horizon isBase baseCount c0 c1 c2 h2 h2',
          swapsym_deterministic_horizon isBase baseCount c0 c1 c2 h1 h1']
      omega

/--
**Theorem 8 (Markov Conditioning Factor-of-2 Bound on Nonnegative Losses).**
Let `prob : Fin Ω → Int` be nonnegative weights summing to `Z`, `N : Fin Ω → Int` nonnegative
observation counts, `loss : Fin Ω → Int` nonnegative objective gaps, and `B > 0` a threshold
satisfying `2 * E[N] ≤ B` (i.e., `2 * ∑ prob ω * N ω ≤ B * Z`).
Then for acceptance event `N ω ≤ B` with mass `Z_acc`:
1. `Z ≤ 2 * Z_acc` (i.e., `Pr(N ≤ B) ≥ 1/2`), and
2. `Z * L_acc ≤ 2 * Z_acc * L_tot` (i.e., `E[loss | N ≤ B] ≤ 2 * E[loss]`).
-/
theorem markov_conditioning_bound
    {Ω : Nat} (prob N loss : Fin Ω → Int) (B : Int)
    (hB : 0 < B)
    (hProb : ∀ ω, 0 ≤ prob ω)
    (hN : ∀ ω, 0 ≤ N ω)
    (hLoss : ∀ ω, 0 ≤ loss ω)
    (hMean : 2 * intSum (fun ω => prob ω * N ω) ≤ B * intSum prob) :
    let Z := intSum prob
    let Z_acc := intSum (fun ω => if N ω ≤ B then prob ω else 0)
    let L_tot := intSum (fun ω => prob ω * loss ω)
    let L_acc := intSum (fun ω => if N ω ≤ B then prob ω * loss ω else 0)
    Z ≤ 2 * Z_acc ∧ Z * L_acc ≤ 2 * Z_acc * L_tot := by
  intro Z Z_acc L_tot L_acc
  have hRej : ∀ ω, B * (if N ω ≤ B then (0 : Int) else prob ω) ≤ prob ω * N ω := by
    intro ω
    by_cases h : N ω ≤ B
    · simp only [h, ↓reduceIte, Int.mul_zero]
      exact Int.mul_nonneg (hProb ω) (hN ω)
    · simp only [h, ↓reduceIte]
      have hM := Int.mul_nonneg (hProb ω) (by omega : 0 ≤ N ω - B)
      rw [Int.mul_sub, Int.mul_comm (prob ω) B] at hM
      exact Int.sub_nonneg.mp hM
  have hRejSum :
      B * intSum (fun ω => if N ω ≤ B then (0 : Int) else prob ω)
      ≤ intSum (fun ω => prob ω * N ω) := by
    rw [← intSum_mul_left B]
    exact intSum_le _ _ hRej
  have hSplitZ :
      Z_acc + intSum (fun ω => if N ω ≤ B then (0 : Int) else prob ω) = Z := by
    change intSum (fun ω => if N ω ≤ B then prob ω else 0)
           + intSum (fun ω => if N ω ≤ B then 0 else prob ω)
           = intSum prob
    rw [← intSum_add]
    apply intSum_congr
    intro ω
    by_cases h : N ω ≤ B <;> simp [h]
  have h2Zacc : Z ≤ 2 * Z_acc := by
    have hZrej : intSum (fun ω => if N ω ≤ B then (0 : Int) else prob ω) = Z - Z_acc := by omega
    rw [hZrej] at hRejSum
    have hMeanZ : 2 * intSum (fun ω => prob ω * N ω) ≤ B * Z := hMean
    have h1 : 2 * (B * (Z - Z_acc)) ≤ B * Z := by omega
    have h2 : 0 ≤ B * (2 * Z_acc - Z) := by
      have heq : B * (2 * Z_acc - Z) = B * Z - 2 * (B * (Z - Z_acc)) := by grind
      omega
    by_cases hle : Z ≤ 2 * Z_acc
    · exact hle
    · have hPos : 0 < B * (Z - 2 * Z_acc) := Int.mul_pos hB (by omega)
      have hOpp : B * (Z - 2 * Z_acc) = -(B * (2 * Z_acc - Z)) := by grind
      omega
  have hLaccLe : L_acc ≤ L_tot := by
    apply intSum_le
    intro ω
    by_cases h : N ω ≤ B
    · simp only [h, ↓reduceIte]; exact Int.le_refl _
    · simp only [h, ↓reduceIte]; exact Int.mul_nonneg (hProb ω) (hLoss ω)
  have hLaccNonneg : 0 ≤ L_acc :=
    intSum_nonneg _ (fun ω => by
      by_cases h : N ω ≤ B
      · simp only [h, ↓reduceIte]; exact Int.mul_nonneg (hProb ω) (hLoss ω)
      · simp only [h, ↓reduceIte]; exact Int.le_refl 0)
  have hZaccNonneg : 0 ≤ Z_acc :=
    intSum_nonneg _ (fun ω => by
      by_cases h : N ω ≤ B
      · simp only [h, ↓reduceIte]; exact hProb ω
      · simp only [h, ↓reduceIte]; exact Int.le_refl 0)
  have hStep1 : Z * L_acc ≤ (2 * Z_acc) * L_acc := by
    have hM := Int.mul_nonneg (Int.sub_nonneg.mpr h2Zacc) hLaccNonneg
    rw [Int.sub_mul] at hM
    exact Int.sub_nonneg.mp hM
  have hStep2 : (2 * Z_acc) * L_acc ≤ (2 * Z_acc) * L_tot := by
    have hM := Int.mul_nonneg (by omega : 0 ≤ 2 * Z_acc) (Int.sub_nonneg.mpr hLaccLe)
    rw [Int.mul_sub] at hM
    exact Int.sub_nonneg.mp hM
  exact ⟨h2Zacc, Int.le_trans hStep1 hStep2⟩

/--
**Theorem 9 (Strongly Convex Restart Geometric Contraction).**
If a sequence of expected squared distances `D : Nat → Int` (scaled to integers) satisfies
`2 * D (k + 1) ≤ D k` at every independent restart stage `k`, then `(2 ^ k) * D k ≤ D 0`.
-/
theorem restart_geometric_contraction (D : Nat → Int)
    (hStep : ∀ k, 2 * D (k + 1) ≤ D k) :
    ∀ k : Nat, ((2 ^ k : Nat) : Int) * D k ≤ D 0
  | 0 => by simp
  | k + 1 => by
      have ih := restart_geometric_contraction D hStep k
      have hk := hStep k
      have hPowNonneg : (0 : Int) ≤ ((2 ^ k : Nat) : Int) := Int.natCast_nonneg _
      have hMul : ((2 ^ k : Nat) : Int) * (2 * D (k + 1)) ≤ ((2 ^ k : Nat) : Int) * D k := by
        have hM := Int.mul_nonneg hPowNonneg (Int.sub_nonneg.mpr hk)
        rw [Int.mul_sub] at hM
        exact Int.sub_nonneg.mp hM
      have hPowEq : ((2 ^ (k + 1) : Nat) : Int) * D (k + 1)
                    = ((2 ^ k : Nat) : Int) * (2 * D (k + 1)) := by
        rw [Nat.pow_succ, Int.natCast_mul]
        grind
      rw [hPowEq]
      exact Int.le_trans hMul ih

end BpepGd
