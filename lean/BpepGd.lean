import BpepGd.AlgebraCore
import BpepGd.InductionRate
import BpepGd.Certificates

/-!
# BpepGd — Root Module & Axiom Audit

Standalone Lean 4.37.1 verification library for:
  "Breaking the Silver Rate to 13/10 via Cross-Branch Block-Level Coupled PEP
   and Deterministic-Horizon Randomized Gradient Descent"

Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

#print axioms BpepGd.kronecker_ldlt_nonneg
#print axioms BpepGd.nullspace_block_reduction
#print axioms BpepGd.exact_finite_M_credit_composition
#print axioms BpepGd.equal_step_base_identity
#print axioms BpepGd.block_ineq_at_optimum
#print axioms BpepGd.ghost_branch_expectation_nonneg
#print axioms BpepGd.swapsym_deterministic_horizon
#print axioms BpepGd.markov_conditioning_bound
#print axioms BpepGd.restart_geometric_contraction
#print axioms BpepGd.cert4Block_129_100_verified
#print axioms BpepGd.cert5Block_SwapSym_32_25_verified
#print axioms BpepGd.cert8Block_13_10_verified
