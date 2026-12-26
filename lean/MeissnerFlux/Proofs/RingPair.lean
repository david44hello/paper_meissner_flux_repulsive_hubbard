-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.RingGap

/-!
# The pair operator joins the two ground states of the ring
-/

@[expose] public section

namespace MeissnerFlux.RingModel

open scoped Matrix

/-- Twice the pair operator as a matrix. -/
def pairM : Matrix Conf Conf ℝ := (pairs.map fun p => (p.2.2 : ℝ) • (annM p.1 * annM p.2.1)).sum

theorem pairM_mulVec (x : Conf → ℝ) : pairM *ᵥ x = pair x := by
  funext s
  rw [pairM, list_sum_mulVec, pair]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, annM_mulVec, annM_mulVec, Pi.smul_apply,
    smul_eq_mul]

theorem pair_cst (u : Conf → ℤ) : pair (cst u) = cst (pair u) := by
  funext s
  simp only [pair, cst, Int.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  have h := congrFun ((congrArg (lo p.1) (lo_cst p.2.1 u)).trans (lo_cst p.1 _)) s
  simp only [Function.comp_apply, Int.cast_mul, Int.cast_id]
  exact congrArg (((p.2.2 : ℤ) : ℝ) * ·) h

theorem ip_pair :
    (ip confTwo twoA (pair fourA) = 0 ∧ ip confTwo twoA (pair fourB) = 0) ∧
    (ip confTwo twoB (pair fourA) = 64 ∧ ip confTwo twoB (pair fourB) = 32) ∧
    (ip confTwo twoC (pair fourA) = 0 ∧ ip confTwo twoC (pair fourB) = -16) := by decide +kernel

theorem two_pair_four : two ⬝ᵥ pairM *ᵥ four = E₂ * (64 + 32 * √2) - 16 * √2 * E₂ ^ 2 := by
  have hA := cst_dot confTwo_nodup fun s hs => (two_zero s hs).1
  have hB := cst_dot confTwo_nodup fun s hs => (two_zero s hs).2.1
  have hC := cst_dot confTwo_nodup fun s hs => (two_zero s hs).2.2
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := ip_pair
  rw [two, four, Matrix.mulVec_add, Matrix.mulVec_smul, pairM_mulVec, pairM_mulVec, pair_cst,
    pair_cst]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hA, hB,
    hC, h1, h2, h3, h4, h5, h6]
  push_cast
  ring

theorem phi_pair_ne_zero : phi₂ ⬝ᵥ pairM *ᵥ phi₄ ≠ 0 := by
  rw [phi₂, phi₄, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    two_pair_four]
  have hneg : E₂ * (64 + 32 * √2) - 16 * √2 * E₂ ^ 2 < 0 := by
    have h1 := E₂_lt
    have h2 := lt_sqrt_two
    have h3 : 0 ≤ 16 * √2 * E₂ ^ 2 := by positivity
    nlinarith
  have h2 : 0 < (√(two ⬝ᵥ two))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 two_sq_pos)
  have h4 : 0 < (√(four ⬝ᵥ four))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 four_sq_pos)
  exact mul_ne_zero h2.ne' (mul_ne_zero h4.ne' hneg.ne)

end MeissnerFlux.RingModel
