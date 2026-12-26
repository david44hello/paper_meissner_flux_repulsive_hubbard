-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Ring

/-!
# Second order for a Hermitian matrix with a degenerate ground space, as an operator inequality
-/

@[expose] public section

namespace MeissnerFlux

namespace CellRing

section Lower

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]

private lemma add_norm_nonneg {T : 𝒜} (hT : IsSelfAdjoint T) : 0 ≤ T + ‖T‖ • (1 : 𝒜) := by
  have key := hT.neg_algebraMap_norm_le_self
  rw [Algebra.algebraMap_eq_smul_one] at key
  rw [← sub_nonneg, sub_neg_eq_add] at key
  exact key

private lemma norm_sub_nonneg {T : 𝒜} (hT : IsSelfAdjoint T) : 0 ≤ ‖T‖ • (1 : 𝒜) - T := by
  have key := hT.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at key
  exact sub_nonneg.2 key

/-- The lower bound. `G` is the projection onto the kernel of `H₀`, the operator `T` has no matrix
elements inside of this kernel, `Y` is the inverse of `H₀` applied to `T G`, and the effective
operator of second order, together with `D`, is at least `δ (G - P)`. -/
theorem pert_lower {H₀ T D G Y P : 𝒜} {g δ : ℝ} (hg : 0 < g) (hδ : 0 < δ)
    (hT : IsSelfAdjoint T) (hD : IsSelfAdjoint D) (hG : IsSelfAdjoint G) (hG2 : G * G = G)
    (hH : IsSelfAdjoint H₀) (hgap : g • (1 - G) ≤ H₀) (hTG : G * T * G = 0)
    (hDG : D * G = G * D) (hY : H₀ * Y = T * G)
    (hW : δ • (G - P) ≤ G * D - star Y * H₀ * Y) :
    ∃ C > 0, ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      (δ * t ^ 2) • (1 - P) - (C * t ^ 3) • (1 : 𝒜) ≤ H₀ + t • T + t ^ 2 • D := by
  set Q : 𝒜 := 1 - G with hQ
  set E : 𝒜 := star Y * H₀ * Y with hE
  have hQs : star Q = Q := by rw [hQ, star_sub, star_one, hG.star_eq]
  have hQ0 : 0 ≤ Q := by
    have : Q = star Q * Q := by
      rw [hQs, hQ, mul_sub, sub_mul, sub_mul, hG2]
      simp
    rw [this]
    exact star_mul_self_nonneg Q
  have hH0 : 0 ≤ H₀ := (smul_nonneg hg.le hQ0).trans hgap
  have hEsa : IsSelfAdjoint E := by
    rw [hE]
    exact hH.conjugate' Y
  set C₁ : ℝ := (‖T‖ + ‖D‖ + 1) / g with hC₁
  have hC₁pos : 0 < C₁ := by positivity
  have hC₁g : C₁ * g = ‖T‖ + ‖D‖ + 1 := by rw [hC₁]; field_simp
  refine ⟨2 * C₁ * (‖E‖ + 1), by positivity, min 1 (min (1 / (2 * C₁)) (1 / δ)), by positivity,
    fun t ht htle => ?_⟩
  have ht1 : t ≤ 1 := htle.trans (min_le_left _ _)
  have htC : t * C₁ ≤ 1 / 2 := by
    have := htle.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have htδ : t * δ ≤ 1 := by
    have := htle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ hδ] at this
  set κ : ℝ := 1 - C₁ * t with hκ
  have hκhalf : 1 / 2 ≤ κ := by rw [hκ]; linarith
  have hκpos : 0 < κ := by linarith
  have hκ1 : κ ≤ 1 := by
    rw [hκ]
    have := mul_pos hC₁pos ht
    linarith
  -- the six nonnegative parts
  have step1 : 0 ≤ κ • (star (1 + (t / κ) • Y) * H₀ * (1 + (t / κ) • Y)) :=
    smul_nonneg hκpos.le (star_left_conjugate_nonneg hH0 _)
  have step2 : 0 ≤ (C₁ * t) • (H₀ - g • Q) :=
    smul_nonneg (by positivity) (sub_nonneg.2 hgap)
  have step3 : 0 ≤ t • (star Q * (T + ‖T‖ • 1) * Q) :=
    smul_nonneg ht.le (star_left_conjugate_nonneg (add_norm_nonneg hT) _)
  have step4 : 0 ≤ t ^ 2 • (star Q * (D + ‖D‖ • 1) * Q) :=
    smul_nonneg (by positivity) (star_left_conjugate_nonneg (add_norm_nonneg hD) _)
  have hκinv : 1 ≤ 1 / κ := by rw [le_div_iff₀ hκpos]; linarith
  have hκinv' : 1 / κ - 1 ≤ 2 * C₁ * t := by
    rw [sub_le_iff_le_add, div_le_iff₀ hκpos]
    have h2 : 0 ≤ C₁ * t := by positivity
    have h3 : C₁ * t * (C₁ * t) ≤ C₁ * t * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) h2
    rw [hκ]
    nlinarith
  have step5 : 0 ≤ (t ^ 2 * (1 / κ - 1)) • (‖E‖ • 1 - E) :=
    smul_nonneg (mul_nonneg (by positivity) (by linarith)) (norm_sub_nonneg hEsa)
  have step6 : 0 ≤ t ^ 2 • (G * D - E - δ • (G - P)) :=
    smul_nonneg (by positivity) (sub_nonneg.2 hW)
  have step7 : 0 ≤ (t * (1 - t * δ) + t * ‖D‖ * (1 - t)) • Q := by
    refine smul_nonneg (add_nonneg (mul_nonneg ht.le (by linarith))
      (mul_nonneg (by positivity) (by linarith))) hQ0
  have step8 : 0 ≤ (2 * C₁ * (‖E‖ + 1) * t ^ 3 - t ^ 2 * (1 / κ - 1) * ‖E‖) • (1 : 𝒜) := by
    refine smul_nonneg ?_ zero_le_one
    have h1 : t ^ 2 * (1 / κ - 1) * ‖E‖ ≤ t ^ 2 * (2 * C₁ * t) * ‖E‖ := by gcongr
    have h2 : 0 ≤ 2 * C₁ * t ^ 3 := by positivity
    nlinarith
  rw [← sub_nonneg]
  have hsum := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    step1 step2) step3) step4) step5) step6) step7) step8
  refine hsum.trans_eq ?_
  -- the algebra
  have hYH : star Y * H₀ = G * T := by
    have := congrArg star hY
    rwa [star_mul, star_mul, hH.star_eq, hT.star_eq, hG.star_eq] at this
  have e1 : star (1 + (t / κ) • Y) * H₀ * (1 + (t / κ) • Y) =
      H₀ + (t / κ) • (G * T) + (t / κ) • (T * G) + (t / κ * (t / κ)) • E := by
    rw [star_add, star_one, star_smul, star_trivial]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul, hYH, hY, hE]
    abel
  have e3 : star Q * (T + ‖T‖ • 1) * Q = T - G * T - T * G + ‖T‖ • Q := by
    have hQQ : Q * Q = Q := by
      rw [hQ, mul_sub, sub_mul, sub_mul, hG2]
      simp
    rw [hQs, mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc, hQQ]
    congr 1
    rw [hQ, sub_mul, one_mul, mul_sub, mul_one, sub_mul, hTG]
    abel
  have e4 : star Q * (D + ‖D‖ • 1) * Q = D - G * D + ‖D‖ • Q := by
    have hQQ : Q * Q = Q := by
      rw [hQ, mul_sub, sub_mul, sub_mul, hG2]
      simp
    rw [hQs, mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc, hQQ]
    congr 1
    rw [hQ, sub_mul, one_mul, mul_sub, mul_one, sub_mul, hDG, mul_assoc, hDG, ← mul_assoc, hG2]
    abel
  rw [e1, e3, e4, hQ]
  have hc2 : C₁ * t * g = (‖T‖ + ‖D‖ + 1) * t := by rw [← hC₁g]; ring
  have hκ' : κ * (t / κ) = t := by field_simp
  have hκ'' : κ * (t / κ * (t / κ)) = t ^ 2 * (1 / κ) := by field_simp
  simp only [smul_add, smul_sub, smul_smul, hκ', hκ'', hc2]
  match_scalars <;> ring

end Lower

end CellRing

end MeissnerFlux
