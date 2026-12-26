-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Ring

/-!
# The operators `e^{-τ h}`: decay, derivative, reality
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace CellRing

section Heat

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `e^{-τ h}` for every index type. -/
noncomputable def ht (h : Matrix n n ℂ) (τ : ℝ) : Matrix n n ℂ := NormedSpace.exp ((-τ : ℂ) • h)

theorem heat_eq_ht {C : Type} [Fintype C] (h : CellOp C) (τ : ℝ) : heat h τ = ht h τ := rfl

theorem ht_zero (h : Matrix n n ℂ) : ht h 0 = 1 := by
  simp [ht, NormedSpace.exp_zero]

theorem ht_isHermitian {h : Matrix n n ℂ} (hh : h.IsHermitian) (τ : ℝ) :
    (ht h τ).IsHermitian := by
  refine Matrix.IsHermitian.exp ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hh.eq]
  simp

theorem ht_commute {h Q : Matrix n n ℂ} (hQ : Commute Q h) (τ : ℝ) : Commute Q (ht h τ) := by
  unfold ht
  exact Commute.exp_right (hQ.smul_right _)

/-- `e^{-τh}` is real if `h` is real. -/
theorem ht_map_conj {h : Matrix n n ℂ} (hh : h.map (starRingEnd ℂ) = h) (τ : ℝ) :
    (ht h τ).map (starRingEnd ℂ) = ht h τ := by
  have hconj : ∀ X : Matrix n n ℂ, X.map (starRingEnd ℂ) = Xᴴᵀ := fun X => rfl
  rw [hconj, ht, ← Matrix.exp_conjTranspose, ← Matrix.exp_transpose, Matrix.conjTranspose_smul,
    Matrix.transpose_smul, ← hconj, hh]
  simp

theorem hasDerivAt_ht (h : Matrix n n ℂ) (τ : ℝ) : HasDerivAt (ht h) (-(h * ht h τ)) τ := by
  have key := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-h) τ
  have hfun : ht h = fun u : ℝ => NormedSpace.exp (u • (-h)) := by
    funext u
    unfold ht
    congr 1
    rw [smul_neg, neg_smul, Complex.coe_smul]
  rw [hfun]
  rw [neg_mul] at key
  exact key

theorem continuous_ht (h : Matrix n n ℂ) : Continuous (ht h) :=
  continuous_iff_continuousAt.2 fun τ => (hasDerivAt_ht h τ).continuousAt

/-- On the kernel of `h` the operator `e^{-τh}` is the identity. -/
theorem ht_mulVec_of_ker {h : Matrix n n ℂ} {x : n → ℂ} (hx : h *ᵥ x = 0) (τ : ℝ) :
    ht h τ *ᵥ x = x := by
  have hker : ∀ u, (h * ht h u) *ᵥ x = 0 := fun u => by
    rw [(ht_commute (Commute.refl h) u).eq, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  funext i
  have hder : ∀ u : ℝ, HasDerivAt (fun u => (ht h u *ᵥ x) i) 0 u := by
    intro u
    let L : Matrix n n ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun X => (X *ᵥ x) i
        map_add' := fun X Y => by rw [Matrix.add_mulVec]; rfl
        map_smul' := fun r X => by rw [Matrix.smul_mulVec]; rfl }
    have h1 := L.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_ht h u)
    have h2 : L (-(h * ht h u)) = 0 := by
      change ((-(h * ht h u)) *ᵥ x) i = 0
      rw [Matrix.neg_mulVec, hker]
      simp
    rw [h2] at h1
    exact h1
  have hconst := is_const_of_deriv_eq_zero (fun u => (hder u).differentiableAt)
    (fun u => (hder u).deriv) τ 0
  simpa only [ht_zero, Matrix.one_mulVec] using hconst

/-- If `h ≥ c`, then the norm of `e^{-τh}` is at most `e^{-cτ}`. -/
theorem norm_ht_le {h : Matrix n n ℂ} (hh : h.IsHermitian) {c : ℝ} (hc : c • 1 ≤ h) {τ : ℝ}
    (hτ : 0 ≤ τ) : ‖ht h τ‖ ≤ Real.exp (-(c * τ)) := by
  have hsa : IsSelfAdjoint ((-τ) • h) := by
    rw [IsSelfAdjoint, star_smul, star_trivial]
    congr 1
  have hexp : ht h τ = cfc Real.exp ((-τ) • h) := by
    rw [CFC.real_exp_eq_normedSpace_exp hsa, ht]
    congr 1
    rw [neg_smul, neg_smul, Complex.coe_smul]
  have hle : (-τ) • h ≤ algebraMap ℝ (Matrix n n ℂ) (-(c * τ)) := by
    rw [Algebra.algebraMap_eq_smul_one]
    have := smul_le_smul_of_nonneg_left hc hτ
    rw [smul_smul] at this
    rw [neg_smul, neg_smul, neg_le_neg_iff, mul_comm c]
    exact this
  rw [hexp]
  refine norm_cfc_le (Real.exp_nonneg _) fun x hx => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
  exact Real.exp_le_exp.2 ((le_algebraMap_iff_spectrum_le (R := ℝ) hsa).1 hle x hx)

/-- If `h ≥ c` on the range of the projection `Q`, then `e^{-τh} Q` decays like `e^{-cτ}`. -/
theorem norm_ht_mul_le {h Q : Matrix n n ℂ} (hh : h.IsHermitian) (hQ : Q.IsHermitian)
    (hQ2 : Q * Q = Q) (hcomm : Commute Q h) {c : ℝ} (hc : c • Q ≤ h * Q) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖ht h τ * Q‖ ≤ Real.exp (-(c * τ)) := by
  set k : Matrix n n ℂ := h * Q + c • (1 - Q) with hk
  have hkh : k.IsHermitian := by
    rw [Matrix.IsHermitian, hk, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hh.eq, hQ.eq,
      star_trivial, hcomm.eq]
  have hkc : c • 1 ≤ k := by
    have : c • (1 : Matrix n n ℂ) = c • Q + c • (1 - Q) := by rw [← smul_add]; simp
    rw [this, hk]
    exact add_le_add_left hc _
  have hkQ : ht h τ * Q = ht k τ * Q := by
    have hdiff : (-τ : ℂ) • k = (-τ : ℂ) • h + (-τ : ℂ) • ((c • 1 - h) * (1 - Q)) := by
      rw [← smul_add]
      congr 1
      rw [hk]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, smul_sub, Matrix.smul_mul,
        Matrix.one_mul]
      abel
    have hcomm2 : Commute h ((c • 1 - h) * (1 - Q)) := by
      refine Commute.mul_right ?_ ?_
      · exact ((Commute.one_right h).smul_right c).sub_right (Commute.refl h)
      · exact (Commute.one_right h).sub_right hcomm.symm
    have hexpQ : ht ((c • 1 - h) * (1 - Q)) τ * Q = Q := by
      have hzero : (c • 1 - h) * (1 - Q) * Q = 0 := by
        have h0 : (1 - Q) * Q = 0 := by rw [Matrix.sub_mul, hQ2, Matrix.one_mul, sub_self]
        rw [Matrix.mul_assoc, h0, Matrix.mul_zero]
      -- the function is constant in `τ`
      have hder : ∀ u : ℝ, HasDerivAt (fun u => ht ((c • 1 - h) * (1 - Q)) u * Q) 0 u := by
        intro u
        have h1 := (hasDerivAt_ht ((c • 1 - h) * (1 - Q)) u).mul_const Q
        have h2 : -((c • 1 - h) * (1 - Q) * ht ((c • 1 - h) * (1 - Q)) u) * Q = 0 := by
          have hc3 : Commute ((c • 1 - h) * (1 - Q)) (ht ((c • 1 - h) * (1 - Q)) u) :=
            ht_commute (Commute.refl _) u
          rw [hc3.eq, Matrix.neg_mul, Matrix.mul_assoc, hzero, Matrix.mul_zero, neg_zero]
        rwa [h2] at h1
      have hconst := is_const_of_deriv_eq_zero (fun u => (hder u).differentiableAt)
        (fun u => (hder u).deriv) τ 0
      simp only [ht_zero, Matrix.one_mul] at hconst
      exact hconst
    have hsplit : ht k τ = ht h τ * ht ((c • 1 - h) * (1 - Q)) τ := by
      unfold ht
      rw [hdiff]
      exact Matrix.exp_add_of_commute _ _ ((hcomm2.smul_left _).smul_right _)
    rw [hsplit, Matrix.mul_assoc, hexpQ]
  have hQn : ‖Q‖ ≤ 1 := by
    have h1 : ‖Q‖ * ‖Q‖ = ‖Q‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hQ.eq, hQ2]
    by_contra hlt
    push Not at hlt
    nlinarith
  rw [hkQ]
  calc ‖ht k τ * Q‖ ≤ ‖ht k τ‖ * ‖Q‖ := norm_mul_le _ _
    _ ≤ Real.exp (-(c * τ)) * 1 := by
        gcongr
        exact norm_ht_le hkh hkc hτ
    _ = _ := mul_one _

end Heat

end CellRing

end MeissnerFlux
