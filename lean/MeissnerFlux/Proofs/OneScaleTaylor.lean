-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Defs

/-!
# Taylor's formula for a rotation `e^{-sA} Y e^{sA}` with an antisymmetric matrix `A`
-/

@[expose] public section

namespace MeissnerFlux.OneScale

open scoped Matrix Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The commutator `[Y, A]`. -/
def adj (A Y : Matrix n n ℂ) : Matrix n n ℂ := Y * A - A * Y

/-- The rotation. -/
noncomputable def rot (A : Matrix n n ℂ) (s : ℝ) (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp (s • -A) * Y * NormedSpace.exp (s • A)

theorem rot_zero (A Y : Matrix n n ℂ) : rot A 0 Y = Y := by
  simp [rot]

theorem hasDerivAt_rot (A Y : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun s => rot A s Y) (rot A s (adj A Y)) s := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) s
  have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s
  have h3 := (h1.mul_const Y).mul h2
  unfold rot adj
  convert h3 using 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

variable {A : Matrix n n ℂ}

theorem exp_adjoint (hA : Aᴴ = -A) (s : ℝ) :
    (NormedSpace.exp (s • A))ᴴ = NormedSpace.exp (s • -A) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hA, star_trivial]

theorem exp_neg_mul_exp (A : Matrix n n ℂ) (s : ℝ) :
    NormedSpace.exp (s • -A) * NormedSpace.exp (s • A) = 1 := by
  rw [smul_neg, Matrix.exp_neg]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp _))

theorem norm_exp_le (hA : Aᴴ = -A) (s : ℝ) : ‖NormedSpace.exp (s • A)‖ ≤ 1 := by
  have h1 : ‖NormedSpace.exp (s • A)‖ * ‖NormedSpace.exp (s • A)‖ = ‖(1 : Matrix n n ℂ)‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, exp_adjoint hA, exp_neg_mul_exp]
  have h2 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    have h3 : ‖(1 : Matrix n n ℂ)‖ * ‖(1 : Matrix n n ℂ)‖ = ‖(1 : Matrix n n ℂ)‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_one, Matrix.mul_one]
    nlinarith [norm_nonneg (1 : Matrix n n ℂ)]
  nlinarith [norm_nonneg (NormedSpace.exp (s • A))]

theorem norm_rot_le (hA : Aᴴ = -A) (s : ℝ) (Y : Matrix n n ℂ) : ‖rot A s Y‖ ≤ ‖Y‖ := by
  have hA' : (-A)ᴴ = - -A := by rw [Matrix.conjTranspose_neg, hA]
  have h1 := norm_exp_le hA s
  have h2 := norm_exp_le hA' s
  unfold rot
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  have h3 := Matrix.l2_opNorm_mul (NormedSpace.exp (s • -A)) Y
  calc _ ≤ ‖NormedSpace.exp (s • -A)‖ * ‖Y‖ * ‖NormedSpace.exp (s • A)‖ := by gcongr
    _ ≤ 1 * ‖Y‖ * 1 := by gcongr
    _ = ‖Y‖ := by ring

private lemma growth {f f' : ℝ → Matrix n n ℂ} {K t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s, HasDerivAt f (f' s) s) (hb : ∀ s, 0 ≤ s → s ≤ t → ‖f' s‖ ≤ K) :
    ‖f t - f 0‖ ≤ K * t := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := f') (a := 0) (b := t)
    (C := K) (fun s _ => (hf s).hasDerivWithinAt) (fun s hs => hb s hs.1 hs.2.le) t ⟨ht, le_rfl⟩
  rwa [sub_zero] at h

/-- The remainder of first order. -/
theorem rot_one (hA : Aᴴ = -A) {t : ℝ} (ht : 0 ≤ t) (Y : Matrix n n ℂ) :
    ‖rot A t Y - Y‖ ≤ ‖adj A Y‖ * t := by
  have h := growth ht (hasDerivAt_rot A Y) fun s _ _ => norm_rot_le hA s _
  rwa [rot_zero] at h

/-- The remainder of second order. -/
theorem rot_two (hA : Aᴴ = -A) {t : ℝ} (ht : 0 ≤ t) (Y : Matrix n n ℂ) :
    ‖rot A t Y - Y - t • adj A Y‖ ≤ ‖adj A (adj A Y)‖ * t ^ 2 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s => rot A s Y - s • adj A Y)
      (rot A s (adj A Y) - adj A Y) s := by
    intro s
    have h1 := (hasDerivAt_id s).smul_const (adj A Y)
    rw [one_smul] at h1
    exact (hasDerivAt_rot A Y s).fun_sub h1
  have h := growth (K := ‖adj A (adj A Y)‖ * t) ht hd fun s hs hst =>
    (rot_one hA hs _).trans (mul_le_mul_of_nonneg_left hst (norm_nonneg _))
  simp only [rot_zero, zero_smul, sub_zero] at h
  have h2 : rot A t Y - Y - t • adj A Y = rot A t Y - t • adj A Y - Y := by abel
  rw [h2]
  refine h.trans (le_of_eq ?_)
  ring

/-- The remainder of third order. -/
theorem rot_three (hA : Aᴴ = -A) {t : ℝ} (ht : 0 ≤ t) (Y : Matrix n n ℂ) :
    ‖rot A t Y - Y - t • adj A Y - (t ^ 2 / 2) • adj A (adj A Y)‖ ≤
      ‖adj A (adj A (adj A Y))‖ * t ^ 3 := by
  have hd : ∀ s : ℝ, HasDerivAt
      (fun s => rot A s Y - s • adj A Y - (s ^ 2 / 2) • adj A (adj A Y))
      (rot A s (adj A Y) - adj A Y - s • adj A (adj A Y)) s := by
    intro s
    have h1 := (hasDerivAt_id s).smul_const (adj A Y)
    rw [one_smul] at h1
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
      have := (hasDerivAt_pow 2 s).div_const 2
      convert this using 1
      simp
    exact ((hasDerivAt_rot A Y s).fun_sub h1).fun_sub (h2.smul_const (adj A (adj A Y)))
  have h := growth (K := ‖adj A (adj A (adj A Y))‖ * t ^ 2) ht hd fun s hs hst =>
    (rot_two hA hs _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst 2)
      (norm_nonneg _))
  have h3 : (0 : ℝ) ^ 2 / 2 = 0 := by norm_num
  simp only [rot_zero, zero_smul, sub_zero, h3] at h
  have h2 : rot A t Y - Y - t • adj A Y - (t ^ 2 / 2) • adj A (adj A Y) =
      rot A t Y - t • adj A Y - (t ^ 2 / 2) • adj A (adj A Y) - Y := by abel
  rw [h2]
  refine h.trans (le_of_eq ?_)
  ring

end MeissnerFlux.OneScale
