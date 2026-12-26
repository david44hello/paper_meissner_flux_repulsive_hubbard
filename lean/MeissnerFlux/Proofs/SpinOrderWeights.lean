-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SpinOrderBound

/-!
# The weights of the wave vectors, and simple bounds for the energy
-/

@[expose] public section

namespace MeissnerFlux.SpinOrder

open scoped Matrix ComplexOrder

set_option linter.unusedSectionVars false

variable {d L : ℕ} [NeZero d] [NeZero L]

/-! ### The weights -/

theorem trace_spinX_mul {D : SpinOp d L} (hD : D.PosSemidef) (x y : Torus d L) :
    (D * (spinX x * spinX y)).trace = (corrX D x y : ℂ) := by
  rw [← re_trace_spinX_mul]
  apply Complex.ext
  · rw [Complex.ofReal_re]
  · rw [Complex.ofReal_im, ← rot_spinZ, ← rot_spinZ, ← rot_mul, ← trace_rot_mul, spinZ_eq_diagonal,
      spinZ_eq_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace, Complex.im_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h := (Complex.le_def.1 ((rot_posSemidef hD).diag_nonneg (i := s))).2
    rw [Complex.zero_im] at h
    rw [Matrix.diag_apply, Matrix.mul_diagonal, ← Complex.ofReal_mul, Complex.im_mul_ofReal, ← h,
      zero_mul]

theorem spinT_eq (k : Torus d L) :
    spinT k = (((((L : ℝ) ^ d)⁻¹.sqrt : ℝ) : ℂ) * 2) • ∑ x, torusChar k x • spinX x := by
  rw [spinT, mul_smul, Finset.smul_sum (r := (2 : ℂ))]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [exp_dotK, smul_comm]

theorem re_trace_spinT {D : SpinOp d L} (hD : D.PosSemidef) (k : Torus d L) :
    (D * ((spinT k)ᴴ * spinT k)).trace.re = 4 * (L : ℝ) ^ d * corrHat D k := by
  have hN := torusCard_pos (d := d) (L := L)
  have h1 : (∑ x, torusChar k x • spinX x : SpinOp d L)ᴴ =
      ∑ x, torusChar k (-x) • spinX x := by
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.conjTranspose_smul, torusChar_neg,
      show (spinX x : SpinOp d L)ᴴ = spinX x from siteOp_conjTranspose x pauliX_conjTranspose]
    rfl
  have h2 : (D * ((∑ x, torusChar k (-x) • spinX x) * ∑ x, torusChar k x • spinX x)).trace =
      ∑ x, ∑ y, torusChar k (y - x) * (corrX D x y : ℂ) := by
    rw [Finset.sum_mul_sum, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
      Matrix.trace_smul, trace_spinX_mul hD, smul_eq_mul, ← torusChar_add, neg_add_eq_sub]
  have h3 : star ((((((L : ℝ) ^ d)⁻¹.sqrt : ℝ) : ℂ) * 2)) * ((((((L : ℝ) ^ d)⁻¹.sqrt : ℝ) : ℂ) * 2)) =
      ((4 * ((L : ℝ) ^ d)⁻¹ : ℝ) : ℂ) := by
    have h4 := Real.mul_self_sqrt (inv_nonneg.2 hN.le)
    rw [star_mul', show star (2 : ℂ) = 2 from Complex.conj_ofNat 2,
      show star (((((L : ℝ) ^ d)⁻¹.sqrt : ℝ) : ℂ)) = ((((L : ℝ) ^ d)⁻¹.sqrt : ℝ) : ℂ) from
        Complex.conj_ofReal _]
    calc _ = 4 * (((((L : ℝ) ^ d)⁻¹.sqrt * ((L : ℝ) ^ d)⁻¹.sqrt : ℝ)) : ℂ) := by
          push_cast
          ring
      _ = _ := by
          rw [h4]
          push_cast
          ring
  rw [spinT_eq, Matrix.conjTranspose_smul, h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_smul, smul_smul, Matrix.trace_smul, h2, h3, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum]
  have h5 : ∀ x, (∑ y, torusChar k (y - x) * (corrX D x y : ℂ)).re =
      ∑ y, phaseCos k (x - y) * corrX D x y := by
    intro x
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.re_mul_ofReal, ← phaseCos_neg k (x - y), neg_sub]
    rfl
  rw [Finset.sum_congr rfl fun x _ => h5 x, corrHat]
  field_simp

theorem corrHat_nonneg {D : SpinOp d L} (hD : D.PosSemidef) (k : Torus d L) : 0 ≤ corrHat D k := by
  have hN := torusCard_pos (d := d) (L := L)
  have h := re_trace_mul_nonneg hD (Matrix.posSemidef_conjTranspose_mul_self (spinT k))
  rw [re_trace_spinT hD] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

theorem sum_corrHat {D : SpinOp d L} (hD1 : D.trace = 1) :
    ∑ k : Torus d L, corrHat D k = 1 / 4 := by
  have hN := torusCard_pos (d := d) (L := L)
  have h := sum_polyMean_corrX D 1
  have h1 : ∀ x : Torus d L, ∑ y, polyMean d L 1 x y * corrX D x y = 1 / 4 := by
    intro x
    rw [polyMean, map_one]
    simp [Matrix.one_apply, corrX_self hD1]
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, nsmul_eq_mul, card_torus] at h
  simp only [Polynomial.eval_one, one_mul] at h
  exact (mul_left_cancel₀ hN.ne' h).symm

theorem sum_gam_corrHat (D : SpinOp d L) :
    ∑ k : Torus d L, gam k * corrHat D k = bondMean (corrX D) := by
  have hN := torusCard_pos (d := d) (L := L)
  have hd := natCast_d_ne_zero (d := d)
  have h := sum_polyMean_corrX D Polynomial.X
  simp only [Polynomial.eval_X] at h
  rw [bondMean, sum_bond_eq _ (corrX_comm D), h]
  field_simp

/-! ### The energy -/

theorem bondMean_mul (G : Torus d L → Torus d L → ℝ) :
    bondMean G * (d * (L : ℝ) ^ d) = ∑ x : Torus d L, ∑ j : Fin d, G x (x + unitVec j) := by
  have hN := (torusCard_pos (d := d) (L := L)).ne'
  have hd := natCast_d_ne_zero (d := d)
  rw [bondMean]
  field_simp

theorem cellMean_mul (g : Torus d L → ℝ) :
    cellMean g * (L : ℝ) ^ d = ∑ x : Torus d L, g x := by
  have hN := (torusCard_pos (d := d) (L := L)).ne'
  rw [cellMean]
  field_simp

theorem abs_bondMean_le {G : Torus d L → Torus d L → ℝ} {r : ℝ} (h : ∀ x y, |G x y| ≤ r) :
    |bondMean G| ≤ r := by
  have hN := torusCard_pos (d := d) (L := L)
  have hd : (0 : ℝ) < d := lt_of_le_of_ne (Nat.cast_nonneg d) (natCast_d_ne_zero (d := d)).symm
  rw [bondMean, abs_mul, abs_inv, abs_of_pos (mul_pos hd hN), inv_mul_le_iff₀ (mul_pos hd hN)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => h _ _)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_torus, Finset.card_univ,
    Fintype.card_fin]
  ring

theorem abs_cellMean_le {g : Torus d L → ℝ} {r : ℝ} (h : ∀ x, |g x| ≤ r) : |cellMean g| ≤ r := by
  have hN := torusCard_pos (d := d) (L := L)
  rw [cellMean, abs_mul, abs_inv, abs_of_pos hN, inv_mul_le_iff₀ hN]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => h x).trans
    (le_of_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul, card_torus]

/-- The energy of the state by means over the bonds and cells. -/
theorem energy_eq {D : SpinOp d L} (hL : Even L) (hL2 : 2 ≤ L) (hDc : Commute D (stagZ d L))
    (Δ f : ℝ) : (D * spinHam d L Δ f).trace.re =
      -((2 * bondMean (corrX D) + Δ * bondMean (corrZ D)) * (d * (L : ℝ) ^ d) +
        f * cellMean (meanZ D) * (L : ℝ) ^ d) := by
  rw [re_trace_spinHam hL hL2 hDc, add_mul, mul_assoc, bondMean_mul, mul_assoc, bondMean_mul,
    mul_assoc f, cellMean_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- The product state gives a lower bound for the correlations. -/
theorem energy_lower {D : SpinOp d L} (hL : Even L) (hL2 : 2 ≤ L) (hDc : Commute D (stagZ d L))
    {Δ f ε : ℝ} (hε : 0 ≤ ε) (henergy : (D * spinHam d L Δ f).trace.re ≤
      sInf (spectrum ℝ (spinHam d L Δ f)) + ε * (L : ℝ) ^ d) :
    1 / 4 - ε ≤ 2 * bondMean (corrX D) + Δ * bondMean (corrZ D) + f * cellMean (meanZ D) / d := by
  have hN := torusCard_pos (d := d) (L := L)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (NeZero.ne d))
  have h1 := sInf_spinHam_le (d := d) (L := L) hL2 Δ f
  rw [energy_eq hL hL2 hDc] at henergy
  have h2 : f * cellMean (meanZ D) / d * (d * (L : ℝ) ^ d) = f * cellMean (meanZ D) * (L : ℝ) ^ d := by
    field_simp
  have h3 : ε * (L : ℝ) ^ d ≤ ε * (d * (L : ℝ) ^ d) := by
    refine mul_le_mul_of_nonneg_left ?_ hε
    nlinarith
  refine le_of_mul_le_mul_right ?_ (show 0 < d * (L : ℝ) ^ d by positivity)
  rw [add_mul, h2]
  linarith

/-- A rotation by a right angle around the `x` axis, in opposite directions on the two sublattices,
gives an upper bound for `a'`. -/
theorem stiffB_le {D : SpinOp d L} (hL : Even L) (hL4 : 4 ≤ L) (hD : D.PosSemidef)
    (hD1 : D.trace = 1) (hDc : Commute D (stagZ d L)) {Δ f ε : ℝ} (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε)
    (henergy : (D * spinHam d L Δ f).trace.re ≤
      sInf (spectrum ℝ (spinHam d L Δ f)) + ε * (L : ℝ) ^ d) :
    stiffB D Δ ≤ stiffA D Δ f + f * cellMean (meanZ D) / (2 * d) + ε := by
  have hN := torusCard_pos (d := d) (L := L)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (NeZero.ne d))
  let b : Unit → Torus d L → ℝ := fun _ x => ((eps x : ℤ) : ℝ) * (Real.pi / 2)
  have h0 := measurement_bound hL hL4 hΔ f hD hD1 hDc b fun _ _ => 0
  have hb : ∀ x : Torus d L, ((eps x : ℤ) : ℝ) = 1 ∨ ((eps x : ℤ) : ℝ) = -1 := by
    intro x
    rcases Int.units_eq_one_or (eps x) with h | h <;> simp [h]
  have h1 : ∀ x (j : Fin d), cosP b x (x + unitVec j) = 1 := by
    intro x j
    simp only [cosP, b, Finset.univ_unique, Finset.prod_singleton, eps_add_unitVec hL (by omega)]
    push_cast
    rw [neg_mul, add_neg_cancel, Real.cos_zero]
  have h2 : ∀ x (j : Fin d), cosM b x (x + unitVec j) = -1 := by
    intro x j
    simp only [cosM, b, Finset.univ_unique, Finset.prod_singleton, eps_add_unitVec hL (by omega)]
    push_cast
    rcases hb x with h | h
    · rw [h, show (1 : ℝ) * (Real.pi / 2) - -1 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
    · rw [h, show (-1 : ℝ) * (Real.pi / 2) - -(-1) * (Real.pi / 2) = -Real.pi by ring, Real.cos_neg,
        Real.cos_pi]
  have h3 : ∀ x, cosO b x = 0 := by
    intro x
    simp only [cosO, b, Finset.univ_unique, Finset.prod_singleton]
    rcases hb x with h | h
    · rw [h, one_mul, Real.cos_pi_div_two]
    · rw [h, neg_one_mul, Real.cos_neg, Real.cos_pi_div_two]
  have h4 : ∀ x (j : Fin d), bondEnergy D b Δ x (x + unitVec j) =
      -(corrX D x (x + unitVec j)) - corrZ D x (x + unitVec j) -
        Δ * corrX D x (x + unitVec j) := by
    intro x j
    rw [bondEnergy, h1, h2]
    ring
  simp only [h3, h4, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero, sub_self, add_zero,
    zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← bondMean_mul] at h0
  rw [energy_eq hL (by omega) hDc] at henergy
  have h6 : f * cellMean (meanZ D) / (2 * d) * (d * (L : ℝ) ^ d) =
      f * cellMean (meanZ D) * (L : ℝ) ^ d / 2 := by
    field_simp
  have h7 : ε * (L : ℝ) ^ d ≤ ε * (d * (L : ℝ) ^ d) := by
    refine mul_le_mul_of_nonneg_left ?_ hε
    nlinarith
  refine le_of_mul_le_mul_right ?_ (show 0 < d * (L : ℝ) ^ d by positivity)
  rw [stiffA, stiffB, add_mul _ ε, add_mul _ (f * cellMean (meanZ D) / (2 * d)),
    add_mul _ (f * cellMean (meanZ D) / (2 * d)), h6]
  linarith

end MeissnerFlux.SpinOrder
