-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.LongRangeState
public import MeissnerFlux.Proofs.SpinOrderTorus

/-!
# Fourier transforms of operators of the cells (Section 6)
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

namespace IR

open scoped Matrix Matrix.Norms.L2Operator
open SpinOrder (torusChar exp_dotK torusChar_add torusChar_neg sum_torusChar)

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

theorem fourierOp_eq (F : Torus d L → Op (Mode d L C)) (k : Torus d L) :
    fourierOp F k = ((Real.sqrt ((L : ℝ) ^ d)⁻¹ : ℝ) : ℂ) • ∑ x, torusChar k x • F x := by
  unfold fourierOp
  simp only [exp_dotK]

theorem fourierOp_adjoint (F : Torus d L → Op (Mode d L C)) (k : Torus d L) :
    (fourierOp F k)ᴴ = ((Real.sqrt ((L : ℝ) ^ d)⁻¹ : ℝ) : ℂ) •
      ∑ x, starRingEnd ℂ (torusChar k x) • (F x)ᴴ := by
  rw [fourierOp_eq, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_smul, RCLike.star_def]

theorem fourierOp_add (F G : Torus d L → Op (Mode d L C)) (k : Torus d L) :
    fourierOp (fun x => F x + G x) k = fourierOp F k + fourierOp G k := by
  unfold fourierOp
  rw [← smul_add, ← Finset.sum_add_distrib]
  simp only [smul_add]

theorem fourierOp_smul (z : ℂ) (F : Torus d L → Op (Mode d L C)) (k : Torus d L) :
    fourierOp (fun x => z • F x) k = z • fourierOp F k := by
  unfold fourierOp
  rw [smul_comm z, Finset.smul_sum (r := z)]
  congr 1
  exact Finset.sum_congr rfl fun x _ => smul_comm _ _ _

theorem fourierOp_comm_left (H : Op (Mode d L C)) (F : Torus d L → Op (Mode d L C))
    (k : Torus d L) : H * fourierOp F k - fourierOp F k * H =
      fourierOp (fun x => H * F x - F x * H) k := by
  unfold fourierOp
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_sum, Matrix.sum_mul,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]

theorem norm_torusChar (k x : Torus d L) : ‖torusChar k x‖ = 1 := by
  rw [← exp_dotK, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem conj_mul_torusChar (k x : Torus d L) :
    starRingEnd ℂ (torusChar k x) * torusChar k x = 1 := by
  rw [Complex.conj_mul', norm_torusChar]
  simp

theorem sqrt_mul_sqrt (d L : ℕ) [NeZero L] :
    ((Real.sqrt ((L : ℝ) ^ d)⁻¹ : ℝ) : ℂ) * ((Real.sqrt ((L : ℝ) ^ d)⁻¹ : ℝ) : ℂ) =
      ((((L : ℝ) ^ d)⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.2 (volume_pos d L).le)]

/-- The commutator of two Fourier transforms, if operators of different cells commute. -/
theorem fourierOp_commutator (F G : Torus d L → Op (Mode d L C)) (k : Torus d L)
    (h : ∀ x y, x ≠ y → (F x)ᴴ * G y = G y * (F x)ᴴ) :
    (fourierOp F k)ᴴ * fourierOp G k - fourierOp G k * (fourierOp F k)ᴴ =
      ((((L : ℝ) ^ d)⁻¹ : ℝ) : ℂ) • ∑ x, ((F x)ᴴ * G x - G x * (F x)ᴴ) := by
  rw [fourierOp_adjoint, fourierOp_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sqrt_mul_sqrt]
  rw [← smul_sub]
  congr 1
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_comm (f := fun x y => (torusChar k x • G x) * (starRingEnd ℂ (torusChar k y) • (F y)ᴴ)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm (torusChar k x), conj_mul_torusChar, one_smul, one_smul]
  · intro y _ hy
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      h x y (Ne.symm hy), mul_comm (torusChar k y), sub_self]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- The orthogonality of the waves. -/
theorem sum_char_mul (x y : Torus d L) :
    ∑ k : Torus d L, starRingEnd ℂ (torusChar k x) * torusChar k y =
      if x = y then (((L : ℝ) ^ d : ℝ) : ℂ) else 0 := by
  have h1 : ∀ k : Torus d L, starRingEnd ℂ (torusChar k x) * torusChar k y = torusChar k (-x + y) := by
    intro k
    rw [torusChar_add, torusChar_neg]
  rw [Finset.sum_congr rfl fun k _ => h1 k, sum_torusChar]
  by_cases hxy : x = y
  · rw [ite_eq_left hxy, ite_eq_left (by rw [hxy, neg_add_cancel])]
    push_cast
    rfl
  · rw [ite_eq_right hxy, ite_eq_right fun h => hxy (neg_add_eq_zero.1 h)]

theorem parseval_general (P : Torus d L → Torus d L → Op (Mode d L C)) :
    ∑ k : Torus d L, ((((L : ℝ) ^ d)⁻¹ : ℝ) : ℂ) •
      ∑ x, ∑ y, (starRingEnd ℂ (torusChar k x) * torusChar k y) • P x y = ∑ x, P x x := by
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl fun y _ => (Finset.sum_smul).symm,
    Finset.sum_congr rfl fun y _ => by rw [sum_char_mul x y], Finset.sum_eq_single x]
  · rw [ite_eq_left rfl, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (volume_pos d L).ne',
      Complex.ofReal_one, one_smul]
  · intro y _ hy
    rw [ite_eq_right (Ne.symm hy), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ x) h

theorem parseval (F : Torus d L → Op (Mode d L C)) :
    ∑ k : Torus d L, (fourierOp F k)ᴴ * fourierOp F k = ∑ x, (F x)ᴴ * F x := by
  rw [← parseval_general fun x y => (F x)ᴴ * F y]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fourierOp_adjoint, fourierOp_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sqrt_mul_sqrt,
    Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem parseval_adjoint (F : Torus d L → Op (Mode d L C)) :
    ∑ k : Torus d L, fourierOp F k * (fourierOp F k)ᴴ = ∑ x, F x * (F x)ᴴ := by
  rw [← parseval_general fun x y => F y * (F x)ᴴ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fourierOp_adjoint, fourierOp_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sqrt_mul_sqrt,
    Finset.sum_mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (torusChar k y)]

/-- The mean over the wave vectors of the squares of the seminorms. -/
theorem mean_stateNorm_le {H : Op (Mode d L C)} (hH : H.IsHermitian) (T : ℝ)
    (F : Torus d L → Op (Mode d L C)) {b : ℝ} (hb : ∀ x, stateNorm T H (F x) ≤ b) :
    ((L : ℝ) ^ d)⁻¹ * ∑ k : Torus d L, stateNorm T H (fourierOp F k) ^ 2 ≤ b ^ 2 := by
  have hN := volume_pos d L
  have h1 : ∑ k : Torus d L, stateNorm T H (fourierOp F k) ^ 2 =
      ∑ x, stateNorm T H (F x) ^ 2 := by
    simp only [stateNorm_sq hH]
    rw [← Complex.re_sum, ← Complex.re_sum, ← Exc.thermal_sum, ← Exc.thermal_sum, parseval]
  rw [h1, inv_mul_le_iff₀ hN]
  refine (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (stateNorm_nonneg _ _ _) (hb x) 2).trans
    (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, card_torus]

theorem mean_stateNorm_adjoint_le {H : Op (Mode d L C)} (hH : H.IsHermitian) (T : ℝ)
    (F : Torus d L → Op (Mode d L C)) {b : ℝ} (hb : ∀ x, stateNorm T H (F x)ᴴ ≤ b) :
    ((L : ℝ) ^ d)⁻¹ * ∑ k : Torus d L, stateNorm T H (fourierOp F k)ᴴ ^ 2 ≤ b ^ 2 := by
  have hN := volume_pos d L
  have h1 : ∑ k : Torus d L, stateNorm T H (fourierOp F k)ᴴ ^ 2 =
      ∑ x, stateNorm T H (F x)ᴴ ^ 2 := by
    simp only [stateNorm_sq hH, Matrix.conjTranspose_conjTranspose]
    rw [← Complex.re_sum, ← Complex.re_sum, ← Exc.thermal_sum, ← Exc.thermal_sum, parseval_adjoint]
  rw [h1, inv_mul_le_iff₀ hN]
  refine (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (stateNorm_nonneg _ _ _) (hb x) 2).trans
    (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, card_torus]

end IR

end MeissnerFlux
