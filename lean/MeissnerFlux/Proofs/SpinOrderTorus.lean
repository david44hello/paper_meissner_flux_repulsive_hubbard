-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Spin

/-!
# Polynomials in the mean over the neighbours, on a finite torus

The matrix `nbrMean` on the torus has the waves as eigenvectors, with the eigenvalues `γ(k)`.
-/

@[expose] public section

namespace MeissnerFlux.SpinOrder

open scoped Matrix

set_option linter.unusedSectionVars false

variable {d L : ℕ} [NeZero d] [NeZero L]

/-- The character `exp (i k · x)` of the torus. -/
noncomputable def torusChar (k x : Torus d L) : ℂ := ∏ l, ZMod.stdAddChar (k l * x l)

theorem exp_dotK (k x : Torus d L) :
    Complex.exp (Complex.I * dotK k x) = torusChar k x := by
  have h : ∀ l, (ZMod.stdAddChar (k l * x l) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((k l).val * (x l).val) / L) := by
    intro l
    have h1 := ZMod.stdAddChar_coe (N := L) (((k l).val * (x l).val : ℕ) : ℤ)
    push_cast at h1
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h1
    exact h1
  rw [torusChar, Finset.prod_congr rfl fun l _ => h l, ← Complex.exp_sum, dotK]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem torusChar_add (k x y : Torus d L) :
    torusChar k (x + y) = torusChar k x * torusChar k y := by
  simp only [torusChar, Pi.add_apply, mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

theorem torusChar_neg (k x : Torus d L) :
    torusChar k (-x) = (starRingEnd ℂ) (torusChar k x) := by
  simp only [torusChar, Pi.neg_apply, mul_neg, map_prod, AddChar.map_neg_eq_conj]

theorem torusChar_unitVec (k : Torus d L) (j : Fin d) :
    torusChar k (unitVec j) = ZMod.stdAddChar (k j) := by
  rw [torusChar, Finset.prod_eq_single j]
  · simp [unitVec]
  · intro l _ hl
    simp [unitVec, hl]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem stdAddChar_re (a : ZMod L) :
    (ZMod.stdAddChar a : ℂ).re = Real.cos (2 * Real.pi / L * a.val) := by
  have h1 := ZMod.stdAddChar_coe (N := L) ((a.val : ℕ) : ℤ)
  push_cast at h1
  rw [ZMod.natCast_zmod_val] at h1
  rw [h1, show (2 * Real.pi * Complex.I * (a.val : ℂ) / L : ℂ) =
    ((2 * Real.pi / L * a.val : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

theorem sum_torusChar (x : Torus d L) :
    ∑ k : Torus d L, torusChar k x = if x = 0 then (L : ℂ) ^ d else 0 := by
  classical
  have h1 : ∑ k : Torus d L, torusChar k x = ∏ l, ∑ a : ZMod L, (ZMod.stdAddChar (a * x l) : ℂ) := by
    rw [Fintype.prod_sum]
    rfl
  rw [h1, Finset.prod_congr rfl fun l _ => AddChar.sum_mulShift (x l) (ZMod.isPrimitive_stdAddChar L)]
  split_ifs with hx
  · simp [hx, ZMod.card]
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
    simp only [Pi.zero_apply] at hl
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])

/-- `cos (k · z)` on the torus. -/
noncomputable def phaseCos (k z : Torus d L) : ℝ := (torusChar k z).re

theorem phaseCos_neg (k z : Torus d L) : phaseCos k (-z) = phaseCos k z := by
  rw [phaseCos, torusChar_neg, Complex.conj_re, phaseCos]

theorem phaseCos_zero (k : Torus d L) : phaseCos k 0 = 1 := by
  simp [phaseCos, torusChar]

theorem phaseCos_unitVec (k : Torus d L) (j : Fin d) :
    phaseCos k (unitVec j) = Real.cos (2 * Real.pi / L * (k j).val) := by
  rw [phaseCos, torusChar_unitVec, stdAddChar_re]

theorem phaseCos_add_add_sub (k z u : Torus d L) :
    phaseCos k (z + u) + phaseCos k (z - u) = 2 * phaseCos k u * phaseCos k z := by
  rw [sub_eq_add_neg, phaseCos, phaseCos, torusChar_add, torusChar_add, torusChar_neg]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, phaseCos]
  ring

theorem sum_phaseCos (z : Torus d L) :
    ∑ k : Torus d L, phaseCos k z = if z = 0 then (L : ℝ) ^ d else 0 := by
  have h := congrArg Complex.re (sum_torusChar z)
  rw [Complex.re_sum] at h
  rw [show ∑ k : Torus d L, phaseCos k z = ∑ k : Torus d L, (torusChar k z).re from rfl, h]
  split_ifs
  · rw [show ((L : ℂ) ^ d) = (((L : ℝ) ^ d : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  · rfl

variable (d L) in
/-- The mean over the `2d` neighbours, as a matrix on the torus. -/
noncomputable def nbrMean : Matrix (Torus d L) (Torus d L) ℝ := fun x y =>
  (2 * d : ℝ)⁻¹ * ∑ j, ((if y = x + unitVec j then 1 else 0) + if y = x - unitVec j then 1 else 0)

theorem sum_nbrMean_mul (x : Torus d L) (f : Torus d L → ℝ) :
    ∑ y, nbrMean d L x y * f y = (2 * d : ℝ)⁻¹ * ∑ j, (f (x + unitVec j) + f (x - unitVec j)) := by
  simp only [nbrMean, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [add_mul, Finset.sum_add_distrib]

theorem natCast_d_ne_zero : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)

theorem torusCard_pos : 0 < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d

theorem sum_nbrMean_mul_phaseCos (k x y : Torus d L) :
    ∑ z, nbrMean d L x z * phaseCos k (z - y) = gam k * phaseCos k (x - y) := by
  rw [sum_nbrMean_mul x fun z => phaseCos k (z - y)]
  have h : ∀ j, phaseCos k (x + unitVec j - y) + phaseCos k (x - unitVec j - y) =
      2 * Real.cos (2 * Real.pi / L * (k j).val) * phaseCos k (x - y) := by
    intro j
    rw [← phaseCos_unitVec, ← phaseCos_add_add_sub]
    congr 2 <;> abel
  rw [Finset.sum_congr rfl fun j _ => h j, ← Finset.sum_mul, ← Finset.mul_sum, gam]
  have := natCast_d_ne_zero (d := d)
  field_simp

theorem nbrMean_pow_apply (n : ℕ) (x y : Torus d L) :
    (nbrMean d L ^ n) x y = ((L : ℝ) ^ d)⁻¹ * ∑ k : Torus d L, gam k ^ n * phaseCos k (x - y) := by
  induction n generalizing x with
  | zero =>
    have hN := (torusCard_pos (d := d) (L := L)).ne'
    simp only [pow_zero, one_mul, sum_phaseCos, Matrix.one_apply, sub_eq_zero]
    split_ifs
    · field_simp
    · simp
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Finset.sum_congr rfl fun z _ => by rw [ih z]]
    simp only [← mul_assoc, mul_comm _ ((L : ℝ) ^ d)⁻¹]
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ, mul_assoc, ← sum_nbrMean_mul_phaseCos, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring

variable (d L) in
/-- The polynomial `P` of the mean over the neighbours. -/
noncomputable def polyMean (P : Polynomial ℝ) : Matrix (Torus d L) (Torus d L) ℝ :=
  Polynomial.aeval (nbrMean d L) P

theorem polyMean_apply (P : Polynomial ℝ) (x y : Torus d L) :
    polyMean d L P x y =
      ((L : ℝ) ^ d)⁻¹ * ∑ k : Torus d L, P.eval (gam k) * phaseCos k (x - y) := by
  rw [polyMean, Polynomial.aeval_eq_sum_range, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, nbrMean_pow_apply, Polynomial.eval_eq_sum_range,
    Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem polyMean_mul (P Q : Polynomial ℝ) :
    polyMean d L (P * Q) = polyMean d L P * polyMean d L Q := map_mul _ _ _

theorem polyMean_comm (P : Polynomial ℝ) (x y : Torus d L) :
    polyMean d L P x y = polyMean d L P y x := by
  simp only [polyMean_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← phaseCos_neg k (x - y), neg_sub]

theorem polyMean_diag (P : Polynomial ℝ) (x : Torus d L) :
    polyMean d L P x x = ((L : ℝ) ^ d)⁻¹ * ∑ k : Torus d L, P.eval (gam k) := by
  simp [polyMean_apply, phaseCos_zero]

theorem gam_comp_perm (e : Equiv.Perm (Fin d)) (k : Torus d L) : gam (k ∘ e) = gam k := by
  simp only [gam, Function.comp_apply]
  rw [Equiv.sum_comp e fun j => Real.cos (2 * Real.pi / L * (k j).val)]

theorem polyMean_nbr (P : Polynomial ℝ) (x : Torus d L) (j : Fin d) :
    polyMean d L P x (x + unitVec j) =
      ((L : ℝ) ^ d)⁻¹ * ∑ k : Torus d L, gam k * P.eval (gam k) := by
  rw [polyMean_apply]
  congr 1
  have h1 : ∀ i : Fin d, ∑ k : Torus d L, P.eval (gam k) * phaseCos k (unitVec i) =
      ∑ k : Torus d L, P.eval (gam k) * phaseCos k (unitVec j) := by
    intro i
    rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl (ZMod L)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl (ZMod L))) k = k ∘ Equiv.swap i j := by
      ext l
      simp
    rw [h2, gam_comp_perm, phaseCos_unitVec, phaseCos_unitVec, Function.comp_apply,
      Equiv.swap_apply_left]
  have h3 : ∀ k : Torus d L, phaseCos k (x - (x + unitVec j)) = phaseCos k (unitVec j) := by
    intro k
    rw [← phaseCos_neg]
    congr 1
    abel
  simp only [h3]
  have h4 : (d : ℝ) * ∑ k : Torus d L, P.eval (gam k) * phaseCos k (unitVec j) =
      ∑ i : Fin d, ∑ k : Torus d L, P.eval (gam k) * phaseCos k (unitVec i) := by
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    simp
  have hd := natCast_d_ne_zero (d := d)
  apply mul_left_cancel₀ hd
  rw [h4, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [phaseCos_unitVec, ← Finset.mul_sum]
  rw [gam]
  field_simp

/-- The sum of the absolute values of the coefficients. -/
noncomputable def polyNorm (P : Polynomial ℝ) : ℝ := ∑ n ∈ Finset.range (P.natDegree + 1), |P.coeff n|

theorem polyNorm_nonneg (P : Polynomial ℝ) : 0 ≤ polyNorm P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem nbrMean_nonneg (x y : Torus d L) : 0 ≤ nbrMean d L x y := by
  unfold nbrMean
  positivity

theorem nbrMean_pow_nonneg (n : ℕ) (x y : Torus d L) : 0 ≤ (nbrMean d L ^ n) x y := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    positivity
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (nbrMean_nonneg x z) (ih z)

theorem sum_nbrMean_pow (n : ℕ) (x : Torus d L) : ∑ y, (nbrMean d L ^ n) x y = 1 := by
  induction n generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp only [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ih]
    rw [sum_nbrMean_mul x fun _ => 1]
    have := natCast_d_ne_zero (d := d)
    simp
    field_simp
    norm_num

theorem sum_abs_polyMean_le (P : Polynomial ℝ) (x : Torus d L) :
    ∑ y, |polyMean d L P x y| ≤ polyNorm P := by
  have h : ∀ y, |polyMean d L P x y| ≤
      ∑ n ∈ Finset.range (P.natDegree + 1), |P.coeff n| * (nbrMean d L ^ n) x y := by
    intro y
    rw [polyMean, Polynomial.aeval_eq_sum_range, Matrix.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (nbrMean_pow_nonneg n x y)]
  refine (Finset.sum_le_sum fun y _ => h y).trans ?_
  rw [Finset.sum_comm, polyNorm]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← Finset.mul_sum, sum_nbrMean_pow, mul_one]

/-- The sum of a function on pairs against a polynomial of the mean over the neighbours. -/
theorem sum_polyMean_mul (P : Polynomial ℝ) (G : Torus d L → Torus d L → ℝ) :
    ∑ x, ∑ y, polyMean d L P x y * G x y =
      ∑ k : Torus d L, P.eval (gam k) *
        (((L : ℝ) ^ d)⁻¹ * ∑ x, ∑ y, phaseCos k (x - y) * G x y) := by
  simp only [polyMean_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Sums over the bonds of a symmetric function on pairs. -/
theorem sum_bond_eq (G : Torus d L → Torus d L → ℝ) (hG : ∀ x y, G x y = G y x) :
    ∑ x : Torus d L, ∑ j : Fin d, G x (x + unitVec j) =
      d * ∑ x, ∑ y, polyMean d L Polynomial.X x y * G x y := by
  have h1 : ∀ j : Fin d, ∑ x : Torus d L, G x (x - unitVec j) =
      ∑ x : Torus d L, G x (x + unitVec j) := by
    intro j
    rw [← Equiv.sum_comp (Equiv.addRight (unitVec j : Torus d L))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.coe_addRight, add_sub_cancel_right, hG]
  simp only [polyMean, Polynomial.aeval_X, sum_nbrMean_mul]
  have e1 : ∑ x : Torus d L, ∑ j : Fin d, G x (x + unitVec j) =
      ∑ j : Fin d, ∑ x : Torus d L, G x (x + unitVec j) := Finset.sum_comm
  have e2 : ∑ x : Torus d L, ∑ j : Fin d, (G x (x + unitVec j) + G x (x - unitVec j)) =
      ∑ j : Fin d, ∑ x : Torus d L, (G x (x + unitVec j) + G x (x - unitVec j)) := Finset.sum_comm
  rw [← Finset.mul_sum, e1, e2]
  simp only [Finset.sum_add_distrib, h1]
  have := natCast_d_ne_zero (d := d)
  field_simp
  ring

theorem abs_gam_le (k : Torus d L) : |gam k| ≤ 1 := by
  have hd := natCast_d_ne_zero (d := d)
  rw [gam, abs_mul, abs_inv, Nat.abs_cast]
  have : |∑ j, Real.cos (2 * Real.pi / L * (k j).val)| ≤ d := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _).trans ?_
    simp
  rw [inv_mul_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg d) hd.symm), mul_one]
  exact this

end MeissnerFlux.SpinOrder
