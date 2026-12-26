-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Means over independent signs, and products of cosines
-/

@[expose] public section

namespace MeissnerFlux.SpinOrder

set_option linter.unusedSectionVars false

/-- The sign `±1` of a Boolean. -/
def sgn (a : Bool) : ℝ := if a then 1 else -1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight of the signs `z` if the sign `v` has the mean `u v`. -/
noncomputable def signWeight (u : ι → ℝ) (z : ι → Bool) : ℝ := ∏ v, (1 + sgn (z v) * u v) / 2

theorem sum_signWeight (u : ι → ℝ) : ∑ z, signWeight u z = 1 := by
  simp only [signWeight]
  rw [← Fintype.prod_sum fun v a => (1 + sgn a * u v) / 2]
  refine Finset.prod_eq_one fun v _ => ?_
  simp [sgn]
  ring

theorem sum_signWeight_mul (u : ι → ℝ) (v : ι) : ∑ z, signWeight u z * sgn (z v) = u v := by
  have h : ∀ z : ι → Bool, signWeight u z * sgn (z v) =
      ∏ w, (1 + sgn (z w) * u w) / 2 * if w = v then sgn (z w) else 1 := by
    intro z
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ v fun w => sgn (z w),
      ite_eq_left (Finset.mem_univ v)]
    rfl
  rw [Finset.sum_congr rfl fun z _ => h z,
    ← Fintype.prod_sum fun w a => (1 + sgn a * u w) / 2 * if w = v then sgn a else 1,
    Finset.prod_eq_single v]
  · simp [sgn]
    ring
  · intro w _ hw
    simp [sgn, hw]
    ring
  · intro h
    exact absurd (Finset.mem_univ v) h

theorem sum_signWeight_mul_mul (u : ι → ℝ) (v v' : ι) :
    ∑ z, signWeight u z * (sgn (z v) * sgn (z v')) = if v = v' then 1 else u v * u v' := by
  split_ifs with hv
  · subst hv
    rw [← sum_signWeight u]
    refine Finset.sum_congr rfl fun z _ => ?_
    cases z v <;> simp [sgn]
  have h : ∀ z : ι → Bool, signWeight u z * (sgn (z v) * sgn (z v')) =
      ∏ w, ((1 + sgn (z w) * u w) / 2 * ((if w = v then sgn (z w) else 1) *
        if w = v' then sgn (z w) else 1)) := by
    intro z
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ v fun w => sgn (z w), ite_eq_left (Finset.mem_univ v),
      Finset.prod_ite_eq' Finset.univ v' fun w => sgn (z w), ite_eq_left (Finset.mem_univ v')]
    rfl
  rw [Finset.sum_congr rfl fun z _ => h z,
    ← Fintype.prod_sum fun w a => (1 + sgn a * u w) / 2 * ((if w = v then sgn a else 1) *
        if w = v' then sgn a else 1),
    Finset.prod_eq_mul v v' hv]
  · simp [sgn, hv, Ne.symm hv]
    ring
  · intro w _ hw
    simp [sgn, hw.1, hw.2]
    ring
  · intro h
    exact absurd (Finset.mem_univ v) h
  · intro h
    exact absurd (Finset.mem_univ v') h

theorem signWeight_nonneg {u : ι → ℝ} (hu : ∀ v, |u v| ≤ 1) (z : ι → Bool) : 0 ≤ signWeight u z := by
  refine Finset.prod_nonneg fun v _ => ?_
  have := abs_le.1 (hu v)
  cases z v <;> simp [sgn] <;> linarith [this.1, this.2]

/-- The mean of the square and of the linear term. -/
theorem sum_signWeight_quadratic {u : ι → ℝ} (g : ι → ℝ) (c : ℝ) :
    ∑ z, signWeight u z * ((∑ v, sgn (z v) * g v) ^ 2 / 2 - (∑ v, sgn (z v) * g v) * c) ≤
      (∑ v, g v ^ 2) / 2 + (∑ v, u v * g v) ^ 2 / 2 - (∑ v, u v * g v) * c := by
  have h1 : ∑ z, signWeight u z * ((∑ v, sgn (z v) * g v) * c) = (∑ v, u v * g v) * c := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← sum_signWeight_mul u v, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  have h2 : ∑ z, signWeight u z * (∑ v, sgn (z v) * g v) ^ 2 =
      ∑ v, ∑ v', (if v = v' then 1 else u v * u v') * (g v * g v') := by
    simp only [sq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [← sum_signWeight_mul_mul u v v', Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  have h3 : ∑ v, ∑ v', (if v = v' then 1 else u v * u v') * (g v * g v') ≤
      ∑ v, g v ^ 2 + (∑ v, u v * g v) ^ 2 := by
    rw [sq (∑ v, u v * g v), Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have h4 : g v ^ 2 = ∑ v', if v = v' then g v ^ 2 else 0 := by simp
    rw [h4, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v' _ => ?_
    split_ifs with hv
    · subst hv
      nlinarith [mul_self_nonneg (u v * g v)]
    · apply le_of_eq
      ring
  have h5 : ∑ z, signWeight u z * ((∑ v, sgn (z v) * g v) ^ 2 / 2 - (∑ v, sgn (z v) * g v) * c) =
      (∑ z, signWeight u z * (∑ v, sgn (z v) * g v) ^ 2) / 2 -
        ∑ z, signWeight u z * ((∑ v, sgn (z v) * g v) * c) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [h5, h1, h2]
  linarith

/-- The amplitude of the measurement with the results `z` for the angles `t`. -/
noncomputable def measAmp (t : ι → ℝ) (z : ι → Bool) : ℝ :=
  ∏ v, (Real.cos (t v) + sgn (z v) * Real.sin (t v)) * (√2)⁻¹

theorem sqrt_two_inv_mul : (√2 : ℝ)⁻¹ * (√2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem sum_measAmp_mul (t t' : ι → ℝ) :
    ∑ z, measAmp t z * measAmp t' z = ∏ v, Real.cos (t v - t' v) := by
  simp only [measAmp, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun v a => (Real.cos (t v) + sgn a * Real.sin (t v)) * (√2)⁻¹ *
    ((Real.cos (t' v) + sgn a * Real.sin (t' v)) * (√2)⁻¹)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Real.cos_sub]
  simp only [Fintype.sum_bool, sgn, ite_true, Bool.false_eq_true, ite_false]
  linear_combination (2 * (Real.cos (t v) * Real.cos (t' v) + Real.sin (t v) * Real.sin (t' v))) *
    sqrt_two_inv_mul

theorem measAmp_mul_self (t : ι → ℝ) (z : ι → Bool) :
    measAmp t z * measAmp t z = signWeight (fun v => Real.sin (2 * t v)) z := by
  simp only [measAmp, signWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Real.sin_two_mul]
  have h := Real.sin_sq_add_cos_sq (t v)
  cases z v <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false]
  · linear_combination ((Real.cos (t v) - Real.sin (t v)) ^ 2) * sqrt_two_inv_mul + h / 2
  · linear_combination ((Real.cos (t v) + Real.sin (t v)) ^ 2) * sqrt_two_inv_mul + h / 2

theorem cos_quadratic (x : ℝ) : |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 4 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    have h := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    linarith
  rw [abs_of_nonneg (by linarith)]
  have h3 := abs_le.1 (Real.abs_sub_sin_le (x / 2))
  have h4 : (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 ≤ x ^ 4 / 8 := by
    have h5 : |x / 2 + Real.sin (x / 2)| ≤ 2 * |x / 2| :=
      (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_abs (x := x / 2)])
    have h6 : (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 ≤
        |x / 2 - Real.sin (x / 2)| * |x / 2 + Real.sin (x / 2)| := by
      rw [← abs_mul]
      refine le_trans (le_of_eq ?_) (le_abs_self _)
      ring
    have h7 := mul_le_mul (Real.abs_sub_sin_le (x / 2)) h5 (abs_nonneg _) (by positivity)
    have h8 : |x / 2| ^ 3 / 6 * (2 * |x / 2|) = x ^ 4 / 48 := by
      have : |x / 2| ^ 4 = (x / 2) ^ 4 := Even.pow_abs (by decide) _
      linear_combination this / 3
    have h9 : 0 ≤ x ^ 4 := by positivity
    linarith
  linarith

theorem prod_cos_quadratic (s : Finset ι) (t : ι → ℝ) (h : ∑ v ∈ s, t v ^ 2 ≤ 1) :
    |∏ v ∈ s, Real.cos (t v) - (1 - (∑ v ∈ s, t v ^ 2) / 2)| ≤ (∑ v ∈ s, t v ^ 2) ^ 2 := by
  induction s using Finset.induction with
  | empty => simp
  | insert v s hv ih =>
    rw [Finset.sum_insert hv] at h ⊢
    rw [Finset.prod_insert hv]
    have h0 : 0 ≤ ∑ v ∈ s, t v ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : 0 ≤ t v ^ 2 := sq_nonneg _
    have h2 := ih (by linarith)
    have h3 := cos_quadratic (t v)
    rw [show t v ^ 4 = (t v ^ 2) ^ 2 by ring] at h3
    have h4 := Real.abs_cos_le_one (t v)
    set S := ∑ v ∈ s, t v ^ 2
    set q := t v ^ 2
    set Q := ∏ v ∈ s, Real.cos (t v)
    set c := Real.cos (t v)
    have h5 : c * Q - (1 - (q + S) / 2) =
        c * (Q - (1 - S / 2)) + (c - (1 - q / 2)) * (1 - S / 2) + q * S / 4 := by ring
    rw [h5]
    have h6 : |c * (Q - (1 - S / 2))| ≤ S ^ 2 := by
      rw [abs_mul]
      calc _ ≤ 1 * S ^ 2 := mul_le_mul h4 h2 (abs_nonneg _) (by norm_num)
        _ = _ := one_mul _
    have h7 : |(c - (1 - q / 2)) * (1 - S / 2)| ≤ q ^ 2 / 4 := by
      rw [abs_mul]
      calc _ ≤ q ^ 2 / 4 * 1 := mul_le_mul h3 (abs_le.2 ⟨by linarith, by linarith⟩)
            (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
    have h8 : |q * S / 4| ≤ q * S := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [mul_nonneg h1 h0]
    refine (abs_add_three _ _ _).trans ?_
    nlinarith [mul_nonneg h1 h0]

end MeissnerFlux.SpinOrder
