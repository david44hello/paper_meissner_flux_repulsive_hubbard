-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SourcesZsrc

/-!
# Sums over the cells: sizes of the coefficients of the sources
-/

@[expose] public section

namespace MeissnerFlux.Src

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

omit [NeZero d] in
/-- Young's inequality for the weights. -/
theorem pairSum_le {Kd : ℝ} (hKd : ∀ x : Torus d L, ∑ y, Real.exp (-(tdist x y : ℝ)) ≤ Kd) (M : ℕ)
    (v : Torus d L → Bool → ℂ) :
    pairSum (wt M) v ≤ Kd * ∑ x, size v x ^ 2 + 1 / M * (∑ x, size v x) ^ 2 := by
  have h1 : pairSum (wt M) v = ∑ x, ∑ y, Real.exp (-(tdist x y : ℝ)) * (size v x * size v y) +
      1 / M * (∑ x, size v x) ^ 2 := by
    unfold pairSum wt
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [h1]
  refine add_le_add ?_ le_rfl
  have h2 : ∀ x y : Torus d L, Real.exp (-(tdist x y : ℝ)) * (size v x * size v y) ≤
      Real.exp (-(tdist x y : ℝ)) * size v x ^ 2 / 2 +
        Real.exp (-(tdist y x : ℝ)) * size v y ^ 2 / 2 := by
    intro x y
    rw [tdist_comm y x]
    have := Real.exp_pos (-(tdist x y : ℝ))
    nlinarith [mul_nonneg this.le (sq_nonneg (size v x - size v y))]
  have h3 : ∑ x, ∑ y, Real.exp (-(tdist x y : ℝ)) * size v x ^ 2 / 2 ≤
      Kd * (∑ x, size v x ^ 2) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul]
    have := mul_le_mul_of_nonneg_right (hKd x) (sq_nonneg (size v x))
    linarith
  calc _ ≤ ∑ x, ∑ y, (Real.exp (-(tdist x y : ℝ)) * size v x ^ 2 / 2 +
        Real.exp (-(tdist y x : ℝ)) * size v y ^ 2 / 2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h2 x y
    _ = ∑ x, ∑ y, Real.exp (-(tdist x y : ℝ)) * size v x ^ 2 / 2 +
        ∑ x, ∑ y, Real.exp (-(tdist x y : ℝ)) * size v x ^ 2 / 2 := by
        simp only [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
    _ ≤ _ := by linarith

theorem norm_ph (γ : ℝ) (σ : Bool) : ‖ph γ σ‖ = 1 := by
  cases σ
  · change ‖Complex.exp (Complex.I * γ)‖ = 1
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I γ
  · change ‖Complex.exp (-(Complex.I * γ))‖ = 1
    have := Complex.norm_exp_ofReal_mul_I (-γ)
    rw [← this]
    congr 2
    push_cast
    ring

theorem size_srcCoef_le (S : CellData C) (t' s γ : ℝ) (A y : Bond d L → ℝ) (b : Bond d L)
    (x : Torus d L) : size (srcCoef S t' s γ A y b) x ≤ |y b / srcB S t' s| *
      ((if x = b.1 then 2 else 0) + if x = bondEnd b then 2 else 0) := by
  have h1 : ∀ σ, ‖srcCoef S t' s γ A y b x σ‖ ≤ |y b / srcB S t' s| *
      ((if x = b.1 then 1 else 0) + if x = bondEnd b then 1 else 0) := by
    intro σ
    unfold srcCoef
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    · split_ifs
      · rw [norm_ph]
      · rw [norm_zero]
    · split_ifs
      · rw [norm_ph]
      · rw [norm_zero]
  unfold size
  rw [Fintype.sum_bool]
  refine (add_le_add (h1 true) (h1 false)).trans (le_of_eq ?_)
  split_ifs <;> ring

theorem sum_size_srcCoef_le (S : CellData C) (t' s γ : ℝ) (A y : Bond d L → ℝ) (b : Bond d L) :
    ∑ x, size (srcCoef S t' s γ A y b) x ≤ 4 * |y b / srcB S t' s| := by
  refine (Finset.sum_le_sum fun x _ => size_srcCoef_le S t' s γ A y b x).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  simp
  ring

omit [NeZero d] [NeZero L] in
theorem size_sum_le {ι X : Type*} (I : Finset ι) (v : ι → X → Bool → ℂ) (x : X) :
    size (fun x σ => ∑ i ∈ I, v i x σ) x ≤ ∑ i ∈ I, size (v i) x := by
  unfold size
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun σ _ => norm_sum_le _ _

/-- The sum of the squares of the coefficients at the cells, for sources on all bonds. -/
theorem sum_size_sq_le (S : CellData C) (t' s γ : ℝ) (A y : Bond d L → ℝ) :
    ∑ x, size (fun x σ => ∑ b, srcCoef S t' s γ A y b x σ) x ^ 2 ≤
      16 * d * ∑ b, (y b / srcB S t' s) ^ 2 := by
  set r : Bond d L → ℝ := fun b => |y b / srcB S t' s| with hr
  have h1 : ∀ x, size (fun x σ => ∑ b, srcCoef S t' s γ A y b x σ) x ≤
      ∑ j : Fin d, (2 * r (x, j) + 2 * r (x - unitVec j, j)) := by
    intro x
    refine (size_sum_le _ _ x).trans ?_
    refine (Finset.sum_le_sum fun b _ => size_srcCoef_le S t' s γ A y b x).trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, bondEnd]
    congr 1
    · rw [Finset.sum_ite_eq]
      simp [hr, mul_comm]
    · have h2 : ∀ z : Torus d L, (x = z + unitVec j) = (x - unitVec j = z) := fun z =>
        propext sub_eq_iff_eq_add.symm
      simp only [h2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hr]
      rw [mul_comm]
  have h0 : ∀ x, 0 ≤ size (fun x σ => ∑ b, srcCoef S t' s γ A y b x σ) x := fun x => size_nonneg _ x
  have h2 : ∀ x, size (fun x σ => ∑ b, srcCoef S t' s γ A y b x σ) x ^ 2 ≤
      d * ∑ j : Fin d, (8 * r (x, j) ^ 2 + 8 * r (x - unitVec j, j) ^ 2) := by
    intro x
    refine (pow_le_pow_left₀ (h0 x) (h1 x) 2).trans ?_
    have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun j => 2 * r (x, j) + 2 * r (x - unitVec j, j))
    rw [Finset.card_univ, Fintype.card_fin] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_)
      (Nat.cast_nonneg d))
    nlinarith [sq_nonneg (r (x, j) - r (x - unitVec j, j))]
  refine (Finset.sum_le_sum fun x _ => h2 x).trans (le_of_eq ?_)
  have h4 : ∀ j : Fin d, ∑ x : Torus d L, r (x - unitVec j, j) ^ 2 = ∑ x : Torus d L, r (x, j) ^ 2 :=
    fun j => Fintype.sum_equiv (Equiv.subRight (unitVec j)) _ _ fun x => rfl
  have h5 : ∑ b, (y b / srcB S t' s) ^ 2 = ∑ j : Fin d, ∑ x : Torus d L, r (x, j) ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [hr, sq_abs]
  rw [h5, ← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h4]
  ring

end MeissnerFlux.Src
