-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.LatticeOps

/-!
# Fourier coefficients on the torus (Lemma 12.7, the part without operators)
-/

@[expose] public section

namespace MeissnerFlux.Barrier

variable {d L : ℕ} [NeZero L]

/-- The additive character `e(a) = exp(2πi a / L)`. -/
noncomputable abbrev ee (a : ZMod L) : ℂ := ZMod.stdAddChar a

theorem ee_norm (a : ZMod L) : ‖ee a‖ = 1 := by
  rw [ee, ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem ee_conj (a : ZMod L) : starRingEnd ℂ (ee a) = ee (-a) := by
  rw [ee, ee, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

/-- The character `e^{ik·x}` of the torus. -/
noncomputable def chr (k x : Torus d L) : ℂ := ∏ l, ee (k l * x l)

theorem exp_dotK (k x : Torus d L) : Complex.exp (Complex.I * dotK k x) = chr k x := by
  unfold chr dotK
  have h : ∀ l, ee (k l * x l) =
      Complex.exp (2 * Real.pi * Complex.I * (((k l).val : ℂ) * ((x l).val : ℂ)) / L) := by
    intro l
    have h1 : k l * x l = (((k l).val * (x l).val : ℕ) : ℤ) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [ee, h1, ZMod.stdAddChar_coe]
    push_cast
    rfl
  simp only [h]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem chr_add_right (k x y : Torus d L) : chr k (x + y) = chr k x * chr k y := by
  unfold chr
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Pi.add_apply, mul_add, ee, AddChar.map_add_eq_mul]

theorem chr_comm (k x : Torus d L) : chr k x = chr x k := by
  unfold chr
  simp only [mul_comm]

theorem chr_neg_left (k x : Torus d L) : chr (-k) x = starRingEnd ℂ (chr k x) := by
  unfold chr
  rw [map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [ee_conj, Pi.neg_apply, neg_mul]

theorem chr_neg_right (k x : Torus d L) : chr k (-x) = starRingEnd ℂ (chr k x) := by
  rw [chr_comm, chr_neg_left, chr_comm]

/-- A sum over the torus of a product is a product of sums. -/
theorem sum_torus_prod (g : Fin d → ZMod L → ℂ) :
    ∑ x : Torus d L, ∏ l, g l (x l) = ∏ l, ∑ a, g l a := by
  rw [Finset.prod_univ_sum]
  simp

theorem sum_chr (k : Torus d L) :
    ∑ x : Torus d L, chr k x = if k = 0 then (L : ℂ) ^ d else 0 := by
  unfold chr
  rw [sum_torus_prod (fun l a => ee (k l * a))]
  have h : ∀ l, ∑ a : ZMod L, ee (k l * a) = if k l = 0 then (L : ℂ) else 0 := by
    intro l
    have := AddChar.sum_mulShift (k l) (ZMod.isPrimitive_stdAddChar L)
    simp only [mul_comm (k l), ee]
    rw [this, ZMod.card]
    split_ifs <;> simp
  simp only [h]
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right hk]
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hk
    refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    exact ite_eq_right hl

/-- The formula of Parseval. -/
theorem parseval (a : Torus d L → ℂ) :
    ∑ k : Torus d L, ‖∑ x, a x * chr k x‖ ^ 2 = (L : ℝ) ^ d * ∑ x, ‖a x‖ ^ 2 := by
  have h1 : ∀ k : Torus d L, ((‖∑ x, a x * chr k x‖ ^ 2 : ℝ) : ℂ) =
      ∑ x, ∑ y, starRingEnd ℂ (a x) * a y * chr k (y - x) := by
    intro k
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [sub_eq_add_neg, chr_add_right, chr_neg_right, map_mul]
    ring
  have h2 : ((∑ k : Torus d L, ‖∑ x, a x * chr k x‖ ^ 2 : ℝ) : ℂ) =
      (((L : ℝ) ^ d * ∑ x, ‖a x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [h1]
    rw [Finset.sum_comm]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single x]
    · rw [← Finset.mul_sum, sub_self]
      have : ∑ k : Torus d L, chr k (0 : Torus d L) = (L : ℂ) ^ d := by
        simp only [chr_comm _ (0 : Torus d L)]
        rw [sum_chr, ite_eq_left rfl]
      rw [this, ← Complex.conj_mul']
      ring
    · intro y _ hy
      rw [← Finset.mul_sum]
      have : ∑ k : Torus d L, chr k (y - x) = 0 := by
        simp only [chr_comm _ (y - x)]
        rw [sum_chr, ite_eq_right (sub_ne_zero.2 hy)]
      rw [this, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  exact_mod_cast h2

/-- The Fourier coefficient `∑ f(x) e^{-ik·x}`. -/
noncomputable def fhat (f : Torus d L → ℂ) (k : Torus d L) : ℂ :=
  ∑ x, f x * starRingEnd ℂ (chr k x)

/-- The mean over all translations. -/
theorem sum_translate (f a : Torus d L → ℂ) :
    ∑ r : Torus d L, ‖∑ x, f (x - r) * a x‖ ^ 2 =
      ((L : ℝ) ^ d)⁻¹ * ∑ k, ‖fhat f k‖ ^ 2 * ‖∑ x, a x * chr k x‖ ^ 2 := by
  have hL : ((L : ℝ) ^ d) ≠ 0 := by
    have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    positivity
  have h1 := parseval fun r : Torus d L => ∑ x, f (x - r) * a x
  have h2 : ∀ k : Torus d L, ∑ r, (∑ x, f (x - r) * a x) * chr k r =
      fhat f k * ∑ x, a x * chr k x := by
    intro k
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold fhat
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun r => ?_
    rw [Equiv.subLeft_apply, ← chr_neg_right]
    have h3 : chr k r = chr k (-(x - r)) * chr k x := by
      rw [← chr_add_right]
      congr 1
      abel
    rw [h3]
    ring
  simp only [h2, norm_mul, mul_pow] at h1
  rw [h1, ← mul_assoc, inv_mul_cancel₀ hL, one_mul]

theorem norm_fhat_le (f : Torus d L → ℂ) (k : Torus d L) : ‖fhat f k‖ ≤ ∑ x, ‖f x‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
  rw [norm_mul, RCLike.norm_conj]
  unfold chr
  rw [norm_prod]
  simp only [ee_norm, Finset.prod_const_one, mul_one]

/-- The Fourier coefficients of the conjugate function. -/
theorem fhat_conj (f : Torus d L → ℂ) (k : Torus d L) :
    fhat (fun x => starRingEnd ℂ (f x)) k = starRingEnd ℂ (fhat f (-k)) := by
  unfold fhat
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, chr_neg_left, Complex.conj_conj]

/-! ### Products in three dimensions -/

/-- The Fourier sum `∑ u(r) e^{-iκr}` in one dimension. -/
noncomputable def fhat1 (u : ZMod L → ℂ) (κ : ZMod L) : ℂ := ∑ r, u r * starRingEnd ℂ (ee (κ * r))

theorem fhat_prod (u v w : ZMod L → ℂ) (k : Torus 3 L) :
    fhat (fun x : Torus 3 L => u (x 0) * (v (x 1) * w (x 2))) k =
      fhat1 u (k 0) * (fhat1 v (k 1) * fhat1 w (k 2)) := by
  have h0 := sum_torus_prod (L := L) (d := 3) fun l a =>
    (![u, v, w] l) a * starRingEnd ℂ (ee (k l * a))
  simp only [Fin.prod_univ_three] at h0
  have h : ∑ x : Torus 3 L, u (x 0) * starRingEnd ℂ (ee (k 0 * x 0)) *
      (v (x 1) * starRingEnd ℂ (ee (k 1 * x 1))) * (w (x 2) * starRingEnd ℂ (ee (k 2 * x 2))) =
      (∑ a, u a * starRingEnd ℂ (ee (k 0 * a))) * (∑ a, v a * starRingEnd ℂ (ee (k 1 * a))) *
        ∑ a, w a * starRingEnd ℂ (ee (k 2 * a)) := h0
  unfold fhat chr fhat1
  simp only [Fin.prod_univ_three, map_mul]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (h.trans ?_) <;> ring

end MeissnerFlux.Barrier
