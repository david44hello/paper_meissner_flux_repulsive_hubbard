-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SourcesInfrared

/-!
# The infrared bound for the Fourier components (Corollary 3.5 of the paper)
-/

@[expose] public section

namespace MeissnerFlux.Src

open scoped Matrix Matrix.Norms.L2Operator Topology

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-! ### The quadratic form -/

section Form

/-- The sum over the distances of two windows, as a complex number. -/
noncomputable def ctr (H : Op (Mode d L C)) (s : ℝ) (n : ℕ) (X Y : Op (Mode d L C)) : ℂ :=
  ∑ m ∈ Finset.Ico 1 n, (ex H (-((n - m) * s)) * X * ex H (-(m * s)) * Y).trace

omit [NeZero d] in
theorem ctr_comm (H : Op (Mode d L C)) (s : ℝ) (n : ℕ) (X Y : Op (Mode d L C)) :
    ctr H s n X Y = ctr H s n Y X := by
  unfold ctr
  have h1 := Finset.sum_Ico_reflect (fun m : ℕ =>
    (ex H (-((n - m) * s)) * Y * ex H (-(m * s)) * X).trace) 1 (m := n) (n := n) (by omega)
  rw [show n + 1 - n = 1 by omega, show n + 1 - 1 = n by omega] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h2 := Finset.mem_Ico.1 hm
  rw [Nat.cast_sub h2.2.le, sub_sub_cancel]
  calc (ex H (-((n - m) * s)) * X * ex H (-(m * s)) * Y).trace
      = ((ex H (-((n - m) * s)) * X) * (ex H (-(m * s)) * Y)).trace := by rw [← mul_assoc]
    _ = ((ex H (-(m * s)) * Y) * (ex H (-((n - m) * s)) * X)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by rw [← mul_assoc]

omit [NeZero d] in
theorem ctr_add_smul (H : Op (Mode d L C)) (s : ℝ) (n : ℕ) (X Y : Op (Mode d L C)) :
    ctr H s n (X - Complex.I • Y) (X + Complex.I • Y) = ctr H s n X X + ctr H s n Y Y := by
  have h1 : ctr H s n (X - Complex.I • Y) (X + Complex.I • Y) = ctr H s n X X + ctr H s n Y Y +
      Complex.I * (ctr H s n X Y - ctr H s n Y X) := by
    unfold ctr
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    generalize ex H (-((n - m) * s)) = E₁
    generalize ex H (-(m * s)) = E₂
    simp only [mul_add, mul_sub, add_mul, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    linear_combination (-(E₁ * Y * E₂ * Y).trace) * Complex.I_sq
  rw [h1, ctr_comm H s n X Y, sub_self, mul_zero, add_zero]

omit [NeZero d] in
theorem qForm_eq (H : Op (Mode d L C)) (s : ℝ) (n : ℕ) (O : Op (Mode d L C)) :
    qForm H s n O = (ctr H s n Oᴴ O).re / reTr (ex H (-(n * s))) := by
  have a1 : ∀ m : ℕ, ex H (-((n - m) * s)) =
      NormedSpace.exp ((-(((n - m : ℝ) : ℂ) * s) : ℂ) • H) := by
    intro m
    unfold ex
    rw [Complex.ofReal_neg, Complex.ofReal_mul]
  have a2 : ∀ m : ℕ, ex H (-(m * s)) = NormedSpace.exp ((-((m * s : ℝ) : ℂ)) • H) := by
    intro m
    unfold ex
    rw [Complex.ofReal_neg]
  unfold qForm ctr
  rw [Complex.re_sum, reTr_apply, a2 n]
  simp only [a1, a2]

end Form

/-! ### Waves -/

omit [NeZero d] in
theorem wave_shift (hL4 : 4 ≤ L) [NeZero d] (k x : Torus d L) (j : Fin d) :
    Complex.exp (Complex.I * dotK k (x + unitVec j)) = Complex.exp (Complex.I * dotK k x) *
      Complex.exp (Complex.I * ((2 * Real.pi / L * (k j).val : ℝ) : ℂ)) := by
  have hone : (1 : ZMod L).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hval : (x j + 1).val + L * (((x j).val + 1) / L) = (x j).val + 1 := by
    rw [ZMod.val_add, hone]
    exact Nat.mod_add_div _ _
  set q := ((x j).val + 1) / L with hq
  have hsum : ∑ l, ((k l).val : ℝ) * (((x + unitVec j : Torus d L) l).val : ℝ) =
      ∑ l, ((k l).val : ℝ) * ((x l).val : ℝ) + ((k j).val : ℝ) - (k j).val * (L * q) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase (a := j) _ (fun l => ((k l).val : ℝ) * ((x l).val : ℝ))
        (Finset.mem_univ j)]
    have h1 : ∑ l ∈ Finset.univ.erase j, ((k l).val : ℝ) * (((x + unitVec j : Torus d L) l).val : ℝ) =
        ∑ l ∈ Finset.univ.erase j, ((k l).val : ℝ) * ((x l).val : ℝ) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have h2 : (x + unitVec j : Torus d L) l = x l := by
        simp [unitVec, (Finset.mem_erase.1 hl).1]
      rw [h2]
    have h3 : (x + unitVec j : Torus d L) j = x j + 1 := by simp [unitVec]
    have h4 : (((x j + 1).val : ℕ) : ℝ) = (x j).val + 1 - L * q := by
      have : (((x j + 1).val + L * q : ℕ) : ℝ) = (((x j).val + 1 : ℕ) : ℝ) := by rw [hval]
      push_cast at this
      linarith
    rw [h1, h3, h4]
    ring
  have hL0 : (L : ℝ) ≠ 0 := by
    have : 0 < L := by omega
    positivity
  have hdot : dotK k (x + unitVec j) = dotK k x + 2 * Real.pi / L * (k j).val -
      (((k j).val * q : ℕ) : ℝ) * (2 * Real.pi) := by
    unfold dotK
    rw [hsum]
    push_cast
    field_simp
  rw [hdot, ← Complex.exp_add]
  have hper : Complex.exp (Complex.I * ((((k j).val * q : ℕ) : ℝ) * (2 * Real.pi) : ℝ)) = 1 := by
    have h1 := Complex.exp_nat_mul_two_pi_mul_I ((k j).val * q)
    rw [← h1]
    congr 1
    push_cast
    ring
  have hsplit : Complex.I * ((dotK k x + 2 * Real.pi / L * (k j).val -
      (((k j).val * q : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) +
        Complex.I * ((((k j).val * q : ℕ) : ℝ) * (2 * Real.pi) : ℝ) =
      Complex.I * dotK k x + Complex.I * ((2 * Real.pi / L * (k j).val : ℝ) : ℂ) := by
    push_cast
    ring
  rw [← hsplit, Complex.exp_add, hper, mul_one]

theorem dvg_eq {R : Type*} [Ring R] (g : Bond d L → R) (x : Torus d L) :
    dvg g x = ∑ j : Fin d, (g (x, j) - g (x - unitVec j, j)) := by
  unfold dvg
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : ∀ z : Torus d L, (x = z + unitVec j) = (x - unitVec j = z) := fun z =>
    propext sub_eq_iff_eq_add.symm
  simp only [bondEnd, h2, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem one_sub_mul_one_sub (θ : ℝ) : (1 - Complex.exp (Complex.I * θ)) *
    (1 - Complex.exp (-(Complex.I * θ))) = ((2 - 2 * Real.cos θ : ℝ) : ℂ) := by
  have h1 : Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ)) = 2 * Complex.cos θ := by
    rw [Complex.cos]
    rw [show -(θ : ℂ) * Complex.I = -(Complex.I * θ) by ring, mul_comm (θ : ℂ)]
    ring
  push_cast
  linear_combination h1 - h2

theorem normSq_one_sub (θ : ℝ) : ‖1 - Complex.exp (Complex.I * θ)‖ ^ 2 = 2 - 2 * Real.cos θ := by
  have h1 := one_sub_mul_one_sub θ
  have h2 : starRingEnd ℂ (1 - Complex.exp (Complex.I * θ)) =
      1 - Complex.exp (-(Complex.I * θ)) := by
    rw [map_sub, map_one, conj_exp_I]
  rw [← h2, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
  exact_mod_cast h1

/-- **Corollary 3.5 and the first half of Lemma 12.2:** sources on the bonds in the directions
`D`, on which there is no potential. -/
theorem infrared_fourier (S : CellData C) (hL4 : 4 ≤ L) {t' h s : ℝ} (ht' : 0 < t') (hs : 0 < s)
    {n : ℕ} (hn : 2 ≤ n) (A : Bond d L → ℝ) {K : ℝ}
    (hB : ∀ M, 0 < M → LetterBounds (hamGen S t' h A) s M K)
    {p : Torus d L → Op (Mode d L C)} (hp : IsPairLimit S (hamGen S t' h A) s p) {Kd : ℝ}
    (hKd : ∀ x : Torus d L, ∑ y, Real.exp (-(tdist x y : ℝ)) ≤ Kd) (D : Finset (Fin d))
    (hDA : ∀ b : Bond d L, b.2 ∈ D → A b = 0)
    (hdom : ∀ y : Bond d L → ℝ, (∀ b, b.2 ∉ D → y b = 0) →
      Zlim S t' h s 0 n A (fun _ => y) ≤ partitionGen S (n * s) t' h A)
    (k : Torus d L) (hE : 0 < ∑ j ∈ D, (2 - 2 * Real.cos (2 * Real.pi / L * (k j).val))) :
    qForm (hamGen S t' h A) s n (fourierOp (fun x => p x + (p x)ᴴ) k) ≤
      (srcB S t' s ^ 2 + errC S d s K Kd) /
        ∑ j ∈ D, (2 - 2 * Real.cos (2 * Real.pi / L * (k j).val)) := by
  set H := hamGen S t' h A with hH
  set E := ∑ j ∈ D, (2 - 2 * Real.cos (2 * Real.pi / L * (k j).val)) with hEdef
  set θ : Fin d → ℝ := fun j => 2 * Real.pi / L * (k j).val with hθ
  set ν : ℝ := (((L : ℝ) ^ d)⁻¹).sqrt with hν
  set gc : Bond d L → ℂ := fun b => if b.2 ∈ D then ((ν * E⁻¹ : ℝ) : ℂ) *
    (1 - Complex.exp (Complex.I * θ b.2)) * Complex.exp (Complex.I * dotK k b.1) else 0 with hgc
  have hEC : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hE.ne'
  have hdvg : ∀ x, dvg gc x = (ν : ℂ) * Complex.exp (Complex.I * dotK k x) := by
    intro x
    rw [dvg_eq]
    have h1 : ∀ j : Fin d, gc (x, j) - gc (x - unitVec j, j) = if j ∈ D then
        ((ν * E⁻¹ : ℝ) : ℂ) * ((2 - 2 * Real.cos (θ j) : ℝ) : ℂ) *
          Complex.exp (Complex.I * dotK k x) else 0 := by
      intro j
      simp only [hgc]
      split_ifs
      · have h2 := wave_shift hL4 k (x - unitVec j) j
        rw [sub_add_cancel] at h2
        have h3 : Complex.exp (Complex.I * dotK k (x - unitVec j)) =
            Complex.exp (Complex.I * dotK k x) * Complex.exp (-(Complex.I * θ j)) := by
          rw [h2, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
        rw [h3, ← one_sub_mul_one_sub]
        ring
      · simp
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum]
    rw [show ∑ j ∈ D, (2 - 2 * Real.cos (θ j)) = E from rfl]
    push_cast
    field_simp
  set g₁ : Bond d L → ℝ := fun b => (gc b).re with hg₁
  set g₂ : Bond d L → ℝ := fun b => (gc b).im with hg₂
  have hsplit : ∀ x, dvg gc x = ((dvg g₁ x : ℝ) : ℂ) + Complex.I * ((dvg g₂ x : ℝ) : ℂ) := by
    intro x
    unfold dvg
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 : gc b = (g₁ b : ℂ) + Complex.I * (g₂ b : ℂ) := by
      rw [mul_comm]
      exact (Complex.re_add_im (gc b)).symm
    rw [h1]
    split_ifs <;> push_cast <;> ring
  set X₁ : Op (Mode d L C) := ∑ x, ((dvg g₁ x : ℝ) : ℂ) • herm p x with hX₁
  set X₂ : Op (Mode d L C) := ∑ x, ((dvg g₂ x : ℝ) : ℂ) • herm p x with hX₂
  have hX₁h : X₁.IsHermitian := isHermitian_finset_sum _ _ fun x _ =>
    IsHermitian.real_smul_complex (herm_isHermitian p x) _
  have hX₂h : X₂.IsHermitian := isHermitian_finset_sum _ _ fun x _ =>
    IsHermitian.real_smul_complex (herm_isHermitian p x) _
  have hO : fourierOp (fun x => p x + (p x)ᴴ) k = X₁ + Complex.I • X₂ := by
    unfold fourierOp
    rw [Finset.smul_sum, hX₁, hX₂, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_smul, smul_smul, ← add_smul, ← hsplit, hdvg]
    rfl
  have hOh : (X₁ + Complex.I • X₂)ᴴ = X₁ - Complex.I • X₂ := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX₁h.eq, hX₂h.eq, sub_eq_add_neg,
      ← neg_smul]
    simp
  have hHh : H.IsHermitian := hamGen_isHermitian S t' h A
  have hZpos : 0 < reTr (ex H (-(n * s))) :=
    trace_exp_pos (IsHermitian.real_smul_complex hHh (-(n * s)))
  have hreal : ∀ g : Bond d L → ℝ, (∀ b, b.2 ∉ D → g b = 0) →
      (ctr H s n (∑ x, ((dvg g x : ℝ) : ℂ) • herm p x) (∑ x, ((dvg g x : ℝ) : ℂ) • herm p x)).re ≤
        reTr (ex H (-(n * s))) * ((srcB S t' s ^ 2 + errC S d s K Kd) * ∑ b, g b ^ 2) := by
    intro g hg
    have h1 := infrared_real S ht' hs hn A hB hp hKd g
      (fun b hb => hDA b (by_contra fun h2 => hb (hg b h2)))
      fun ε => hdom _ fun b hb => by rw [hg b hb]; simp
    unfold ctr
    rw [Complex.re_sum]
    exact h1
  have hg₁D : ∀ b, b.2 ∉ D → g₁ b = 0 := fun b hb => by simp [hg₁, hgc, hb]
  have hg₂D : ∀ b, b.2 ∉ D → g₂ b = 0 := fun b hb => by simp [hg₂, hgc, hb]
  have hsq : ∑ b, g₁ b ^ 2 + ∑ b, g₂ b ^ 2 = E⁻¹ := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ b : Bond d L, g₁ b ^ 2 + g₂ b ^ 2 = if b.2 ∈ D then
        (ν * E⁻¹) ^ 2 * (2 - 2 * Real.cos (θ b.2)) else 0 := by
      intro b
      have h2 : g₁ b ^ 2 + g₂ b ^ 2 = ‖gc b‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [h2]
      simp only [hgc]
      split_ifs
      · have h3 : ‖Complex.exp (Complex.I * dotK k b.1)‖ = 1 := by
          rw [mul_comm]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [norm_mul, norm_mul, h3, mul_one, mul_pow, normSq_one_sub, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
      · simp
    rw [Finset.sum_congr rfl fun b _ => h1 b, Fintype.sum_prod_type]
    simp only [Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_const, ← Finset.mul_sum, show ∑ j ∈ D, (2 - 2 * Real.cos (θ j)) = E from rfl]
    have hcard : (Finset.univ : Finset (Torus d L)).card = L ^ d := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hLd : (0 : ℝ) < (L : ℝ) ^ d := by
      have : (0 : ℝ) < L := by
        have : 0 < L := by omega
        exact_mod_cast this
      positivity
    rw [hcard, nsmul_eq_mul, mul_pow, hν, Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
  rw [hO, qForm_eq, hOh, ctr_add_smul, Complex.add_re, div_le_iff₀ hZpos]
  refine (add_le_add (hreal g₁ hg₁D) (hreal g₂ hg₂D)).trans (le_of_eq ?_)
  rw [← mul_add, ← mul_add, hsq]
  field_simp

end MeissnerFlux.Src
