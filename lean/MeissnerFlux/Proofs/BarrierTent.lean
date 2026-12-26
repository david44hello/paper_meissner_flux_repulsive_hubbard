-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Sources
public import MeissnerFlux.Proofs.BarrierFourier

/-!
# Tents (Section 12.4)

The sources `y` of a shell of wave vectors: `y` is the autocorrelation of an interval of the length
`ℓ`, so its Fourier coefficients are the squares of those of the interval.
-/

@[expose] public section

namespace MeissnerFlux.Barrier

variable {L : ℕ} [NeZero L]

/-- The size `|κ|` of a wave vector in units of `2π / L`. -/
def kabs (κ : ZMod L) : ℕ := κ.valMinAbs.natAbs

/-- The sum of `e^{iκj}` over an interval. -/
noncomputable def boxSum (q : ℕ) (κ : ZMod L) : ℂ := ∑ j ∈ Finset.range q, ee (κ * (j : ZMod L))

theorem ee_eq_exp (κ : ZMod L) (j : ℕ) :
    ee (κ * (j : ZMod L)) = Complex.exp (Complex.I * ((2 * Real.pi * κ.valMinAbs * j / L : ℝ) : ℂ)) := by
  have h1 : κ * (j : ZMod L) = ((κ.valMinAbs * j : ℤ) : ZMod L) := by
    simp
  rw [h1, ee, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem ee_mul_nat (κ : ZMod L) (j : ℕ) : ee (κ * (j : ZMod L)) = ee κ ^ j := by
  rw [mul_comm, ← nsmul_eq_mul, ee, AddChar.map_nsmul_eq_pow]

theorem kabs_le (κ : ZMod L) : (kabs κ : ℝ) ≤ L / 2 := by
  have h := ZMod.natAbs_valMinAbs_le κ
  have h2 : 2 * kabs κ ≤ L := by
    unfold kabs
    omega
  have h3 : (2 : ℝ) * kabs κ ≤ L := by exact_mod_cast h2
  linarith

omit [NeZero L] in
theorem kabs_eq_zero {κ : ZMod L} : kabs κ = 0 ↔ κ = 0 := by
  unfold kabs
  rw [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero]

omit [NeZero L] in
theorem abs_valMinAbs_cast (κ : ZMod L) : |(κ.valMinAbs : ℝ)| = kabs κ := by
  unfold kabs
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem Lpos : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)

theorem ee_sub_one_ge (κ : ZMod L) : 4 * kabs κ / L ≤ ‖ee κ - 1‖ := by
  have hL : (0 : ℝ) < L := Lpos
  have h1 := ee_eq_exp κ 1
  rw [Nat.cast_one, mul_one] at h1
  rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
  set x : ℝ := 2 * Real.pi * κ.valMinAbs * (1 : ℕ) / L / 2 with hx
  have hx1 : |x| = Real.pi * kabs κ / L := by
    have : x = Real.pi * κ.valMinAbs / L := by
      rw [hx]
      push_cast
      ring
    rw [this, abs_div, abs_mul, abs_valMinAbs_cast, abs_of_pos Real.pi_pos, abs_of_pos hL]
  have hx2 : |x| ≤ Real.pi / 2 := by
    rw [hx1, div_le_iff₀ hL]
    have := mul_le_mul_of_nonneg_left (kabs_le κ) Real.pi_pos.le
    linarith
  have h2 := Real.mul_abs_le_abs_sin hx2
  rw [hx1] at h2
  have h3 : 2 / Real.pi * (Real.pi * kabs κ / L) = 2 * kabs κ / L := by
    field_simp
  rw [h3] at h2
  calc 4 * (kabs κ : ℝ) / L = 2 * (2 * kabs κ / L) := by ring
    _ ≤ _ := by linarith

theorem ee_sub_one_le (κ : ZMod L) : ‖ee κ - 1‖ ≤ 2 * Real.pi * kabs κ / L := by
  have hL : (0 : ℝ) < L := Lpos
  have h1 := ee_eq_exp κ 1
  rw [Nat.cast_one, mul_one] at h1
  rw [h1]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, abs_valMinAbs_cast, abs_of_pos hL,
    abs_of_pos Real.pi_pos]
  norm_num

theorem norm_boxSum_le (q : ℕ) (κ : ZMod L) : ‖boxSum q κ‖ ≤ q := by
  refine (norm_sum_le _ _).trans ?_
  simp

theorem norm_boxSum_mul_le (q : ℕ) (κ : ZMod L) : ‖boxSum q κ‖ * ‖ee κ - 1‖ ≤ 2 := by
  have h : boxSum q κ * (ee κ - 1) = ee κ ^ q - 1 := by
    unfold boxSum
    simp only [ee_mul_nat]
    exact geom_sum_mul _ _
  rw [← norm_mul, h]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, ee_norm, one_pow, norm_one]
  norm_num

/-- The wave vectors for which all terms of the sum over an interval have a large real part. -/
def Near (q : ℕ) (κ : ZMod L) : Prop := ∀ j < q, 1 / 2 ≤ (ee (κ * (j : ZMod L))).re

theorem Near.le_boxSum {q : ℕ} {κ : ZMod L} (h : Near q κ) : (q : ℝ) / 2 ≤ ‖boxSum q κ‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  unfold boxSum
  rw [Complex.re_sum]
  have := Finset.card_nsmul_le_sum (Finset.range q) (fun j => (ee (κ * (j : ZMod L))).re) (1 / 2)
    fun j hj => h j (Finset.mem_range.1 hj)
  rw [Finset.card_range, nsmul_eq_mul] at this
  linarith

theorem near_zero (q : ℕ) : Near q (0 : ZMod L) := by
  intro j _
  rw [zero_mul, ee, AddChar.map_zero_eq_one, Complex.one_re]
  norm_num

theorem norm_ee_sub_one_sq (κ : ZMod L) : ‖ee κ - 1‖ ^ 2 = 2 - 2 * (ee κ).re := by
  have h1 := Complex.normSq_sub (ee κ) 1
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ee_norm, map_one, map_one, mul_one] at h1
  linarith

/-- A wave vector that is not near zero has a large energy. -/
theorem not_near_le {q : ℕ} {κ : ZMod L} (h : ¬Near q κ) : 1 / (q : ℝ) ^ 2 ≤ ‖ee κ - 1‖ ^ 2 := by
  unfold Near at h
  push Not at h
  obtain ⟨j, hj, hre⟩ := h
  have h1 : 1 ≤ ‖ee (κ * (j : ZMod L)) - 1‖ := by
    have h2 := norm_ee_sub_one_sq (κ * (j : ZMod L))
    nlinarith [norm_nonneg (ee (κ * (j : ZMod L)) - 1)]
  have h3 : ‖ee (κ * (j : ZMod L)) - 1‖ ≤ j * ‖ee κ - 1‖ := by
    rw [ee_mul_nat, ← geom_sum_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
    simp
  have h4 : 1 ≤ q * ‖ee κ - 1‖ := by
    refine (h1.trans h3).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact_mod_cast hj.le
  have hq : (0 : ℝ) < q := by
    have : 0 < q := by omega
    exact_mod_cast this
  rw [div_le_iff₀ (by positivity), ← mul_pow]
  rw [mul_comm]
  exact one_le_pow₀ h4

/-- An interval of `ZMod L`. -/
noncomputable def boxInd (q : ℕ) (r : ZMod L) : ℂ := if r.val < q then 1 else 0

theorem sum_box {M : Type*} [AddCommMonoid M] {q : ℕ} (hq : q ≤ L) (g : ZMod L → M) :
    ∑ r : ZMod L, (if r.val < q then g r else 0) = ∑ j ∈ Finset.range q, g (j : ℕ) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ => ((j : ℕ) : ZMod L)) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [Finset.mem_filter, ZMod.val_cast_of_lt (hj'.trans_le hq)]
    exact ⟨Finset.mem_univ _, hj'⟩
  · intro j hj j' hj' h
    have h1 := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt ((Finset.mem_range.1 hj).trans_le hq),
      ZMod.val_cast_of_lt ((Finset.mem_range.1 hj').trans_le hq)] at h1
  · intro r hr
    exact ⟨r.val, Finset.mem_range.2 (Finset.mem_filter.1 hr).2, ZMod.natCast_zmod_val r⟩
  · intro j _
    rfl

theorem fhat1_boxInd {q : ℕ} (hq : q ≤ L) (κ : ZMod L) :
    fhat1 (boxInd q) κ = starRingEnd ℂ (boxSum q κ) := by
  unfold fhat1 boxInd boxSum
  have h := sum_box hq fun r => starRingEnd ℂ (ee (κ * r))
  rw [map_sum, ← h]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

theorem norm_fhat1_boxInd {q : ℕ} (hq : q ≤ L) (κ : ZMod L) :
    ‖fhat1 (boxInd q) κ‖ = ‖boxSum q κ‖ := by
  rw [fhat1_boxInd hq, RCLike.norm_conj]

/-! ### The tent -/

/-- The tent: `ℓ⁻¹` times the number of pairs `i, j < ℓ` with `i - j = r`. -/
noncomputable def tent (ℓ : ℕ) (r : ZMod L) : ℝ :=
  (ℓ : ℝ)⁻¹ * ∑ j ∈ Finset.range ℓ, ∑ i ∈ Finset.range ℓ,
    if ((i : ℕ) : ZMod L) - (j : ℕ) = r then (1 : ℝ) else 0

omit [NeZero L] in
theorem tent_nonneg (ℓ : ℕ) (r : ZMod L) : 0 ≤ tent ℓ r := by
  unfold tent
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_)
  split_ifs <;> norm_num

omit [NeZero L] in
theorem tent_le_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓL : ℓ ≤ L) (r : ZMod L) : tent ℓ r ≤ 1 := by
  have hpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have h1 : ∀ j ∈ Finset.range ℓ, ∑ i ∈ Finset.range ℓ,
      (if ((i : ℕ) : ZMod L) - (j : ℕ) = r then (1 : ℝ) else 0) ≤ 1 := by
    intro j _
    rw [Finset.sum_boole]
    have : (Finset.filter (fun i : ℕ => ((i : ℕ) : ZMod L) - (j : ℕ) = r)
        (Finset.range ℓ)).card ≤ 1 := by
      refine Finset.card_le_one.2 fun i hi i' hi' => ?_
      rw [Finset.mem_filter, Finset.mem_range] at hi hi'
      have h2 : ((i : ℕ) : ZMod L) = (i' : ℕ) := sub_left_injective (hi.2.trans hi'.2.symm)
      have h3 := congrArg ZMod.val h2
      rwa [ZMod.val_cast_of_lt (hi.1.trans_le hℓL), ZMod.val_cast_of_lt (hi'.1.trans_le hℓL)] at h3
    exact_mod_cast this
  unfold tent
  rw [inv_mul_le_iff₀ hpos]
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [Finset.card_range, nsmul_eq_mul]

theorem sum_tent {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ∑ r : ZMod L, tent ℓ r = ℓ := by
  have hpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  unfold tent
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h1 : ∀ j ∈ Finset.range ℓ, ∑ r : ZMod L, ∑ i ∈ Finset.range ℓ,
      (if ((i : ℕ) : ZMod L) - (j : ℕ) = r then (1 : ℝ) else 0) = ℓ := by
    intro j _
    rw [Finset.sum_comm]
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

theorem sum_tent_sq_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓL : ℓ ≤ L) : ∑ r : ZMod L, tent ℓ r ^ 2 ≤ ℓ := by
  rw [← sum_tent (L := L) hℓ]
  refine Finset.sum_le_sum fun r _ => ?_
  have h0 := tent_nonneg ℓ r
  have h1 := tent_le_one hℓ hℓL r
  nlinarith

/-- The total variation of a tent is at most two. -/
theorem sum_tent_diff_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ r : ZMod L, |tent ℓ r - tent ℓ (r - 1)| ≤ 2 := by
  have hpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have h1 : ∀ r : ZMod L, tent ℓ r - tent ℓ (r - 1) = (ℓ : ℝ)⁻¹ * ∑ j ∈ Finset.range ℓ,
      ((if ((0 : ℕ) : ZMod L) - (j : ℕ) = r then (1 : ℝ) else 0) -
        if ((ℓ : ℕ) : ZMod L) - (j : ℕ) = r then (1 : ℝ) else 0) := by
    intro r
    unfold tent
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_range_sub' (fun i : ℕ => if ((i : ℕ) : ZMod L) - (j : ℕ) = r then (1 : ℝ) else 0),
      Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ((i : ℕ) : ZMod L) - (j : ℕ) = r - 1 ↔ ((i + 1 : ℕ) : ZMod L) - (j : ℕ) = r := by
      push_cast
      constructor <;> intro h
      · linear_combination h
      · linear_combination h
    simp only [this]
  have h2 : ∀ r : ZMod L, |tent ℓ r - tent ℓ (r - 1)| ≤ (ℓ : ℝ)⁻¹ * ∑ j ∈ Finset.range ℓ,
      ((if ((0 : ℕ) : ZMod L) - (j : ℕ) = r then (1 : ℝ) else 0) +
        if ((ℓ : ℕ) : ZMod L) - (j : ℕ) = r then (1 : ℝ) else 0) := by
    intro r
    rw [h1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ℓ : ℝ)⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs <;> norm_num
  refine (Finset.sum_le_sum fun r _ => h2 r).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_le_iff₀ hpos]
  linarith

theorem norm_exp_sub_one_le' (α : ℝ) : ‖Complex.exp (Complex.I * α) - 1‖ ≤ |α| :=
  Real.norm_exp_I_mul_ofReal_sub_one_le

theorem sum_srcCoeff_tent_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : ℝ) :
    ∑ r : ZMod L, ‖srcCoeff 0 α (tent ℓ) r‖ ≤ 2 + 2 * |α| * ℓ := by
  have h1 : ∀ r : ZMod L, ‖srcCoeff 0 α (tent ℓ) r‖ ≤
      |tent ℓ r - tent ℓ (r - 1)| + |α| * tent ℓ r + |α| * tent ℓ (r - 1) := by
    intro r
    have h2 : srcCoeff 0 α (tent ℓ) r = ((tent ℓ r - tent ℓ (r - 1) : ℝ) : ℂ) +
        (Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) - 1) * tent ℓ r -
        (Complex.exp (Complex.I * α) - 1) * tent ℓ (r - 1) := by
      unfold srcCoeff
      have h3 : -(Complex.I * (α : ℂ)) = Complex.I * ((-α : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h3, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      push_cast
      ring
    rw [h2]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (tent_nonneg _ _)]
      refine mul_le_mul_of_nonneg_right ?_ (tent_nonneg _ _)
      have := norm_exp_sub_one_le' (-α)
      rwa [abs_neg] at this
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (tent_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (norm_exp_sub_one_le' α) (tent_nonneg _ _)
  refine (Finset.sum_le_sum fun r _ => h1 r).trans ?_
  have h2 : ∑ r : ZMod L, tent ℓ (r - 1) = ℓ := by
    rw [← sum_tent (L := L) hℓ]
    exact Fintype.sum_equiv (Equiv.subRight 1) _ _ fun _ => rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2,
    sum_tent hℓ]
  have := sum_tent_diff_le (L := L) hℓ
  linarith

/-- The Fourier coefficients of `u`. -/
theorem fhat1_srcCoeff (α : ℝ) (y : ZMod L → ℝ) (κ : ZMod L) :
    ‖fhat1 (srcCoeff 0 α y) κ‖ =
      ‖ee κ - Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ))‖ * ‖fhat1 (fun r => (y r : ℂ)) κ‖ := by
  have h1 : fhat1 (srcCoeff 0 α y) κ =
      (Complex.exp (-(Complex.I * α)) - Complex.exp (Complex.I * α) * starRingEnd ℂ (ee κ)) *
        fhat1 (fun r => (y r : ℂ)) κ := by
    have h2 : ∑ r : ZMod L, (y (r - 1) : ℂ) * starRingEnd ℂ (ee (κ * r)) =
        starRingEnd ℂ (ee κ) * fhat1 (fun r => (y r : ℂ)) κ := by
      unfold fhat1
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.subRight 1) _ _ fun r => ?_
      rw [Equiv.subRight_apply]
      have h3 : κ * r = κ + κ * (r - 1) := by ring
      rw [h3, ee, AddChar.map_add_eq_mul, map_mul]
      ring
    have h4 : ∀ r, srcCoeff 0 α y r * starRingEnd ℂ (ee (κ * r)) =
        Complex.exp (-(Complex.I * α)) * (y r * starRingEnd ℂ (ee (κ * r))) -
          Complex.exp (Complex.I * α) * (y (r - 1) * starRingEnd ℂ (ee (κ * r))) := by
      intro r
      unfold srcCoeff
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      ring
    unfold fhat1 at h2 ⊢
    simp only [h4]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2]
    ring
  rw [h1, norm_mul]
  congr 1
  have h5 : ee κ * starRingEnd ℂ (ee κ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ee_norm]
    norm_num
  have h6 : Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * α)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h7 : ee κ - Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) = (ee κ * Complex.exp (Complex.I * α)) *
      (Complex.exp (-(Complex.I * α)) - Complex.exp (Complex.I * α) * starRingEnd ℂ (ee κ)) := by
    have h8 : Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) =
        Complex.exp (Complex.I * α) * Complex.exp (Complex.I * α) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h8]
    linear_combination (-ee κ) * h6 + Complex.exp (Complex.I * α) * Complex.exp (Complex.I * α) * h5
  rw [h7, norm_mul, norm_mul, ee_norm, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
    one_mul]

theorem fhat1_tent (ℓ : ℕ) (κ : ZMod L) :
    ‖fhat1 (fun r => (tent ℓ r : ℂ)) κ‖ = (ℓ : ℝ)⁻¹ * ‖boxSum ℓ κ‖ ^ 2 := by
  have h1 : fhat1 (fun r => (tent ℓ r : ℂ)) κ =
      (ℓ : ℂ)⁻¹ * (boxSum ℓ κ * starRingEnd ℂ (boxSum ℓ κ)) := by
    unfold fhat1 tent boxSum
    push_cast
    simp only [mul_assoc]
    rw [← Finset.mul_sum, map_sum, Finset.sum_mul_sum]
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single ((i : ZMod L) - (j : ZMod L))
      (fun r _ hr => by rw [ite_eq_right fun h => hr h.symm, Complex.ofReal_zero, zero_mul])
      fun h => absurd (Finset.mem_univ _) h, ite_eq_left rfl, Complex.ofReal_one, one_mul]
    rw [mul_sub, sub_eq_add_neg, ee, AddChar.map_add_eq_mul, map_mul]
    change starRingEnd ℂ (ee (κ * (i : ZMod L))) * starRingEnd ℂ (ee (-(κ * (j : ZMod L)))) = _
    rw [← ee_conj, Complex.conj_conj, mul_comm]
  rw [h1, norm_mul, norm_mul, RCLike.norm_conj, norm_inv, Complex.norm_natCast, sq]

/-! ### The tent of a shell -/

/-- The length of the tent for the wave vectors `2^i ≤ |κ| < 2^{i+1}`. -/
def ell (L i : ℕ) : ℕ := L / (12 * 2 ^ i) + 1

omit [NeZero L] in
theorem ell_ge (i : ℕ) : (L : ℝ) / (12 * 2 ^ i) ≤ ell L i := by
  have h1 := Nat.lt_div_mul_add (a := L) (b := 12 * 2 ^ i) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have h2 : L ≤ ell L i * (12 * 2 ^ i) := by
    unfold ell
    rw [add_mul, one_mul]
    omega
  exact_mod_cast h2

omit [NeZero L] in
theorem ell_le {i : ℕ} (hi : 2 * 2 ^ i ≤ L) : (ell L i : ℝ) ≤ L / 2 ^ i := by
  have h1 : ((L / (12 * 2 ^ i) : ℕ) : ℝ) ≤ L / (12 * 2 ^ i) := by
    have := @Nat.cast_div_le ℝ _ _ _ L (12 * 2 ^ i)
    push_cast at this
    exact this
  have h2 : (2 : ℝ) * 2 ^ i ≤ L := by exact_mod_cast hi
  have h3 : (1 : ℝ) ≤ L / (2 * 2 ^ i) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  unfold ell
  push_cast
  have h4 : (L : ℝ) / (12 * 2 ^ i) + L / (2 * 2 ^ i) ≤ L / 2 ^ i := by
    have h5 : (L : ℝ) / (12 * 2 ^ i) + L / (2 * 2 ^ i) = 7 / 12 * (L / 2 ^ i) := by
      ring
    rw [h5]
    have : (0 : ℝ) ≤ L / 2 ^ i := by positivity
    linarith
  linarith

omit [NeZero L] in
theorem ell_le_L {i : ℕ} (hi : 2 * 2 ^ i ≤ L) : ell L i ≤ L := by
  have h1 := ell_le hi
  have h2 : (L : ℝ) / 2 ^ i ≤ L := div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
  exact_mod_cast h1.trans h2

theorem near_ell {i : ℕ} {κ : ZMod L} (hκ : kabs κ < 2 * 2 ^ i) : Near (ell L i) κ := by
  have hL : (0 : ℝ) < L := Lpos
  intro j hj
  rw [ee_eq_exp, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have h1 : (j : ℝ) ≤ L / (12 * 2 ^ i) := by
    have h2 : j ≤ L / (12 * 2 ^ i) := by
      unfold ell at hj
      omega
    have h3 := @Nat.cast_div_le ℝ _ _ _ L (12 * 2 ^ i)
    push_cast at h3
    exact (Nat.cast_le.2 h2).trans h3
  have h2 : (kabs κ : ℝ) ≤ 2 * 2 ^ i := by exact_mod_cast hκ.le
  have h3 : |2 * Real.pi * κ.valMinAbs * j / L| ≤ Real.pi / 3 := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_valMinAbs_cast, abs_of_pos hL,
      abs_of_pos Real.pi_pos, Nat.abs_cast, abs_two, div_le_iff₀ hL]
    calc 2 * Real.pi * kabs κ * j ≤ 2 * Real.pi * (2 * 2 ^ i) * (L / (12 * 2 ^ i)) := by
          have := Real.pi_pos
          gcongr
      _ = Real.pi / 3 * L := by
          field_simp
          norm_num
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ h3
  linarith [Real.pi_pos]

theorem phase_ge {α : ℝ} (hα : |α| ≤ Real.pi / (2 * L)) {κ : ZMod L} (hκ : 1 ≤ kabs κ) :
    4 / 5 * kabs κ / L ≤ ‖ee κ - Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ))‖ := by
  have hL : (0 : ℝ) < L := Lpos
  have h1 := ee_sub_one_ge κ
  have h2 := norm_exp_sub_one_le' (2 * α)
  have h3 : |2 * α| ≤ Real.pi / L := by
    rw [abs_mul, abs_two]
    calc 2 * |α| ≤ 2 * (Real.pi / (2 * L)) := by linarith
      _ = _ := by field_simp
  have h4 : ‖ee κ - 1‖ ≤ ‖ee κ - Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ))‖ +
      ‖Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h5 : Real.pi / L ≤ 16 / 5 * kabs κ / L := by
    have h6 : (1 : ℝ) ≤ kabs κ := by exact_mod_cast hκ
    have := Real.pi_lt_d2
    gcongr
    linarith
  have h7 : 4 * (kabs κ : ℝ) / L = 4 / 5 * kabs κ / L + 16 / 5 * kabs κ / L := by ring
  linarith

theorem phase_le {α : ℝ} (hα : |α| ≤ Real.pi / (2 * L)) (κ : ZMod L) :
    ‖ee κ - Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ))‖ ≤ 10 * max (kabs κ : ℝ) 1 / L := by
  have hL : (0 : ℝ) < L := Lpos
  have h1 := ee_sub_one_le κ
  have h2 := norm_exp_sub_one_le' (2 * α)
  have h3 : |2 * α| ≤ Real.pi / L := by
    rw [abs_mul, abs_two]
    calc 2 * |α| ≤ 2 * (Real.pi / (2 * L)) := by linarith
      _ = _ := by field_simp
  have h4 : ‖ee κ - Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ))‖ ≤ ‖ee κ - 1‖ +
      ‖Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) - 1‖ := by
    have h5 : ee κ - Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) = (ee κ - 1) -
        (Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) - 1) := by ring
    rw [h5]
    exact norm_sub_le _ _
  refine (h4.trans (add_le_add h1 (h2.trans h3))).trans ?_
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hL.le
  have h5 := le_max_left (kabs κ : ℝ) 1
  have h6 := le_max_right (kabs κ : ℝ) 1
  have h7 := Real.pi_lt_d2
  have h8 := Real.pi_pos
  have h9 : (0 : ℝ) ≤ kabs κ := Nat.cast_nonneg _
  nlinarith

theorem shell_ge {α : ℝ} (hα : |α| ≤ Real.pi / (2 * L)) {i : ℕ} {κ : ZMod L}
    (hκ : 2 ^ i ≤ kabs κ) (hκ2 : kabs κ < 2 * 2 ^ i) :
    1 / 60 ≤ ‖fhat1 (srcCoeff 0 α (tent (ell L i))) κ‖ := by
  have hL : (0 : ℝ) < L := Lpos
  have hJ : (0 : ℝ) < 2 ^ i := by positivity
  have h1 := phase_ge hα (κ := κ) (Nat.one_le_two_pow.trans hκ)
  have h2 := (near_ell (L := L) hκ2).le_boxSum
  have h3 := ell_ge (L := L) i
  have hℓ : (0 : ℝ) < ell L i := by
    unfold ell
    positivity
  have h4 : (2 : ℝ) ^ i ≤ kabs κ := by exact_mod_cast hκ
  rw [fhat1_srcCoeff, fhat1_tent]
  calc (1 / 60 : ℝ) = 4 / 5 * 2 ^ i / L * (L / (12 * 2 ^ i) / 4) := by
        field_simp
        norm_num
    _ ≤ 4 / 5 * kabs κ / L * (ell L i / 4) := by gcongr
    _ = 4 / 5 * kabs κ / L * ((ell L i : ℝ)⁻¹ * (ell L i / 2) ^ 2) := by
        field_simp
        ring
    _ ≤ _ := by gcongr

theorem shell_le {α : ℝ} (hα : |α| ≤ Real.pi / (2 * L)) {i : ℕ} (hi : 2 * 2 ^ i ≤ L) (κ : ZMod L) :
    ‖fhat1 (srcCoeff 0 α (tent (ell L i))) κ‖ ^ 2 ≤
      900 * min ((max (kabs κ : ℝ) 1 / 2 ^ i) ^ 2) ((2 ^ i / max (kabs κ : ℝ) 1) ^ 2) := by
  have hL : (0 : ℝ) < L := Lpos
  have hJ : (0 : ℝ) < 2 ^ i := by positivity
  have hJ1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  set m : ℝ := max (kabs κ : ℝ) 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  have hm0 : 0 < m := by linarith
  have hℓ : (0 : ℝ) < ell L i := by
    unfold ell
    positivity
  have h1 := phase_le hα κ
  rw [← hm] at h1
  have h2 : ‖fhat1 (srcCoeff 0 α (tent (ell L i))) κ‖ ≤ 30 * (m / 2 ^ i) := by
    rw [fhat1_srcCoeff, fhat1_tent]
    have h3 := norm_boxSum_le (ell L i) κ
    calc _ ≤ 10 * m / L * ((ell L i : ℝ)⁻¹ * (ell L i : ℝ) ^ 2) := by gcongr
      _ = 10 * m / L * ell L i := by
          field_simp
      _ ≤ 10 * m / L * (L / 2 ^ i) := by
          have := ell_le hi
          gcongr
      _ = 10 * (m / 2 ^ i) := by field_simp
      _ ≤ _ := by
          have : 0 < m / 2 ^ i := by positivity
          linarith
  have h4 : ‖fhat1 (srcCoeff 0 α (tent (ell L i))) κ‖ ≤ 30 * (2 ^ i / m) := by
    rcases Nat.eq_zero_or_pos (kabs κ) with h0 | hpos
    · have hm' : m = 1 := by rw [hm, h0]; simp
      refine h2.trans ?_
      rw [hm', div_one, one_div]
      have : ((2 : ℝ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ1
      linarith
    · have hk1 : (1 : ℝ) ≤ kabs κ := by exact_mod_cast hpos
      have hm' : m = kabs κ := max_eq_left hk1
      have h5 : ‖boxSum (ell L i) κ‖ ≤ L / (2 * m) := by
        have h6 := norm_boxSum_mul_le (ell L i) κ
        have h7 := ee_sub_one_ge κ
        rw [← hm'] at h7
        have h8 := (mul_le_mul_of_nonneg_left h7 (norm_nonneg (boxSum (ell L i) κ))).trans h6
        rw [le_div_iff₀ (by positivity)]
        rw [mul_div_assoc', div_le_iff₀ hL] at h8
        linarith
      rw [fhat1_srcCoeff, fhat1_tent]
      have h9 : (ell L i : ℝ)⁻¹ ≤ 12 * 2 ^ i / L := by
        have := ell_ge (L := L) i
        rw [inv_le_comm₀ hℓ (by positivity), inv_div]
        exact this
      calc _ ≤ 10 * m / L * (12 * 2 ^ i / L * (L / (2 * m)) ^ 2) := by gcongr
        _ = _ := by
            field_simp
            norm_num
  have h5 : (900 : ℝ) * min ((m / 2 ^ i) ^ 2) ((2 ^ i / m) ^ 2) =
      min ((30 * (m / 2 ^ i)) ^ 2) ((30 * (2 ^ i / m)) ^ 2) := by
    rw [mul_min_of_nonneg _ _ (by norm_num), mul_pow, mul_pow]
    norm_num
  rw [h5]
  exact le_min (pow_le_pow_left₀ (norm_nonneg _) h2 2) (pow_le_pow_left₀ (norm_nonneg _) h4 2)

end MeissnerFlux.Barrier
