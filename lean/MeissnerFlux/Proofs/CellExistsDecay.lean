-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.CellExistsRing

/-!
# Decay of `e^{-τ h}` on states with an odd number of electrons, and integrals
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open MeasureTheory

namespace CellRing

section Dot

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix element as a continuous linear functional of the matrix. -/
noncomputable def dotL (r s : n → ℂ) : Matrix n n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun X => star r ⬝ᵥ (X *ᵥ s)
    map_add' := fun X Y => by rw [Matrix.add_mulVec, dotProduct_add]
    map_smul' := fun z X => by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }

theorem dotL_apply (r s : n → ℂ) (X : Matrix n n ℂ) : dotL r s X = star r ⬝ᵥ (X *ᵥ s) := rfl

theorem norm_toLp_of_unit {r : n → ℂ} (hr : star r ⬝ᵥ r = 1) : ‖WithLp.toLp 2 r‖ = 1 := by
  have h1 : ∑ i, ‖r i‖ ^ 2 = 1 := by
    rw [star_dot_self] at hr
    exact_mod_cast hr
  rw [EuclideanSpace.norm_eq]
  simp only [h1, Real.sqrt_one]

/-- A matrix element between unit vectors is at most the norm. -/
theorem norm_dot_le {r s : n → ℂ} (hr : star r ⬝ᵥ r = 1) (hs : star s ⬝ᵥ s = 1)
    (A : Matrix n n ℂ) : ‖star r ⬝ᵥ (A *ᵥ s)‖ ≤ ‖A‖ := by
  have h1 : star r ⬝ᵥ (A *ᵥ s) =
      inner ℂ (WithLp.toLp 2 r : EuclideanSpace ℂ n) (WithLp.toLp 2 (A *ᵥ s)) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [h1]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_toLp_of_unit hr, one_mul]
  have h2 := Matrix.l2_opNorm_mulVec A s
  rwa [norm_toLp_of_unit hs, mul_one] at h2

/-- The real part of a continuous function is continuous. It is stated for an arbitrary `f`, so that
Lean's kernel does not evaluate a matrix element when it compares two functions. -/
theorem continuous_re_of {f : ℝ → ℂ} (hf : Continuous f) : Continuous fun τ => (f τ).re :=
  Complex.continuous_re.comp hf

/-- A continuous function with an exponential bound is integrable. -/
theorem integrableOn_of_exp_bound {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) {K c : ℝ} (hc : 0 < c)
    (hb : ∀ τ, 0 < τ → ‖f τ‖ ≤ K * Real.exp (-(c * τ))) : IntegrableOn f (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun τ : ℝ => K * Real.exp (-(c * τ))) (Set.Ioi 0) := by
    have h2 := (exp_neg_integrableOn_Ioi 0 hc).const_mul K
    have h3 : (fun τ : ℝ => K * Real.exp (-(c * τ))) = fun τ : ℝ => K * Real.exp (-c * τ) := by
      funext τ
      rw [neg_mul]
    rw [h3]
    exact h2
  refine Integrable.mono' h1 hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  exact hb τ hτ

end Dot

section Odd

variable {M : Type*} [Fintype M] [LinearOrder M]

/-- The projection onto the states with an odd number of particles. -/
noncomputable def po (M : Type*) [Fintype M] [LinearOrder M] : Op M := (1 / 2 : ℝ) • (1 - parity M)

theorem po_isHermitian : (po M).IsHermitian := by
  rw [Matrix.IsHermitian, po, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    parity_isHermitian, Matrix.conjTranspose_one, star_trivial]

theorem po_mul_po : po M * po M = po M := by
  rw [po, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
    parity_mul_parity, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  module

theorem po_mulVec_even {x : Finset M → ℂ} (hx : parity M *ᵥ x = x) : po M *ᵥ x = 0 := by
  rw [po, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hx, sub_self, smul_zero]

theorem po_mulVec_odd {x : Finset M → ℂ} (hx : parity M *ᵥ x = -x) : po M *ᵥ x = x := by
  rw [po, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hx]
  module

theorem po_comm {h : Op M} (hh : parity M * h = h * parity M) : Commute (po M) h := by
  unfold po
  refine Commute.smul_left ?_ _
  exact (Commute.one_left h).sub_left hh

/-- On the states with an odd number of particles an operator with a gap above even states is
bounded below. -/
theorem odd_gap {h G : Op M} (hh : parity M * h = h * parity M) (hG : po M * G = 0) {g e : ℝ}
    (hgap : g • (1 - G) - e • (1 : Op M) ≤ h) : (g - e) • po M ≤ h * po M := by
  have h1 := star_left_conjugate_le_conjugate hgap (po M)
  have hs : star (po M) = po M := po_isHermitian
  have h2 : star (po M) * h * po M = h * po M := by
    rw [hs, (po_comm hh).eq, Matrix.mul_assoc, po_mul_po]
  have h3 : star (po M) * (g • (1 - G) - e • (1 : Op M)) * po M = (g - e) • po M := by
    rw [hs, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_sub, hG, sub_zero,
      Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, po_mul_po, sub_smul]
  rwa [h2, h3] at h1

/-- The decay of the matrix elements between two odd operators. -/
theorem norm_odd_elt_le {h X Y : Op M} (hherm : h.IsHermitian)
    (hh : parity M * h = h * parity M) {c : ℝ} (hc : c • po M ≤ h * po M) (hY : IsOddOp Y)
    {r s : Finset M → ℂ} (hr : star r ⬝ᵥ r = 1) (hs : star s ⬝ᵥ s = 1)
    (hse : parity M *ᵥ s = s) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖star r ⬝ᵥ ((X * ht h τ * Y) *ᵥ s)‖ ≤ ‖X‖ * ‖Y‖ * Real.exp (-(c * τ)) := by
  have hYs : po M *ᵥ (Y *ᵥ s) = Y *ᵥ s := by
    refine po_mulVec_odd ?_
    rw [Matrix.mulVec_mulVec, parity_mul_of_odd hY, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      hse]
  have h1 : (X * ht h τ * Y) *ᵥ s = (X * (ht h τ * po M) * Y) *ᵥ s := by
    simp only [← Matrix.mulVec_mulVec]
    rw [hYs]
  rw [h1]
  refine (norm_dot_le hr hs _).trans ?_
  have h2 := norm_ht_mul_le hherm po_isHermitian po_mul_po (po_comm hh) hc hτ
  calc ‖X * (ht h τ * po M) * Y‖ ≤ ‖X‖ * ‖ht h τ * po M‖ * ‖Y‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖X‖ * Real.exp (-(c * τ)) * ‖Y‖ := by gcongr
    _ = _ := by ring

end Odd

section Ring

variable {ν : ℝ} (R : RingData ν)

theorem rh_parity : parity RMode * rh R = rh R * parity RMode :=
  parity_comm_of_num (rh_comm_num R)

theorem po_rp : po RMode * rp R = 0 := by
  rw [rp, Matrix.mul_add, mul_proj1 _ _ (po_mulVec_even (ph_even R _)),
    mul_proj1 _ _ (po_mulVec_even (ph_even R _)), add_zero]

theorem rh_odd_gap : R.g₀ • po RMode ≤ rh R * po RMode := by
  have h := odd_gap (g := R.g₀) (e := 0) (rh_parity R) (po_rp R)
    (by rw [zero_smul, sub_zero]; exact rh_gap R)
  rwa [sub_zero] at h

theorem mx_bound (j k : RMode) (b c r s : Bool) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖mx R τ j k b c r s‖ ≤ ‖lx j b‖ * ‖lx k c‖ * Real.exp (-(R.g₀ * τ)) :=
  norm_odd_elt_le (rh_isHermitian R) (rh_parity R) (rh_odd_gap R) (lx_odd k c) (ph_unit R r)
    (ph_unit R s) (ph_even R s) hτ

theorem continuous_mx (j k : RMode) (b c r s : Bool) :
    Continuous fun τ => mx R τ j k b c r s := by
  have h : Continuous fun τ => lx j b * ht (rh R) τ * lx k c :=
    (continuous_const.mul (continuous_ht _)).mul continuous_const
  exact (dotL (ph R r) (ph R s)).continuous.comp h

theorem integrableOn_mx_mul (j k j' k' : RMode) (b c r s b' c' r' s' : Bool) :
    IntegrableOn (fun τ => (mx R τ j k b c r s).re * (mx R τ j' k' b' c' r' s').re)
      (Set.Ioi 0) := by
  have hcont : Continuous fun τ => (mx R τ j k b c r s).re * (mx R τ j' k' b' c' r' s').re :=
    (continuous_re_of (continuous_mx R j k b c r s)).mul
      (continuous_re_of (continuous_mx R j' k' b' c' r' s'))
  refine integrableOn_of_exp_bound hcont (K := ‖lx j b‖ * ‖lx k c‖ * (‖lx j' b'‖ * ‖lx k' c'‖))
    R.g₀_pos fun τ hτ => ?_
  have h1 := (Complex.abs_re_le_norm _).trans (mx_bound R j k b c r s hτ.le)
  have h2 := (Complex.abs_re_le_norm _).trans (mx_bound R j' k' b' c' r' s' hτ.le)
  have he : Real.exp (-(R.g₀ * τ)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg R.g₀_pos.le hτ.le
  have h3 : ‖lx j' b'‖ * ‖lx k' c'‖ * Real.exp (-(R.g₀ * τ)) ≤ ‖lx j' b'‖ * ‖lx k' c'‖ :=
    mul_le_of_le_one_right (by positivity) he
  rw [Real.norm_eq_abs, abs_mul]
  calc |(mx R τ j k b c r s).re| * |(mx R τ j' k' b' c' r' s').re|
      ≤ (‖lx j b‖ * ‖lx k c‖ * Real.exp (-(R.g₀ * τ))) * (‖lx j' b'‖ * ‖lx k' c'‖) :=
        mul_le_mul h1 (h2.trans h3) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem integrableOn_dI (r s : Bool) : IntegrableOn (dI R r s) (Set.Ioi 0) := by
  unfold dI
  refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => ?_
  exact (integrableOn_mx_mul R _ _ _ _ _ _ _ _ _ _ _ _).add
    (integrableOn_mx_mul R _ _ _ _ _ _ _ _ _ _ _ _)

theorem integrableOn_uI : IntegrableOn (uI R) (Set.Ioi 0) := by
  unfold uI
  refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => ?_
  simp only [pow_two]
  exact integrableOn_mx_mul R _ _ _ _ _ _ _ _ _ _ _ _

theorem continuous_uI : Continuous (uI R) := by
  unfold uI
  refine continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun j _ => ?_
  exact (continuous_re_of (continuous_mx R _ _ _ _ _ _)).pow 2

/-- A continuous function that is not negative, integrable, and positive at zero has a positive
integral. -/
theorem integral_pos_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ τ, 0 ≤ f τ)
    (hint : IntegrableOn f (Set.Ioi 0)) (h0 : 0 < f 0) : 0 < ∫ τ in Set.Ioi (0 : ℝ), f τ := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hnn) hint]
  have hev : ∀ᶠ τ in nhds (0 : ℝ), 0 < f τ := hf.continuousAt.eventually (lt_mem_nhds h0)
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hsub : Set.Ioo 0 e ⊆ Function.support f ∩ Set.Ioi 0 := by
    intro τ hτ
    refine ⟨(hball ?_).ne', hτ.1⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]
    exact hτ.2
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.2 he

/-- The coupling `u` of a ring is positive. -/
theorem ring_u_pos : 0 < ∫ τ in Set.Ioi (0 : ℝ), uI R τ := by
  refine integral_pos_of_continuous (continuous_uI R)
    (fun τ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (integrableOn_uI R) ?_
  -- at least one amplitude is not zero
  by_contra hle
  have hnn : ∀ k : RMode, 0 ≤ ∑ j : RMode, (mx R 0 j k false false true false).re ^ 2 :=
    fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hzero : uI R 0 = 0 :=
    le_antisymm (not_lt.1 hle) (Finset.sum_nonneg fun k _ => hnn k)
  have hall : ∀ j k : RMode, mx R 0 j k false false true false = 0 := by
    intro j k
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn k).1 hzero k (Finset.mem_univ k)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h1 j
      (Finset.mem_univ j)
    rw [mx_real, pow_eq_zero_iff two_ne_zero |>.1 h2, Complex.ofReal_zero]
  refine R.pair_ne_zero ?_
  have h3 : ∀ j k : RMode, star (ph R true) ⬝ᵥ ((ann j * ann k) *ᵥ ph R false) = 0 := by
    intro j k
    have h4 := hall j k
    unfold mx me lx at h4
    simpa [ht_zero] using h4
  rw [matElt_eq, cellPair]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have h5 := h3 ⟨0, i, Spin.up⟩ ⟨0, j, Spin.down⟩
  have h6 : star (cv R.p) ⬝ᵥ ((ann (⟨0, i, Spin.up⟩ : RMode) * ann ⟨0, j, Spin.down⟩) *ᵥ
      cv R.o) = 0 := h5
  rw [h6, smul_zero]

end Ring

end CellRing

end MeissnerFlux
