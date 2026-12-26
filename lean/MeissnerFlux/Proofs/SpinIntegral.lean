-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Spin
public import MeissnerFlux.Proofs.SpinSeries

/-!
# The integrals `I_2` and `I_3` (Appendix B)
-/

@[expose] public section

namespace MeissnerFlux

open MeasureTheory

/-- `γ(k)` for a wave vector with real coordinates. -/
noncomputable def gamR (d : ℕ) (k : Fin d → ℝ) : ℝ := (d : ℝ)⁻¹ * ∑ j, Real.cos (k j)

/-- The mean over the torus of a function of `γ(k)`. -/
noncomputable def torusMean (d : ℕ) (g : ℝ → ℝ) : ℝ :=
  ((2 * Real.pi) ^ d)⁻¹ * ∫ k in Set.pi Set.univ fun _ : Fin d => Set.Ioc (-Real.pi) Real.pi,
    g (gamR d k)

/-- The integrand of `I_d` as a function of `γ`. -/
noncomputable def xyWeight (t : ℝ) : ℝ := max t 0 * Real.sqrt ((1 + t) / (1 - t))

namespace SpinInt

open scoped ENNReal

/-- One period of the coordinates. -/
noncomputable abbrev box (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d => Set.Ioc (-Real.pi) Real.pi

theorem measurableSet_box (d : ℕ) : MeasurableSet (box d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem continuous_gamR (d : ℕ) : Continuous (gamR d) := by
  unfold gamR
  fun_prop

theorem abs_gamR_le {d : ℕ} (hd : 0 < d) (k : Fin d → ℝ) : |gamR d k| ≤ 1 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  unfold gamR
  rw [abs_mul, abs_of_pos (inv_pos.2 hd'), inv_mul_le_iff₀ hd', mul_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : Fin d, |Real.cos (k j)| ≤ ∑ _j : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _
    _ = d := by simp

/-! ### The integrand as a series -/

/-- The terms of the series of `F`. -/
noncomputable def term (n : ℕ) (t : ℝ) : ℝ :=
  cc n * (max t 0 ^ (2 * n + 1) + max t 0 ^ (2 * n + 2))

theorem term_nonneg (n : ℕ) (t : ℝ) : 0 ≤ term n t :=
  mul_nonneg (cc_pos n).le (add_nonneg (pow_nonneg (le_max_right _ _) _)
    (pow_nonneg (le_max_right _ _) _))

theorem continuous_term (n : ℕ) : Continuous (term n) := by
  unfold term
  fun_prop

/-- The series of `F` with values in `[0, ∞]`. -/
noncomputable def series (t : ℝ) : ℝ≥0∞ := ∑' n, ENNReal.ofReal (term n t)

theorem measurable_series : Measurable series := by
  unfold series
  exact Measurable.tsum fun n => (continuous_term n).measurable.ennreal_ofReal

theorem xyWeight_nonneg (t : ℝ) : 0 ≤ xyWeight t :=
  mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)

theorem measurable_xyWeight : Measurable xyWeight := by
  unfold xyWeight
  fun_prop

theorem ofReal_xyWeight_le {t : ℝ} (ht : t ≤ 1) : ENNReal.ofReal (xyWeight t) ≤ series t := by
  rcases le_or_gt t 0 with h0 | h0
  · have : xyWeight t = 0 := by simp [xyWeight, max_eq_right h0]
    rw [this, ENNReal.ofReal_zero]
    exact zero_le
  rcases ht.eq_or_lt with rfl | h1
  · have : xyWeight 1 = 0 := by simp [xyWeight]
    rw [this, ENNReal.ofReal_zero]
    exact zero_le
  have hsq0 : 0 ≤ t ^ 2 := sq_nonneg t
  have hsq1 : t ^ 2 < 1 := by nlinarith
  have hterm : ∀ n, term n t = (t + t ^ 2) * (cc n * (t ^ 2) ^ n) := by
    intro n
    unfold term
    rw [max_eq_left h0.le, ← pow_mul]
    ring
  have hsum : Summable fun n => term n t := by
    simp only [hterm]
    exact (summable_cc hsq0 hsq1).mul_left _
  have heq : xyWeight t = ∑' n, term n t := by
    simp only [hterm]
    rw [tsum_mul_left, tsum_cc hsq0 hsq1]
    unfold xyWeight
    rw [max_eq_left h0.le]
    have h2 : (1 + t) / (1 - t) = (1 + t) ^ 2 / (1 - t ^ 2) := by
      have h3 : 1 - t ≠ 0 := by linarith
      have h4 : 1 - t ^ 2 ≠ 0 := by nlinarith
      rw [div_eq_div_iff h3 h4]
      ring
    rw [h2, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by linarith)]
    ring
  rw [heq, ENNReal.ofReal_tsum_of_nonneg (fun n => term_nonneg n t) hsum]
  exact le_rfl

/-! ### The torus in two dimensions -/

theorem gamR_two (k : Fin 2 → ℝ) : gamR 2 k = (Real.cos (k 0) + Real.cos (k 1)) / 2 := by
  unfold gamR
  rw [Fin.sum_univ_two]
  push_cast
  ring

/-- Shift of a periodic function. -/
theorem integral_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) (a : ℝ) :
    ∫ x in (-Real.pi)..Real.pi, f (x + a) = ∫ x in (-Real.pi)..Real.pi, f x := by
  rw [intervalIntegral.integral_comp_add_right]
  have h := hf.intervalIntegral_add_eq (-Real.pi + a) (-Real.pi)
  rw [show -Real.pi + a + 2 * Real.pi = Real.pi + a by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  exact h

/-- The change of variables of Appendix B. -/
theorem integral_box_two {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ k in box 2, g (gamR 2 k) =
      ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi, g (Real.cos y * Real.cos (x / 2)) := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h1 : ∫ k in box 2, g (gamR 2 k) = ∫ p in Set.Ioc (-Real.pi) Real.pi ×ˢ
      Set.Ioc (-Real.pi) Real.pi, g ((Real.cos p.1 + Real.cos p.2) / 2) := by
    have h2 := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding
      (fun p : ℝ × ℝ => g ((Real.cos p.1 + Real.cos p.2) / 2))
      (Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi)
    rw [← h2]
    have h3 : box 2 = (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹'
        (Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi) := by
      ext k
      simp [box, Fin.forall_fin_two]
    rw [h3]
    refine setIntegral_congr_fun ((MeasurableEquiv.finTwoArrow (α := ℝ)).measurable
      (measurableSet_Ioc.prod measurableSet_Ioc)) fun k _ => ?_
    simp only [gamR_two]
    rfl
  have hint : ∀ F : ℝ × ℝ → ℝ, Continuous F → IntegrableOn F
      (Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi) (volume.prod volume) := by
    intro F hF
    refine (hF.continuousOn.integrableOn_compact ((isCompact_Icc (a := -Real.pi) (b := Real.pi)).prod
      (isCompact_Icc (a := -Real.pi) (b := Real.pi)))).mono_set ?_
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hswap : ∀ F : ℝ → ℝ → ℝ, Continuous (Function.uncurry F) →
      ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi, F x y =
        ∫ y in (-Real.pi)..Real.pi, ∫ x in (-Real.pi)..Real.pi, F x y := by
    intro F hF
    refine intervalIntegral_intervalIntegral_swap ?_
    rw [Set.uIoc_of_le hπ]
    exact hint _ hF
  have h4 : ∫ p in Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi,
      g ((Real.cos p.1 + Real.cos p.2) / 2) = ∫ x in (-Real.pi)..Real.pi,
        ∫ y in (-Real.pi)..Real.pi, g ((Real.cos x + Real.cos y) / 2) := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (hint _ (by fun_prop)),
      intervalIntegral.integral_of_le hπ]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    simp only [intervalIntegral.integral_of_le hπ]
  rw [h1, h4, hswap (fun x y => g ((Real.cos x + Real.cos y) / 2)) (by
    simp only [Function.uncurry_def]
    fun_prop)]
  have h5 : ∀ y : ℝ, ∫ x in (-Real.pi)..Real.pi, g ((Real.cos x + Real.cos y) / 2) =
      ∫ x in (-Real.pi)..Real.pi, g (Real.cos (y + x / 2) * Real.cos (x / 2)) := by
    intro y
    rw [← integral_shift (f := fun x => g ((Real.cos x + Real.cos y) / 2)) (fun x => by
      simp only [Real.cos_add_two_pi]) y]
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 1
    rw [Real.cos_add_cos, show (x + y + y) / 2 = y + x / 2 by ring,
      show (x + y - y) / 2 = x / 2 by ring]
    ring
  simp only [h5]
  rw [hswap (fun y x => g (Real.cos (y + x / 2) * Real.cos (x / 2))) (by
    simp only [Function.uncurry_def]
    fun_prop)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  exact integral_shift (f := fun y => g (Real.cos y * Real.cos (x / 2)))
    (fun y => by simp only [Real.cos_add_two_pi]) (x / 2)

/-- The integral of `(cos y)_+^m` over a period. -/
theorem integral_cos_pos (m : ℕ) (hm : m ≠ 0) :
    ∫ y in (-Real.pi)..Real.pi, max (Real.cos y) 0 ^ m = Real.pi * ww m := by
  have hπ := Real.pi_pos
  have hper : Function.Periodic (fun y => max (Real.sin y) 0 ^ m) (2 * Real.pi) := fun y => by
    simp only [Real.sin_add_two_pi]
  have h1 : ∫ y in (-Real.pi)..Real.pi, max (Real.cos y) 0 ^ m =
      ∫ y in (-Real.pi)..Real.pi, max (Real.sin y) 0 ^ m := by
    rw [← integral_shift hper (Real.pi / 2)]
    simp only [Real.sin_add_pi_div_two]
  have hc : Continuous fun y => max (Real.sin y) 0 ^ m := by fun_prop
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-Real.pi) 0)
    (hc.intervalIntegrable 0 Real.pi)]
  have h2 : ∫ y in (-Real.pi)..0, max (Real.sin y) 0 ^ m = 0 := by
    have h3 : ∫ y in (-Real.pi)..0, max (Real.sin y) 0 ^ m = ∫ _y in (-Real.pi)..0, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith)] at hy
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hy.2 hy.1
      simp only [max_eq_right this, zero_pow hm]
    rw [h3, intervalIntegral.integral_zero]
  have h4 : ∫ y in (0 : ℝ)..Real.pi, max (Real.sin y) 0 ^ m = ∫ y in (0 : ℝ)..Real.pi,
      Real.sin y ^ m := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hπ.le] at hy
    simp only [max_eq_left (Real.sin_nonneg_of_mem_Icc hy)]
  rw [h2, h4, zero_add, ww, mul_div_cancel₀ _ hπ.ne']

theorem integral_cos_half (m : ℕ) :
    ∫ x in (-Real.pi)..Real.pi, Real.cos (x / 2) ^ m = 2 * (Real.pi * ww m) := by
  rw [intervalIntegral.integral_comp_div (fun x => Real.cos x ^ m) two_ne_zero, smul_eq_mul]
  congr 1
  have h1 : ∀ x : ℝ, Real.cos x ^ m = Real.sin (x + Real.pi / 2) ^ m := fun x => by
    rw [Real.sin_add_pi_div_two]
  simp only [h1]
  rw [intervalIntegral.integral_comp_add_right (fun x => Real.sin x ^ m), ww,
    mul_div_cancel₀ _ Real.pi_pos.ne']
  congr 1 <;> ring

/-- The moments of `γ_+` on the torus in two dimensions. -/
theorem moment_two (m : ℕ) (hm : m ≠ 0) :
    ∫ k in box 2, max (gamR 2 k) 0 ^ m = (2 * Real.pi) ^ 2 * (ww m ^ 2 / 2) := by
  rw [integral_box_two (g := fun t => max t 0 ^ m) (by fun_prop)]
  have h1 : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi, ∫ y in (-Real.pi)..Real.pi,
      max (Real.cos y * Real.cos (x / 2)) 0 ^ m = Real.cos (x / 2) ^ m * (Real.pi * ww m) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
    have hc : 0 ≤ Real.cos (x / 2) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [hx.1]) (by linarith [hx.2])
    rw [← integral_cos_pos m hm, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    change max (Real.cos y * Real.cos (x / 2)) 0 ^ m =
      Real.cos (x / 2) ^ m * max (Real.cos y) 0 ^ m
    rw [← mul_pow, mul_comm (Real.cos (x / 2)), max_mul_of_nonneg _ _ hc, zero_mul]
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_mul_const, integral_cos_half]
  ring

theorem integrableOn_box {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : Continuous F) :
    IntegrableOn F (box d) := by
  refine (hF.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ : Fin d => isCompact_Icc (a := -Real.pi) (b := Real.pi))).mono_set ?_
  exact Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self

theorem lintegral_series_two :
    ∫⁻ k in box 2, series (gamR 2 k) ≤ ENNReal.ofReal ((2 * Real.pi) ^ 2 * (131 / 200)) := by
  unfold series
  have hmeas : ∀ n, AEMeasurable (fun k : Fin 2 → ℝ => ENNReal.ofReal (term n (gamR 2 k)))
      (volume.restrict (box 2)) := fun n =>
    ((continuous_term n).comp (continuous_gamR 2)).measurable.ennreal_ofReal.aemeasurable
  rw [lintegral_tsum hmeas]
  have h1 : ∀ n, ∫⁻ k in box 2, ENNReal.ofReal (term n (gamR 2 k)) =
      ENNReal.ofReal ((2 * Real.pi) ^ 2 / 2 *
        (cc n * (ww (2 * n + 1) ^ 2 + ww (2 * n + 2) ^ 2))) := by
    intro n
    have hc : ∀ m : ℕ, Continuous fun k : Fin 2 → ℝ => max (gamR 2 k) 0 ^ m := fun m => by
      have := continuous_gamR 2
      fun_prop
    have hi : Integrable (fun k : Fin 2 → ℝ => term n (gamR 2 k)) (volume.restrict (box 2)) :=
      integrableOn_box ((continuous_term n).comp (continuous_gamR 2))
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun k => term_nonneg n _)]
    congr 1
    unfold term
    rw [integral_const_mul, integral_add (integrableOn_box (hc _)) (integrableOn_box (hc _)),
      moment_two _ (by omega), moment_two _ (by omega)]
    ring
  simp only [h1]
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => by
    have := (cc_pos n).le
    positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum]
  have h2 := weight_sum N
  calc _ ≤ (2 * Real.pi) ^ 2 / 2 * (131 / 100) := by gcongr
    _ = _ := by ring

/-! ### Three dimensions -/

/-- `F` is convex. -/
theorem series_mean_le (a : Fin 3 → ℝ) :
    series ((3 : ℝ)⁻¹ * ∑ l, a l) ≤ ENNReal.ofReal (3 : ℝ)⁻¹ * ∑ l, series (a l) := by
  have hpow : ∀ m : ℕ, max ((3 : ℝ)⁻¹ * ∑ l, a l) 0 ^ m ≤ (3 : ℝ)⁻¹ * ∑ l, max (a l) 0 ^ m := by
    intro m
    have h1 := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ : Fin 3 => (3 : ℝ)⁻¹)
      (fun l => max (a l) 0) (fun _ _ => by positivity) (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        norm_num) (fun l _ => le_max_right _ _) m
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
    refine le_trans (pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ ?_) m) h1
    · gcongr
      exact le_max_left _ _
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => le_max_right _ _)
  have hterm : ∀ n, ENNReal.ofReal (term n ((3 : ℝ)⁻¹ * ∑ l, a l)) ≤
      ENNReal.ofReal (3 : ℝ)⁻¹ * ∑ l, ENNReal.ofReal (term n (a l)) := by
    intro n
    rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => term_nonneg n _,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold term
    have h1 := hpow (2 * n + 1)
    have h2 := hpow (2 * n + 2)
    calc _ ≤ cc n * ((3 : ℝ)⁻¹ * ∑ l, max (a l) 0 ^ (2 * n + 1) +
          (3 : ℝ)⁻¹ * ∑ l, max (a l) 0 ^ (2 * n + 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (cc_pos n).le
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        ring
  unfold series
  calc _ ≤ ∑' n, ENNReal.ofReal (3 : ℝ)⁻¹ * ∑ l, ENNReal.ofReal (term n (a l)) :=
        ENNReal.tsum_le_tsum hterm
    _ = _ := by
      rw [ENNReal.tsum_mul_left]
      congr 1
      simp only [Fin.sum_univ_three]
      rw [ENNReal.tsum_add, ENNReal.tsum_add]

theorem gamR_three (k : Fin 3 → ℝ) :
    gamR 3 k = (3 : ℝ)⁻¹ * ∑ l : Fin 3, gamR 2 (fun i => k (l.succAbove i)) := by
  have h : ∀ l : Fin 3, ∑ i : Fin 2, Real.cos (k (l.succAbove i)) =
      ∑ j, Real.cos (k j) - Real.cos (k l) := fun l => by
    rw [Fin.sum_univ_succAbove _ l]
    ring
  unfold gamR
  simp only [h]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem lintegral_box_three {g : (Fin 2 → ℝ) → ℝ≥0∞} (hg : Measurable g) (l : Fin 3) :
    ∫⁻ k in box 3, g (fun i => k (l.succAbove i)) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ k in box 2, g k := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) l).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) l).measurableEmbedding
    (fun p : ℝ × (Fin 2 → ℝ) => g p.2) (Set.Ioc (-Real.pi) Real.pi ×ˢ box 2)
  have h2 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) l) ⁻¹'
      (Set.Ioc (-Real.pi) Real.pi ×ˢ box 2) = box 3 := by
    ext k
    simp only [Set.mem_preimage, Set.mem_prod, box, Set.mem_univ_pi]
    exact (Fin.forall_iff_succAbove (P := fun j => k j ∈ Set.Ioc (-Real.pi) Real.pi) l).symm
  rw [h2] at h1
  refine h1.trans ?_
  have hm : AEMeasurable (fun p : ℝ × (Fin 2 → ℝ) => g p.2)
      ((volume.restrict (Set.Ioc (-Real.pi) Real.pi)).prod (volume.restrict (box 2))) :=
    (hg.comp measurable_snd).aemeasurable
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm]
  change ∫⁻ _x in Set.Ioc (-Real.pi) Real.pi, ∫⁻ y in box 2, g y = _
  rw [lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Ioc, mul_comm]
  congr 2
  ring

theorem lintegral_series_three :
    ∫⁻ k in box 3, series (gamR 3 k) ≤ ENNReal.ofReal ((2 * Real.pi) ^ 3 * (131 / 200)) := by
  have hm : Measurable fun k : Fin 2 → ℝ => series (gamR 2 k) :=
    measurable_series.comp (continuous_gamR 2).measurable
  have hml : ∀ l : Fin 3, Measurable fun k : Fin 3 → ℝ => series (gamR 2 fun i => k (l.succAbove i)) :=
    fun l => hm.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
  calc ∫⁻ k in box 3, series (gamR 3 k) ≤ ∫⁻ k in box 3, ENNReal.ofReal (3 : ℝ)⁻¹ *
        ∑ l : Fin 3, series (gamR 2 fun i => k (l.succAbove i)) := by
        refine lintegral_mono fun k => ?_
        rw [gamR_three]
        exact series_mean_le _
    _ = ENNReal.ofReal (3 : ℝ)⁻¹ * ∑ _l : Fin 3,
        ENNReal.ofReal (2 * Real.pi) * ∫⁻ k in box 2, series (gamR 2 k) := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun l _ => hml l),
        lintegral_finsetSum _ fun l _ => hml l]
      congr 1
      exact Finset.sum_congr rfl fun l _ => lintegral_box_three hm l
    _ ≤ ENNReal.ofReal (3 : ℝ)⁻¹ * ∑ _l : Fin 3,
        ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal ((2 * Real.pi) ^ 2 * (131 / 200)) := by
      gcongr
      exact lintegral_series_two
    _ = _ := by
      have hπ := Real.pi_pos
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by
        positivity, ← ENNReal.ofReal_mul (by positivity), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      congr 1
      push_cast
      ring

theorem lintegral_xyWeight {d : ℕ} (hd : d = 2 ∨ d = 3) :
    ∫⁻ k in box d, ENNReal.ofReal (xyWeight (gamR d k)) ≤
      ENNReal.ofReal ((2 * Real.pi) ^ d * (131 / 200)) := by
  have hd0 : 0 < d := by omega
  refine (lintegral_mono fun k => ofReal_xyWeight_le ((abs_le.1 (abs_gamR_le hd0 k)).2)).trans ?_
  rcases hd with rfl | rfl
  · exact lintegral_series_two
  · exact lintegral_series_three

end SpinInt

open SpinInt

theorem integrableOn_xyWeight {d : ℕ} (hd : d = 2 ∨ d = 3) :
    IntegrableOn (fun k => xyWeight (gamR d k))
      (Set.pi Set.univ fun _ : Fin d => Set.Ioc (-Real.pi) Real.pi) := by
  refine ⟨(measurable_xyWeight.comp (continuous_gamR d).measurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun k => xyWeight_nonneg _)]
  exact (lintegral_xyWeight hd).trans_lt ENNReal.ofReal_lt_top

/-- **Lemma B.1** without the comparison of the two integrals: `I_2 < 0.66` and `I_3 < 0.66`. -/
theorem torusMean_xyWeight_lt {d : ℕ} (hd : d = 2 ∨ d = 3) :
    torusMean d xyWeight < 0.66 := by
  have hπ := Real.pi_pos
  have h1 : ∫ k in box d, xyWeight (gamR d k) ≤ (2 * Real.pi) ^ d * (131 / 200) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun k => xyWeight_nonneg _)
      (measurable_xyWeight.comp (continuous_gamR d).measurable).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_xyWeight hd)
  unfold torusMean
  rw [inv_mul_lt_iff₀ (by positivity)]
  refine h1.trans_lt ?_
  gcongr
  norm_num

/-! ### The mean of a polynomial on a finite torus -/

namespace SpinInt

section Fourier

variable {d L : ℕ} [NeZero d] [NeZero L]

/-- The wave `e^{i m·k}`. -/
noncomputable def wv {d : ℕ} (m : Fin d → ℤ) (k : Fin d → ℝ) : ℂ :=
  ∏ j, Complex.exp (Complex.I * m j * k j)

theorem continuous_wv {d : ℕ} (m : Fin d → ℤ) : Continuous (wv m) := by
  unfold wv
  fun_prop

/-- The point of the box for a point of the finite torus, up to periods. -/
noncomputable def pt (k : Torus d L) : Fin d → ℝ := fun j => 2 * Real.pi / L * (k j).val

theorem sum_zmod (m : ℤ) (hm : |m| < L) :
    ∑ z : ZMod L, Complex.exp (Complex.I * m * ((2 * Real.pi / L * z.val : ℝ) : ℂ)) =
      if m = 0 then (L : ℂ) else 0 := by
  classical
  have h1 : ∀ z : ZMod L, Complex.exp (Complex.I * m * ((2 * Real.pi / L * z.val : ℝ) : ℂ)) =
      ZMod.stdAddChar (z * (m : ZMod L)) := by
    intro z
    have h2 : z * (m : ZMod L) = (((z.val : ℤ) * m : ℤ) : ZMod L) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [h2, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  simp only [h1]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar L), ZMod.card]
  have h3 : ((m : ZMod L) = 0) ↔ m = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun h => Int.eq_zero_of_abs_lt_dvd h hm, fun h => h ▸ dvd_zero _⟩
  by_cases h : m = 0
  · rw [if_pos h, if_pos (h3.2 h)]
  · rw [if_neg h, if_neg fun h4 => h (h3.1 h4)]
    simp

theorem integral_period (m : ℤ) :
    ∫ x in Set.Ioc (-Real.pi) Real.pi, Complex.exp (Complex.I * m * (x : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← intervalIntegral.integral_of_le hπ]
  by_cases h : m = 0
  · subst h
    simp
    ring
  · rw [if_neg h]
    have hc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 h)
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (Complex.I * m * (Real.pi : ℝ)) =
        Complex.exp (Complex.I * m * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨m, ?_⟩
      push_cast
      ring
    rw [h1, sub_self, zero_div]

theorem sum_wv (m : Fin d → ℤ) (hm : ∀ j, |m j| < L) :
    ((L : ℂ) ^ d)⁻¹ * ∑ k : Torus d L, wv m (pt k) = ∏ j, if m j = 0 then (1 : ℂ) else 0 := by
  classical
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have h1 : ∑ k : Torus d L, wv m (pt k) = ∏ j, ∑ z : ZMod L,
      Complex.exp (Complex.I * m j * ((2 * Real.pi / L * z.val : ℝ) : ℂ)) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rfl
  rw [h1, Finset.prod_congr rfl fun j _ => sum_zmod (m j) (hm j)]
  have h2 : ∀ j : Fin d, (if m j = 0 then (L : ℂ) else 0) = L * if m j = 0 then (1 : ℂ) else 0 := by
    intro j
    split_ifs <;> simp
  simp only [h2]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero d hL), one_mul]

theorem integral_wv (m : Fin d → ℤ) :
    (((2 * Real.pi : ℝ) : ℂ) ^ d)⁻¹ * ∫ k in box d, wv m k =
      ∏ j, if m j = 0 then (1 : ℂ) else 0 := by
  have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_pos two_pos Real.pi_pos).ne'
  have h1 : ∫ k in box d, wv m k = ∏ j, ∫ x in Set.Ioc (-Real.pi) Real.pi,
      Complex.exp (Complex.I * m j * (x : ℂ)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod (μ := fun _ : Fin d =>
      volume.restrict (Set.Ioc (-Real.pi) Real.pi))
      (fun (j : Fin d) (x : ℝ) => Complex.exp (Complex.I * m j * (x : ℂ)))
  rw [h1, Finset.prod_congr rfl fun j _ => integral_period (m j)]
  have h2 : ∀ j : Fin d, (if m j = 0 then (2 * Real.pi : ℂ) else 0) =
      ((2 * Real.pi : ℝ) : ℂ) * if m j = 0 then (1 : ℂ) else 0 := by
    intro j
    split_ifs <;> simp
  simp only [h2]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero d hπ), one_mul]

/-- Multiplication with `γ` moves the wave vector by one unit. -/
theorem wv_mul_gamR (m : Fin d → ℤ) (k : Fin d → ℝ) : wv m k * (gamR d k : ℂ) =
    (2 * (d : ℂ))⁻¹ * ∑ j, (wv (Function.update m j (m j + 1)) k +
      wv (Function.update m j (m j - 1)) k) := by
  have hup : ∀ (j : Fin d) (a : ℤ), wv (Function.update m j (m j + a)) k =
      wv m k * Complex.exp (Complex.I * a * k j) := by
    intro j a
    unfold wv
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i => Complex.exp (Complex.I * m i * k i))
        (Finset.mem_univ j)]
    have h1 : ∏ i ∈ Finset.univ.erase j, Complex.exp (Complex.I *
        (Function.update m j (m j + a) i : ℤ) * k i) =
          ∏ i ∈ Finset.univ.erase j, Complex.exp (Complex.I * m i * k i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have h2 : Complex.exp (Complex.I * ((m j + a : ℤ) : ℂ) * k j) =
        Complex.exp (Complex.I * m j * k j) * Complex.exp (Complex.I * a * k j) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, Function.update_self, h2]
    ring
  have h2 : ∀ j : Fin d, wv (Function.update m j (m j + 1)) k +
      wv (Function.update m j (m j - 1)) k = wv m k * (2 * Complex.cos (k j)) := by
    intro j
    rw [hup j 1, sub_eq_add_neg, hup j (-1), ← mul_add, Complex.two_cos]
    congr 2
    · congr 1
      push_cast
      ring
    · congr 1
      push_cast
      ring
  simp only [h2]
  rw [← Finset.mul_sum, ← Finset.mul_sum, gamR]
  push_cast
  rw [mul_inv]
  ring

theorem integrableOn_box' {F : (Fin d → ℝ) → ℂ} (hF : Continuous F) : IntegrableOn F (box d) := by
  refine (hF.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ : Fin d => isCompact_Icc (a := -Real.pi) (b := Real.pi))).mono_set ?_
  exact Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self

/-- The two means agree on waves times powers of `γ`. -/
theorem mean_wv_pow (n : ℕ) : ∀ m : Fin d → ℤ, (∀ j, |m j| + n < L) →
    ((L : ℂ) ^ d)⁻¹ * ∑ k : Torus d L, wv m (pt k) * (gamR d (pt k) : ℂ) ^ n =
      (((2 * Real.pi : ℝ) : ℂ) ^ d)⁻¹ * ∫ k in box d, wv m k * (gamR d k : ℂ) ^ n := by
  induction n with
  | zero =>
    intro m hm
    simp only [pow_zero, mul_one]
    rw [sum_wv m fun j => by simpa using hm j, integral_wv]
  | succ n ih =>
    intro m hm
    have hstep : ∀ k : Fin d → ℝ, wv m k * (gamR d k : ℂ) ^ (n + 1) = (2 * (d : ℂ))⁻¹ *
        ∑ j, (wv (Function.update m j (m j + 1)) k * (gamR d k : ℂ) ^ n +
          wv (Function.update m j (m j - 1)) k * (gamR d k : ℂ) ^ n) := by
      intro k
      rw [pow_succ', ← mul_assoc, wv_mul_gamR, mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => add_mul _ _ _
    have hb : ∀ (j : Fin d) (a : ℤ), |a| = 1 → ∀ i, |Function.update m j (m j + a) i| + n < L := by
      intro j a ha i
      have h1 := hm i
      push_cast at h1
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        have := abs_add_le (m i) a
        omega
      · rw [Function.update_of_ne hij]
        omega
    have hp : ∀ j : Fin d, ∀ i, |Function.update m j (m j + 1) i| + n < L := fun j => hb j 1 (by simp)
    have hq : ∀ j : Fin d, ∀ i, |Function.update m j (m j - 1) i| + n < L := fun j => by
      have := hb j (-1) (by simp)
      simpa [sub_eq_add_neg] using this
    have hc : ∀ m' : Fin d → ℤ, Continuous fun k => wv m' k * (gamR d k : ℂ) ^ n := fun m' => by
      have h1 := continuous_wv m'
      have h2 := continuous_gamR d
      fun_prop
    have hi : ∀ j : Fin d, Integrable (fun k => wv (Function.update m j (m j + 1)) k *
        (gamR d k : ℂ) ^ n + wv (Function.update m j (m j - 1)) k * (gamR d k : ℂ) ^ n)
        (volume.restrict (box d)) := fun j => integrableOn_box' ((hc _).add (hc _))
    simp only [hstep]
    rw [← Finset.mul_sum, Finset.sum_comm, integral_const_mul,
      integral_finsetSum _ fun j _ => hi j]
    rw [mul_left_comm, mul_left_comm (((2 * Real.pi : ℝ) : ℂ) ^ d)⁻¹]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_add_distrib, mul_add, ih _ (hp j), ih _ (hq j),
      integral_add (integrableOn_box' (hc _)) (integrableOn_box' (hc _)), mul_add]

theorem mean_pow (n : ℕ) (hn : n < L) :
    ((L : ℝ) ^ d)⁻¹ * ∑ k : Torus d L, gam k ^ n =
      ((2 * Real.pi) ^ d)⁻¹ * ∫ k in box d, gamR d k ^ n := by
  have h := mean_wv_pow (d := d) (L := L) n (fun _ => 0) (by simpa using hn)
  have h1 : ∀ k : Fin d → ℝ, wv (fun _ : Fin d => (0 : ℤ)) k = 1 := fun k => by simp [wv]
  simp only [h1, one_mul] at h
  have h2 : ∫ k in box d, ((gamR d k : ℂ)) ^ n = ((∫ k in box d, gamR d k ^ n : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_pow]
  rw [h2] at h
  have h3 : ∀ k : Torus d L, gamR d (pt k) = gam k := fun k => rfl
  simp only [h3] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  push_cast at h ⊢
  exact h

end Fourier

end SpinInt

/-- On a finite torus with more points in each direction than the degree, the mean of a polynomial
in `γ` over the wave vectors is the mean over the torus. -/
theorem mean_polynomial_gam {d L : ℕ} [NeZero d] [NeZero L] (P : Polynomial ℝ)
    (hP : P.natDegree < L) :
    ((L : ℝ) ^ d)⁻¹ * ∑ k : Torus d L, P.eval (gam k) = torusMean d fun t => P.eval t := by
  classical
  unfold torusMean
  have h1 : ∀ t : ℝ, P.eval t = ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n * t ^ n :=
    fun t => Polynomial.eval_eq_sum_range t
  have hc : ∀ n : ℕ, Continuous fun k : Fin d → ℝ => gamR d k ^ n := fun n =>
    (continuous_gamR d).pow n
  simp only [h1]
  rw [Finset.sum_comm, integral_finsetSum _ fun n _ => (integrableOn_box (hc n)).const_mul _,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n < L := lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)) hP
  rw [← Finset.mul_sum, integral_const_mul, mul_left_comm, mean_pow n hn', mul_left_comm]

end MeissnerFlux
