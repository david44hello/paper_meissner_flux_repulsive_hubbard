-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SpinIntegral
public import MeissnerFlux.Proofs.SpinOrderBound

/-!
# The choice of the polynomials in the infrared bound
-/

@[expose] public section

namespace MeissnerFlux.SpinOrder

open MeasureTheory

set_option linter.unusedSectionVars false

/-! ### The limiting functions -/

/-- `γ₊` with a cutoff near `γ = 1`. -/
noncomputable def cutF (κ t : ℝ) : ℝ := max t 0 * min 1 (max 0 (2 / κ * (1 - κ / 2 - t)))

/-- `1 - γ`, away from zero. -/
noncomputable def cutU (κ t : ℝ) : ℝ := max (1 - t) (κ / 4)

/-- The limit of the measured functions. -/
noncomputable def profP (κ t : ℝ) : ℝ := √(cutF κ t / √(cutU κ t * (1 + max t 0)))

/-- The limit of the sources. -/
noncomputable def profR (κ t : ℝ) : ℝ := √((1 + max t 0) / cutU κ t) * profP κ t

/-- The limit of both weights. -/
noncomputable def profW (κ t : ℝ) : ℝ := (1 + max t 0) * profP κ t ^ 2

section Profile

variable {κ : ℝ} (hκ : 0 < κ)

include hκ

theorem cutU_pos (t : ℝ) : 0 < cutU κ t := lt_of_lt_of_le (by linarith) (le_max_right _ _)

theorem one_add_max_pos (t : ℝ) : 0 < 1 + max t 0 := by
  have := le_max_right t 0
  linarith

theorem cutF_nonneg (t : ℝ) : 0 ≤ cutF κ t :=
  mul_nonneg (le_max_right _ _) (le_min zero_le_one (le_max_left _ _))

theorem cutF_le (t : ℝ) : cutF κ t ≤ max t 0 := by
  have h := mul_le_mul_of_nonneg_left (min_le_left 1 (max 0 (2 / κ * (1 - κ / 2 - t))))
    (le_max_right t 0)
  rwa [mul_one] at h

theorem le_cutF {t : ℝ} (ht : t ≤ 1 - κ) : t ≤ cutF κ t := by
  have h : 1 ≤ 2 / κ * (1 - κ / 2 - t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
    linarith
  rw [cutF, min_eq_left (h.trans (le_max_right _ _)), mul_one]
  exact le_max_left _ _

theorem cutF_ne_zero {t : ℝ} (ht : cutF κ t ≠ 0) :
    0 < t ∧ t < 1 ∧ cutU κ t = 1 - t ∧ max t 0 = t := by
  have h1 : 0 < t := by
    by_contra h
    exact ht (by rw [cutF, max_eq_right (not_lt.1 h), zero_mul])
  have h2 : t < 1 - κ / 2 := by
    by_contra h
    apply ht
    have h3 : 2 / κ * (1 - κ / 2 - t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [not_lt.1 h])
    rw [cutF, max_eq_left h3, min_eq_right zero_le_one, mul_zero]
  exact ⟨h1, by linarith, max_eq_left (by linarith), max_eq_left h1.le⟩

theorem continuous_cutF : Continuous (cutF κ) := by
  unfold cutF
  fun_prop

theorem continuous_cutU : Continuous (cutU κ) := by
  unfold cutU
  fun_prop

theorem continuous_profP : Continuous (profP κ) := by
  have h1 := continuous_cutF hκ
  have h2 := continuous_cutU hκ
  unfold profP
  refine Real.continuous_sqrt.comp (h1.div (Real.continuous_sqrt.comp
    (h2.mul (continuous_const.add (continuous_id.max continuous_const)))) fun t => ?_)
  exact (Real.sqrt_pos.2 (mul_pos (cutU_pos hκ t) (one_add_max_pos hκ t))).ne'

theorem continuous_profR : Continuous (profR κ) := by
  have h2 := continuous_cutU hκ
  unfold profR
  refine (Real.continuous_sqrt.comp ((continuous_const.add (continuous_id.max continuous_const)).div
    h2 fun t => (cutU_pos hκ t).ne')).mul (continuous_profP hκ)

theorem continuous_profW : Continuous (profW κ) :=
  (continuous_const.add (continuous_id.max continuous_const)).mul ((continuous_profP hκ).pow 2)

theorem profP_sq (t : ℝ) : profP κ t ^ 2 = cutF κ t / √(cutU κ t * (1 + max t 0)) :=
  Real.sq_sqrt (div_nonneg (cutF_nonneg hκ t) (Real.sqrt_nonneg _))

theorem profP_eq_zero {t : ℝ} (ht : cutF κ t = 0) : profP κ t = 0 := by
  rw [profP, ht, zero_div, Real.sqrt_zero]

theorem profile_product (t : ℝ) : (1 - t) * (profP κ t * profR κ t) = cutF κ t := by
  by_cases ht : cutF κ t = 0
  · rw [profP_eq_zero hκ ht, zero_mul, mul_zero, ht]
  · obtain ⟨h0, h1, hu, hm⟩ := cutF_ne_zero hκ ht
    have e1 : 0 < 1 - t := by linarith
    have e2 : 0 < 1 + t := by linarith
    have h2 : profP κ t * profR κ t = √((1 + max t 0) / cutU κ t) * profP κ t ^ 2 := by
      rw [profR]
      ring
    rw [h2, profP_sq hκ, hu, hm, Real.sqrt_div e2.le, Real.sqrt_mul e1.le]
    have e3 := Real.sqrt_pos.2 e1
    have e4 := Real.sqrt_pos.2 e2
    have e5 := Real.mul_self_sqrt e1.le
    field_simp
    nlinarith [e5]

theorem profile_source (t : ℝ) : (1 - t) * profR κ t ^ 2 = profW κ t := by
  by_cases ht : cutF κ t = 0
  · rw [profW, profR, profP_eq_zero hκ ht]
    ring
  · obtain ⟨h0, h1, hu, hm⟩ := cutF_ne_zero hκ ht
    have e1 : 0 < 1 - t := by linarith
    have e2 : 0 < 1 + t := by linarith
    rw [profW, profR, mul_pow, Real.sq_sqrt (div_nonneg (one_add_max_pos hκ t).le (cutU_pos hκ t).le),
      hu, hm]
    field_simp

theorem profW_le (t : ℝ) : profW κ t ≤ xyWeight t := by
  by_cases ht : cutF κ t = 0
  · rw [profW, profP_eq_zero hκ ht, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)
  · obtain ⟨h0, h1, hu, hm⟩ := cutF_ne_zero hκ ht
    have e1 : 0 < 1 - t := by linarith
    have e2 : 0 < 1 + t := by linarith
    have e3 := Real.sqrt_pos.2 e1
    have e4 := Real.sqrt_pos.2 e2
    have e5 := Real.mul_self_sqrt e2.le
    have h2 : profW κ t = cutF κ t * √((1 + t) / (1 - t)) := by
      rw [profW, profP_sq hκ, hu, hm, Real.sqrt_div e2.le, Real.sqrt_mul e1.le]
      field_simp
      nlinarith [e5]
    rw [h2, xyWeight]
    exact mul_le_mul_of_nonneg_right (cutF_le hκ t) (Real.sqrt_nonneg _)

theorem profile_energy {t a a' A : ℝ} (ha : a ≤ A) (ha' : a' ≤ A) :
    profP κ t ^ 2 * (a + a' * t) ≤ A * profW κ t := by
  by_cases ht : cutF κ t = 0
  · rw [profW, profP_eq_zero hκ ht]
    apply le_of_eq
    ring
  · obtain ⟨h0, h1, hu, hm⟩ := cutF_ne_zero hκ ht
    rw [profW, hm]
    have h2 : a + a' * t ≤ A * (1 + t) := by
      have := mul_le_mul_of_nonneg_right ha' h0.le
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (profP κ t))
    linarith

/-- The polynomials that are used in the infrared bound. -/
theorem exists_profile {δ : ℝ} (hδ : 0 < δ) : ∃ P R Q : Polynomial ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    t - (if 1 - κ < t then 1 else 0) - δ ≤ (1 - t) * (P.eval t * R.eval t) ∧
    (1 - t) * (R.eval t * R.eval t) ≤ Q.eval t + δ ∧
    Q.eval t ≤ xyWeight t + δ ∧
    ∀ a a' A : ℝ, |a| ≤ 1 → |a'| ≤ 1 → 0 ≤ A → a ≤ A → a' ≤ A →
      P.eval t * P.eval t * (a + a' * t) ≤ A * Q.eval t + δ := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-1 : ℝ) 1)
    (continuous_profP hκ).continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-1 : ℝ) 1)
    (continuous_profR hκ).continuousOn
  obtain ⟨M, hM0, hMP, hMR⟩ : ∃ M : ℝ, 0 ≤ M ∧ (∀ t ∈ Set.Icc (-1 : ℝ) 1, |profP κ t| ≤ M) ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, |profR κ t| ≤ M :=
    ⟨max 0 (max M₁ M₂), le_max_left _ _,
      fun t ht => (hM₁ t ht).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun t ht => (hM₂ t ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨e, he0, he1, heδ⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ 2 * (e * (2 * M + 1)) ≤ δ := by
    refine ⟨min 1 (δ / (2 * (2 * M + 1))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have h := mul_le_mul_of_nonneg_right (min_le_right 1 (δ / (2 * (2 * M + 1))))
      (show 0 ≤ 2 * (2 * M + 1) by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h
    linarith
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (profP κ)
    (continuous_profP hκ).continuousOn e he0
  obtain ⟨R, hR⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (profR κ)
    (continuous_profR hκ).continuousOn e he0
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun t => profW κ t + δ / 2)
    ((continuous_profW hκ).add continuous_const).continuousOn (δ / 2) (by linarith)
  refine ⟨P, R, Q, fun t ht => ?_⟩
  have hP1 := (hP t ht).le
  have hR1 := (hR t ht).le
  have hQ1 := abs_le.1 (hQ t ht).le
  have hP2 := hMP t ht
  have hR2 := hMR t ht
  have ht0 : 0 ≤ 1 - t := by linarith [ht.2]
  have ht2 : 1 - t ≤ 2 := by linarith [ht.1]
  -- products of two functions that are close to their limits
  have key : ∀ x y x₀ y₀ : ℝ, |x - x₀| ≤ e → |y - y₀| ≤ e → |x₀| ≤ M → |y₀| ≤ M →
      |x * y - x₀ * y₀| ≤ e * (2 * M + 1) := by
    intro x y x₀ y₀ hx hy hx₀ hy₀
    have h1 : x * y - x₀ * y₀ = (x - x₀) * (y - y₀) + (x - x₀) * y₀ + x₀ * (y - y₀) := by ring
    rw [h1]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have h2 : |x - x₀| * |y - y₀| ≤ e * 1 :=
      mul_le_mul hx (hy.trans he1) (abs_nonneg _) he0.le
    have h3 : |x - x₀| * |y₀| ≤ e * M := mul_le_mul hx hy₀ (abs_nonneg _) he0.le
    have h4 : |x₀| * |y - y₀| ≤ M * e := mul_le_mul hx₀ hy (abs_nonneg _) hM0
    linarith
  have hPR := key _ _ _ _ hP1 hR1 hP2 hR2
  have hPP := key _ _ _ _ hP1 hP1 hP2 hP2
  have hRR := key _ _ _ _ hR1 hR1 hR2 hR2
  have h1t : |1 - t| ≤ 2 := abs_le.2 ⟨by linarith, ht2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := (mul_le_of_abs h1t hPR).2
    have h2 := profile_product hκ t
    have h3 : t - (if 1 - κ < t then 1 else 0) ≤ cutF κ t := by
      split_ifs with h
      · linarith [cutF_nonneg hκ t, ht.2]
      · linarith [le_cutF hκ (not_lt.1 h)]
    linarith
  · have h1 := (mul_le_of_abs h1t hRR).1
    have h2 := profile_source hκ t
    rw [sq] at h2
    linarith
  · linarith [profW_le hκ t]
  · intro a a' A ha ha' hA haA haA'
    have h1 : |a + a' * t| ≤ 2 := by
      refine (abs_add_le _ _).trans ?_
      have h3 : |a' * t| ≤ 1 * 1 := by
        rw [abs_mul]
        exact mul_le_mul ha' (abs_le.2 ht) (abs_nonneg _) zero_le_one
      linarith
    have h2 := (mul_le_of_abs h1 hPP).1
    have h3 := profile_energy hκ (t := t) haA haA'
    have h4 : A * profW κ t ≤ A * Q.eval t := mul_le_mul_of_nonneg_left (by linarith) hA
    rw [sq] at h3
    linarith

end Profile

/-! ### The integral -/

theorem gamR_mem {d : ℕ} (hd : d ≠ 0) (k : Fin d → ℝ) : gamR d k ∈ Set.Icc (-1 : ℝ) 1 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  rw [Set.mem_Icc, ← abs_le, gamR, abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ hd', mul_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _).trans ?_
  simp

theorem continuous_gamR (d : ℕ) : Continuous (gamR d) := by
  unfold gamR
  fun_prop

theorem torusMean_poly_le {d : ℕ} (hd : d = 2 ∨ d = 3) (Q : Polynomial ℝ) {δ : ℝ}
    (h : ∀ t ∈ Set.Icc (-1 : ℝ) 1, Q.eval t ≤ xyWeight t + δ) :
    torusMean d (fun t => Q.eval t) ≤ 0.66 + δ := by
  have hd0 : d ≠ 0 := by rcases hd with h | h <;> omega
  set B : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d => Set.Ioc (-Real.pi) Real.pi with hB
  have hvol : volume.real B = (2 * Real.pi) ^ d := by
    rw [hB, measureReal_def, Real.volume_pi_Ioc, ENNReal.toReal_prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    congr 1
    ring
  have hfin : volume B < ⊤ := by
    rw [hB, Real.volume_pi_Ioc]
    exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  have hmeas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hint : IntegrableOn (fun k => xyWeight (gamR d k)) B := integrableOn_xyWeight hd
  have hconst : IntegrableOn (fun _ : Fin d → ℝ => δ) B := integrableOn_const hfin.ne
  have hQint : IntegrableOn (fun k => Q.eval (gamR d k)) B := by
    have h1 : IntegrableOn (fun k => Q.eval (gamR d k))
        (Set.pi Set.univ fun _ : Fin d => Set.Icc (-Real.pi) Real.pi) :=
      (Q.continuous.comp (continuous_gamR d)).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ => isCompact_Icc)
    exact h1.mono_set (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)
  have h1 : ∫ k in B, Q.eval (gamR d k) ≤ ∫ k in B, (xyWeight (gamR d k) + δ) :=
    setIntegral_mono_on hQint (hint.add hconst) hmeas fun k _ => h _ (gamR_mem hd0 k)
  rw [integral_add hint hconst, setIntegral_const, hvol, smul_eq_mul] at h1
  have hpos : 0 < (2 * Real.pi) ^ d := by positivity
  have h2 := torusMean_xyWeight_lt hd
  rw [torusMean] at h2 ⊢
  have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hpos.le)
  rw [mul_add, inv_mul_cancel_left₀ hpos.ne'] at h3
  exact h3.trans (by linarith)

end MeissnerFlux.SpinOrder
