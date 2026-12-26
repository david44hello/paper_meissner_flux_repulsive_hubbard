-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Real numbers for Section 12: the choice of the field, and geometric sums
-/

@[expose] public section

namespace MeissnerFlux.Barrier

/-- The choice of the field `φ`, of the size `η` of the trial state and of the number `n` of lines in
Section 12.5: the gain of the trial state gives a lower bound for the free energy `δ` of the twist
on one line. -/
theorem barrier_opt {c₅ C₆ C₇ c₀ Cv : ℝ} (hc₅ : 0 < c₅) (hC₆ : 0 < C₆) (hC₇ : 0 < C₇)
    (hc₀ : 0 < c₀) (hCv : 0 < Cv) :
    ∃ c > 0, ∃ K > 0, ∃ t₁ > 0, ∀ (t' m v Y D δ : ℝ) (Z : ℕ), 0 < t' → t' ≤ t₁ → 0 < m → m ≤ v →
      v ^ 2 ≤ Cv * Y → 0 ≤ D → D ≤ 2 → K * Y * D / m ^ 2 + 1 ≤ Z →
      (∀ (n : ℕ) (φ : ℝ), 1 ≤ n → n ≤ Z → 0 < φ → C₇ * t' * n * φ * v ≤ c₀ →
        C₇ ^ 2 * t' ^ 2 * n * φ ^ 2 * Y ≤ c₀ →
        c₅ * t' * (m / v) * φ * m * n ≤
          C₆ * (n * φ ^ 2 * Y + (m / v) ^ 2 * t' ^ 2 * D) + n * δ) →
      c * t' ^ 2 * m ^ 4 / (v ^ 2 * Y) ≤ δ := by
  set A : ℝ := c₅ / (2 * C₆) with hA
  have hApos : 0 < A := by positivity
  set K : ℝ := 8 * C₆ ^ 2 / c₅ ^ 2 with hK
  have hKpos : 0 < K := by positivity
  set B : ℝ := C₇ * A * (2 * K + Cv) + C₇ ^ 2 * A ^ 2 * (2 * K + Cv) with hB
  have hBpos : 0 < B := by positivity
  refine ⟨c₅ ^ 2 / (8 * C₆), by positivity, K, hKpos, min 1 (c₀ / B), by positivity, ?_⟩
  intro t' m v Y D δ Z ht ht1 hm hmv hvY hD hD2 hZ H
  have hv : 0 < v := hm.trans_le hmv
  have hY : 0 < Y := by
    by_contra h
    have h1 : Cv * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hCv.le (not_lt.1 h)
    nlinarith [sq_pos_of_pos hv]
  have ht1' : t' ≤ 1 := ht1.trans (min_le_left _ _)
  have htB : t' * B ≤ c₀ := by
    have := ht1.trans (min_le_right _ _)
    rwa [le_div_iff₀ hBpos] at this
  set x : ℝ := K * Y * D / m ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  set n : ℕ := ⌊x⌋₊ + 1 with hn
  have hn1 : (n : ℝ) ≤ x + 1 := by
    rw [hn]
    push_cast
    linarith [Nat.floor_le hx0]
  have hnx : x ≤ n := by
    rw [hn]
    push_cast
    exact (Nat.lt_floor_add_one x).le
  have hnpos : (0 : ℝ) < n := by rw [hn]; positivity
  have hnZ : n ≤ Z := by exact_mod_cast hn1.trans hZ
  set η : ℝ := m / v with hη
  have hηpos : 0 < η := by positivity
  have hη1 : η ≤ 1 := (div_le_one hv).2 hmv
  have hηv : η * v = m := div_mul_cancel₀ _ hv.ne'
  set φ : ℝ := A * t' * η * m / Y with hφ
  have hφpos : 0 < φ := by positivity
  -- `n m² / Y` is bounded
  have hnm : n * m ^ 2 / Y ≤ 2 * K + Cv := by
    rw [div_le_iff₀ hY]
    have h1 : x * m ^ 2 = K * Y * D := div_mul_cancel₀ _ (by positivity)
    have h2 : m ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hm.le hmv 2
    have h3 : (n : ℝ) * m ^ 2 ≤ (x + 1) * m ^ 2 := mul_le_mul_of_nonneg_right hn1 (sq_nonneg _)
    have h4 : K * Y * D ≤ K * Y * 2 := mul_le_mul_of_nonneg_left hD2 (by positivity)
    nlinarith
  have hP : 0 < n * m ^ 2 / Y := by positivity
  have hS : 0 < 2 * K + Cv := by positivity
  have key := H n φ (by omega) hnZ hφpos ?_ ?_
  · set P : ℝ := t' ^ 2 * η ^ 2 * (m ^ 2 * n / Y) with hPdef
    have e1 : c₅ * t' * η * φ * m * n = c₅ * A * P := by
      rw [hφ, hPdef]
      ring
    have e2 : C₆ * (n * φ ^ 2 * Y) = c₅ * A / 2 * P := by
      rw [hφ, hPdef, hA]
      field_simp
    have e3 : C₆ * (η ^ 2 * t' ^ 2 * D) ≤ c₅ * A / 4 * P := by
      have h1 : K * Y * D ≤ n * m ^ 2 := by
        have h2 : x * m ^ 2 = K * Y * D := div_mul_cancel₀ _ (by positivity)
        rw [← h2]
        exact mul_le_mul_of_nonneg_right hnx (sq_nonneg _)
      have h3 : D ≤ n * m ^ 2 / (K * Y) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      calc C₆ * (η ^ 2 * t' ^ 2 * D) ≤ C₆ * (η ^ 2 * t' ^ 2 * (n * m ^ 2 / (K * Y))) := by gcongr
        _ = c₅ * A / 4 * P := by
          rw [hPdef, hK, hA]
          field_simp
          ring
    have h5 : c₅ * A / 4 * P ≤ n * δ := by
      rw [e1, mul_add, e2] at key
      linarith
    have h6 : c₅ * A / 4 * P = n * (c₅ ^ 2 / (8 * C₆) * t' ^ 2 * m ^ 4 / (v ^ 2 * Y)) := by
      rw [hPdef, hA, hη]
      field_simp
      ring
    rw [h6] at h5
    exact le_of_mul_le_mul_left h5 hnpos
  · have e1 : C₇ * t' * n * φ * v = C₇ * A * t' ^ 2 * (n * m ^ 2 / Y) := by
      rw [hφ]
      calc C₇ * t' * n * (A * t' * η * m / Y) * v
          = C₇ * A * t' ^ 2 * (n * m * (η * v) / Y) := by ring
        _ = _ := by rw [hηv]; ring
    rw [e1]
    have h1 : t' ^ 2 ≤ t' := by nlinarith
    calc C₇ * A * t' ^ 2 * (n * m ^ 2 / Y) ≤ C₇ * A * t' * (2 * K + Cv) := by gcongr
      _ ≤ t' * B := by
        rw [hB]
        have : 0 ≤ t' * (C₇ ^ 2 * A ^ 2 * (2 * K + Cv)) := by positivity
        nlinarith
      _ ≤ c₀ := htB
  · have e1 : C₇ ^ 2 * t' ^ 2 * n * φ ^ 2 * Y = C₇ ^ 2 * A ^ 2 * t' ^ 4 * η ^ 2 * (n * m ^ 2 / Y) := by
      rw [hφ]
      field_simp
    rw [e1]
    have h1 : t' ^ 4 ≤ t' := by
      calc t' ^ 4 = t' * t' ^ 3 := by ring
        _ ≤ t' * 1 := by gcongr; exact pow_le_one₀ ht.le ht1'
        _ = t' := mul_one _
    have h2 : η ^ 2 ≤ 1 := pow_le_one₀ hηpos.le hη1
    calc C₇ ^ 2 * A ^ 2 * t' ^ 4 * η ^ 2 * (n * m ^ 2 / Y)
        ≤ C₇ ^ 2 * A ^ 2 * t' * 1 * (2 * K + Cv) := by gcongr
      _ ≤ t' * B := by
        rw [hB]
        have : 0 ≤ t' * (C₇ * A * (2 * K + Cv)) := by positivity
        nlinarith
      _ ≤ c₀ := htB

/-! ### Geometric sums -/

/-- `∑ (2^i / Λ)^p` is bounded as long as `2^i ≤ Λ`. -/
theorem sum_two_pow_div_le {p : ℝ} (hp : 0 < p) :
    ∃ K > 0, ∀ (Λ : ℝ) (n : ℕ), 0 < Λ → (∀ i < n, (2 : ℝ) ^ i ≤ Λ) →
      ∑ i ∈ Finset.range n, ((2 : ℝ) ^ i / Λ) ^ p ≤ K := by
  set r : ℝ := (2 : ℝ) ^ p with hr
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) hp
  have hr0 : 0 < r - 1 := by linarith
  have hrp : 0 < r := by linarith
  refine ⟨r / (r - 1), by positivity, fun Λ n hΛ hn => ?_⟩
  have hterm : ∀ i : ℕ, ((2 : ℝ) ^ i / Λ) ^ p = r ^ i * (Λ ^ p)⁻¹ := by
    intro i
    rw [Real.div_rpow (by positivity) hΛ.le, div_eq_mul_inv, hr, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm (i : ℝ) p, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
  simp only [hterm]
  rw [← Finset.sum_mul, geom_sum_eq hr1.ne']
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp only [pow_zero, sub_self, zero_div, zero_mul]
    positivity
  · have h1 := hterm (n - 1)
    have h2 : ((2 : ℝ) ^ (n - 1) / Λ) ^ p ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hΛ).2 (hn _ (by omega))) hp.le
    rw [h1] at h2
    have hLp : 0 < (Λ ^ p)⁻¹ := by positivity
    have h3 : r ^ n = r * r ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    calc (r ^ n - 1) / (r - 1) * (Λ ^ p)⁻¹ ≤ r ^ n / (r - 1) * (Λ ^ p)⁻¹ := by
          gcongr
          linarith
      _ = r / (r - 1) * (r ^ (n - 1) * (Λ ^ p)⁻¹) := by rw [h3]; ring
      _ ≤ r / (r - 1) * 1 := by gcongr
      _ = _ := mul_one _

/-- `∑ 2^{-i/2}` is bounded. -/
theorem sum_sqrt_inv_two_pow_le (n : ℕ) :
    ∑ i ∈ Finset.range n, Real.sqrt (((2 : ℝ) ^ i)⁻¹) ≤ 4 := by
  set r : ℝ := Real.sqrt 2⁻¹ with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hsq : r ^ 2 = 2⁻¹ := Real.sq_sqrt (by norm_num)
  have hr1 : r ≤ 3 / 4 := by nlinarith
  have hterm : ∀ i : ℕ, Real.sqrt (((2 : ℝ) ^ i)⁻¹) = r ^ i := by
    intro i
    have h : ((2 : ℝ) ^ i)⁻¹ = (r ^ i) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, hsq, inv_pow]
    rw [h, Real.sqrt_sq (pow_nonneg hr0 i)]
  simp only [hterm]
  have h1 : (∑ i ∈ Finset.range n, r ^ i) * (1 - r) = 1 - r ^ n := by
    have := geom_sum_mul r n
    linarith
  have h2 : 0 ≤ r ^ n := by positivity
  have h3 : 0 ≤ ∑ i ∈ Finset.range n, r ^ i := Finset.sum_nonneg fun i _ => by positivity
  nlinarith

/-- `∑ min((a / 2^i)², (2^i / a)²)` is bounded. -/
theorem sum_min_sq_le {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ i ∈ Finset.range n, min ((a / 2 ^ i) ^ 2) ((2 ^ i / a) ^ 2) ≤ 4 := by
  set g : ℕ → ℝ := fun i => (2 ^ i / a) ^ 2 / (1 + (2 ^ i / a) ^ 2) with hg
  have hg1 : ∀ i, g i ≤ 1 := fun i => by
    rw [hg]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hg0 : ∀ i, 0 ≤ g i := fun i => by
    rw [hg]
    positivity
  have hstep : ∀ i, min ((a / 2 ^ i) ^ 2) ((2 ^ i / a) ^ 2) ≤ 4 * (g (i + 1) - g i) := by
    intro i
    set t : ℝ := (2 ^ i / a) ^ 2 with ht
    have htpos : 0 < t := by positivity
    have h1 : (a / 2 ^ i) ^ 2 = t⁻¹ := by
      rw [ht, ← inv_pow, inv_div]
    have h2 : (2 ^ (i + 1) / a) ^ 2 = 4 * t := by
      rw [ht, pow_succ]
      ring
    have h3 : g (i + 1) - g i = 3 * t / ((1 + 4 * t) * (1 + t)) := by
      simp only [hg]
      rw [h2, ← ht]
      field_simp
      ring
    rw [h1, h3]
    rcases le_total t 1 with h | h
    · refine (min_le_right _ _).trans ?_
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith [mul_pos htpos htpos]
    · refine (min_le_left _ _).trans ?_
      rw [mul_div_assoc', le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ htpos]
      nlinarith
  calc _ ≤ ∑ i ∈ Finset.range n, 4 * (g (i + 1) - g i) := Finset.sum_le_sum fun i _ => hstep i
    _ = 4 * (g n - g 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ 4 := by linarith [hg1 n, hg0 0]

/-- Some `n` of the terms of a sum have at least the average. -/
theorem exists_subset_avg {ι : Type*} (Z : Finset ι) (g : ι → ℝ) {n : ℕ} (hn : n ≤ Z.card) :
    ∃ R ⊆ Z, R.card = n ∧ n * ∑ i ∈ Z, g i ≤ Z.card * ∑ i ∈ R, g i := by
  classical
  induction h : Z.card - n generalizing n with
  | zero =>
    have : n = Z.card := by omega
    exact ⟨Z, subset_rfl, this.symm, by rw [this]⟩
  | succ k ih =>
    obtain ⟨R, hRZ, hRc, hR⟩ := ih (n := n + 1) (by omega) (by omega)
    have hne : R.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image R g hne
    refine ⟨R.erase i₀, (Finset.erase_subset _ _).trans hRZ, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hi₀, hRc]
      omega
    · have h1 : (n + 1 : ℝ) * g i₀ ≤ ∑ i ∈ R, g i := by
        have := Finset.card_nsmul_le_sum R g (g i₀) fun i hi => hmin i hi
        rw [hRc, nsmul_eq_mul] at this
        exact_mod_cast this
      have h2 := Finset.add_sum_erase R g hi₀
      push_cast at hR
      have h3 : (0 : ℝ) < n + 1 := by positivity
      refine le_of_mul_le_mul_left ?_ h3
      have h4 : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _
      have h5 := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have h6 := mul_le_mul_of_nonneg_left h1 h4
      calc (n + 1 : ℝ) * (n * ∑ i ∈ Z, g i) = n * ((n + 1) * ∑ i ∈ Z, g i) := by ring
        _ ≤ n * (Z.card * ∑ i ∈ R, g i) := h5
        _ ≤ (n + 1) * (Z.card * ∑ i ∈ R.erase i₀, g i) := by
          have h7 : ∑ i ∈ R.erase i₀, g i = ∑ i ∈ R, g i - g i₀ := by linarith
          rw [h7]
          nlinarith

end MeissnerFlux.Barrier
