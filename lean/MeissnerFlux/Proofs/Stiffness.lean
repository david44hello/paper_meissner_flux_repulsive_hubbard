-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.UniformSource

/-!
# The stiffness in a field (Section 4.2)
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator Topology

theorem fSum_pos {C : Type} [Fintype C] (S : CellData C) : 0 < fSum S := by
  have h0 : 0 ≤ fSum S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine lt_of_le_of_ne h0 fun h => S.f_ne_zero ?_
  funext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg _).1 h.symm i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg _).1 h1 j (Finset.mem_univ j)
  exact abs_eq_zero.1 h2

/-- The estimates of Section 4.2 as an inequality between real numbers. -/
private theorem gain_real {s K M m e N z l D : ℝ} (hs : 0 < s) (hK : 0 < K) (hN : 0 < N)
    (hM : 0 < M ^ 2) (hsM : 4 * K * s ≤ |M|) (he : |e| ≤ 2 * K * s ^ 3 * N)
    (hm : 3 / 4 * M ^ 2 ≤ M * m)
    (hD : l / s * (2 * z * (l * s ^ 2 * z * M / (4 * K))) * (s ^ 2 * N * m + e) ≤
      K / s * (N * (l * s ^ 2 * z * M / (4 * K)) ^ 2) + D) :
    l ^ 2 * s ^ 3 * z ^ 2 * N * M ^ 2 / (16 * K) ≤ D := by
  have h1 : |M * e| ≤ s ^ 2 * N * M ^ 2 / 2 := by
    rw [abs_mul]
    calc |M| * |e| ≤ |M| * (2 * K * s ^ 3 * N) := by gcongr
      _ = |M| * (s ^ 2 * N / 2) * (4 * K * s) := by ring
      _ ≤ |M| * (s ^ 2 * N / 2) * |M| := by gcongr
      _ = s ^ 2 * N * |M| ^ 2 / 2 := by ring
      _ = _ := by rw [sq_abs]
  have h2 : s ^ 2 * N * M ^ 2 / 4 ≤ M * (s ^ 2 * N * m + e) := by
    have h3 := (abs_le.1 h1).1
    have h4 : s ^ 2 * N * (3 / 4 * M ^ 2) ≤ s ^ 2 * N * (M * m) := by gcongr
    nlinarith
  have h5 : l / s * (2 * z * (l * s ^ 2 * z * M / (4 * K))) * (s ^ 2 * N * m + e) =
      l ^ 2 * s * z ^ 2 / (2 * K) * (M * (s ^ 2 * N * m + e)) := by
    field_simp
    ring
  have h6 : K / s * (N * (l * s ^ 2 * z * M / (4 * K)) ^ 2) =
      l ^ 2 * s ^ 3 * z ^ 2 * N * M ^ 2 / (16 * K) := by
    field_simp
    ring
  have h7 : l ^ 2 * s * z ^ 2 / (2 * K) * (s ^ 2 * N * M ^ 2 / 4) ≤
      l ^ 2 * s * z ^ 2 / (2 * K) * (M * (s ^ 2 * N * m + e)) := by gcongr
  have h8 : l ^ 2 * s * z ^ 2 / (2 * K) * (s ^ 2 * N * M ^ 2 / 4) =
      2 * (l ^ 2 * s ^ 3 * z ^ 2 * N * M ^ 2 / (16 * K)) := by
    field_simp
    ring
  rw [h5, h6] at hD
  linarith

/-- `sin² α ≥ α² / 4` for `|α| ≤ 1`. -/
theorem sq_div_four_le_sin_sq {α : ℝ} (hα : |α| ≤ 1) : α ^ 2 / 4 ≤ Real.sin α ^ 2 := by
  have h1 := Real.mul_abs_le_abs_sin (x := α) (by linarith [Real.pi_gt_three])
  have h2 : 1 / 2 * |α| ≤ |Real.sin α| := by
    refine le_trans ?_ h1
    gcongr 1
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith [Real.pi_le_four]
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [mul_pow, sq_abs, sq_abs] at h3
  linarith

section

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- The mean value of a uniform source. -/
theorem thermal_srcOp_uniform (H : Op (Mode d L C)) (hH : H.IsHermitian) (S : CellData C) (T : ℝ)
    {s K : ℝ} (p : Torus d L → Op (Mode d L C))
    (hp : ∀ x, ‖p x - ((s ^ 2 : ℝ) : ℂ) • pairMinus S x‖ ≤ K * s ^ 3) (a r : ℝ) :
    ∃ e : ℝ, |e| ≤ 2 * K * s ^ 3 * (L : ℝ) ^ d ∧
      (thermal T H ((a : ℂ) • srcOp p Finset.univ (fun _ => (r : ℂ)))).re =
        a * r * (s ^ 2 * (L : ℝ) ^ d * (thermal T H (meanField S d L)).re + e) := by
  set Y := ∑ x, (p x + (p x)ᴴ) with hY
  refine ⟨(thermal T H (Y - ((s ^ 2 * (L : ℝ) ^ d : ℝ) : ℂ) • meanField S d L)).re, ?_, ?_⟩
  · exact (Complex.abs_re_le_norm _).trans
      ((norm_thermal_le hH _ T).trans (sum_smeared_close S p hp))
  · have h1 : thermal T H (Y - ((s ^ 2 * (L : ℝ) ^ d : ℝ) : ℂ) • meanField S d L) =
        thermal T H Y - ((s ^ 2 * (L : ℝ) ^ d : ℝ) : ℂ) * thermal T H (meanField S d L) := by
      simp only [thermal_eq_trace, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul]
    have h2 : thermal T H ((a : ℂ) • srcOp p Finset.univ (fun _ => (r : ℂ))) =
        ((a * r : ℝ) : ℂ) * thermal T H Y := by
      rw [srcOp_uniform, smul_smul, ← Complex.ofReal_mul]
      simp only [thermal_eq_trace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      rfl
    rw [h2, h1, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring

theorem srcOp_isHermitian (p : Torus d L → Op (Mode d L C)) (R : Finset (Torus d L))
    (u : ZMod L → ℂ) : (srcOp p R u).IsHermitian := by
  refine isHermitian_finset_sum _ _ fun x _ => ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, add_comm]
  simp

end

/-- **Theorem 1.2 (a).** -/
theorem stiffness_of_order {d : ℕ} [NeZero d] (hd : 2 ≤ d) {C : Type} [Fintype C] (κ : C → ℤˣ)
    (f : C → C → ℝ) (R : ℝ) :
    ∃ c > 0, ∀ S : CellData C, S.kappa = κ → S.f = f → cellNorm S ≤ R →
      ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L → ∀ β t' h : ℝ, 1 ≤ β → 0 < t' → t' ≤ 1 → 0 ≤ h →
        h ≤ 1 → c * t' ^ 2 * |orderParameter S d L β t' h| ^ 3 ≤ stiffness S d L β t' h := by
  obtain ⟨s₀, hs₀, c₀, hc₀, K, hK, -, hsrc⟩ := exists_sources hd κ f R
  -- the constants that depend on `f` only
  set F₁ : ℝ := (∑ i : C, ∑ j : C, |f i j|) + 1 with hF₁
  have hF₁pos : 0 < F₁ := by
    have : 0 ≤ ∑ i : C, ∑ j : C, |f i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  set P : CellOp C := ∑ i : C, ∑ j : C, (f i j : ℂ) •
    (ann (⟨0, i, Spin.up⟩ : Mode 0 1 C) * ann (⟨0, j, Spin.down⟩ : Mode 0 1 C)) with hP
  set B₀ : ℝ := 1 + ‖P + Pᴴ‖ with hB₀
  have hB₀pos : 0 < B₀ := by positivity
  set c₁ : ℝ := min (s₀ / B₀) (min (1 / (2 * B₀)) (1 / (4 * K))) with hc₁
  have hc₁pos : 0 < c₁ := by positivity
  refine ⟨c₁ / (1024 * K * F₁ ^ 2), by positivity, ?_⟩
  intro S hSκ hSf hSR L _ hL4 hL β t' h hβ ht ht1 hh hh1
  have hβ0 : 0 < β := by linarith
  set M := orderParameter S d L β t' h with hM
  rcases eq_or_ne M 0 with hM0 | hM0
  · rw [hM0]
    simpa using (transverse_response S hL4 hL (t' := t') (h := h) hβ0 0 rfl).2
  have hMabs : 0 < |M| := abs_pos.2 hM0
  have hMsq : 0 < M ^ 2 := by positivity
  have hN : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  -- the order parameter as a mean value
  have hHerm : ∀ α : ℝ, (hamGen S t' h (twist d L α)).IsHermitian := fun α =>
    hamGen_isHermitian S t' h _
  have hMth : M = (thermal (1 / β) (hamGen S t' h (twist d L 0)) (meanField S d L)).re := by
    rw [hM, orderParameter, thermal, if_neg (by positivity), one_div_one_div, hamGen_twist]
    rfl
  have hMB : |M| ≤ B₀ := by
    have h1 : cellPair S = P := by rw [cellPair, hSf]
    have h2 := norm_meanField_le (d := d) (L := L) S
    rw [h1] at h2
    rw [hMth]
    calc _ ≤ ‖thermal (1 / β) (hamGen S t' h (twist d L 0)) (meanField S d L)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖meanField S d L‖ := norm_thermal_le (hHerm 0) _ _
      _ ≤ B₀ := by linarith
  -- the length of the windows
  set s₁ : ℝ := min s₀ (min (1 / 2) (|M| / (4 * K))) with hs₁
  have hs₁pos : 0 < s₁ := by positivity
  have hs₁le : c₁ * |M| ≤ s₁ := by
    have hq : |M| / B₀ ≤ 1 := (div_le_one hB₀pos).2 hMB
    refine le_min ?_ (le_min ?_ ?_)
    · calc c₁ * |M| ≤ s₀ / B₀ * |M| := by gcongr; exact min_le_left _ _
        _ = s₀ * (|M| / B₀) := by ring
        _ ≤ s₀ * 1 := by gcongr
        _ = s₀ := mul_one _
    · calc c₁ * |M| ≤ 1 / (2 * B₀) * |M| := by
            gcongr
            exact (min_le_right _ _).trans (min_le_left _ _)
        _ = 1 / 2 * (|M| / B₀) := by ring
        _ ≤ 1 / 2 * 1 := by gcongr
        _ = 1 / 2 := mul_one _
    · calc c₁ * |M| ≤ 1 / (4 * K) * |M| := by
            gcongr
            exact (min_le_right _ _).trans (min_le_right _ _)
        _ = |M| / (4 * K) := by ring
  have hs₁half : s₁ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨n, hn2, hsle, hsge, hns⟩ := exists_window hs₁pos (by linarith : 2 * s₁ ≤ β)
  set s : ℝ := β / n with hs
  have hspos : 0 < s := by linarith
  have hs₀le : s ≤ s₀ := hsle.trans (min_le_left _ _)
  have hsM : 4 * K * s ≤ |M| := by
    have h1 : s ≤ |M| / (4 * K) := hsle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨q, -, -, -, hq⟩ := hsrc S hSκ hSf hSR s hspos hs₀le
  have hF₀ : 0 < fSum S := fSum_pos S
  have hF₀le : fSum S ≤ F₁ := by
    rw [fSum, hSf, hF₁]
    linarith
  set l : ℝ := t' / (4 * s * fSum S) with hl
  have hlpos : 0 < l := by positivity
  set A : ℝ := l ^ 2 * s ^ 3 * (L : ℝ) ^ d * M ^ 2 / (64 * K) with hA
  have hkey : ∀ᶠ α in 𝓝 (0 : ℝ), A * α ^ 2 ≤ freeEnergy S β t' h (fun _ : Torus d L => α) -
      freeEnergy S β t' h fun _ : Torus d L => 0 := by
    let y : ℝ → ℝ := fun α => l * s ^ 2 * Real.sin α * M / (4 * K)
    have hy : Continuous y := by
      simp only [y]
      fun_prop
    have hy0 : y 0 = 0 := by simp [y]
    have hm : Continuous fun α : ℝ =>
        (thermal (1 / β) (hamGen S t' h (twist d L α)) (meanField S d L)).re :=
      Complex.continuous_re.comp (continuous_thermal_twist S t' h (by positivity) _)
    have e1 : ∀ᶠ α in 𝓝 (0 : ℝ), |α| ≤ 1 := by
      have h1 : ContinuousAt (fun α : ℝ => |α|) 0 := continuous_abs.continuousAt
      exact h1.eventually_le_const (by simp)
    have e2 : ∀ᶠ α in 𝓝 (0 : ℝ),
        l * s ^ 2 * ((L : ℝ) ^ d * ‖((2 * Real.sin α * y α : ℝ) : ℂ)‖) ≤ c₀ := by
      have h1 : Continuous fun α : ℝ =>
          l * s ^ 2 * ((L : ℝ) ^ d * ‖((2 * Real.sin α * y α : ℝ) : ℂ)‖) := by
        simp only [Complex.norm_real]
        fun_prop
      exact h1.continuousAt.eventually_le_const (by simpa [hy0] using hc₀)
    have e3 : ∀ᶠ α in 𝓝 (0 : ℝ), l ^ 2 * s ^ 4 * ((L : ℝ) ^ d * y α ^ 2) ≤ c₀ := by
      have h1 : Continuous fun α : ℝ => l ^ 2 * s ^ 4 * ((L : ℝ) ^ d * y α ^ 2) := by fun_prop
      exact h1.continuousAt.eventually_le_const (by simpa [hy0] using hc₀)
    have e4 : ∀ᶠ α in 𝓝 (0 : ℝ), 3 / 4 * M ^ 2 ≤
        M * (thermal (1 / β) (hamGen S t' h (twist d L α)) (meanField S d L)).re := by
      have h1 : Continuous fun α : ℝ =>
          M * (thermal (1 / β) (hamGen S t' h (twist d L α)) (meanField S d L)).re :=
        continuous_const.mul hm
      refine h1.continuousAt.eventually_const_le ?_
      change 3 / 4 * M ^ 2 <
        M * (thermal (1 / β) (hamGen S t' h (twist d L 0)) (meanField S d L)).re
      rw [← hMth]
      nlinarith
    filter_upwards [e1, e2, e3, e4] with α h1 h2 h3 h4
    obtain ⟨p, hp, -, -, hgain⟩ := hq L hL hL4 t' h 0 α ht ht1 hh hh1 (by simp)
    have hg := (hgain n hn2).2.2 (Real.pi / 2) Finset.univ (fun _ => y α) (by simp)
    have hsc : srcCoeff (L := L) (Real.pi / 2) α (fun _ => y α) =
        fun _ => ((2 * Real.sin α * y α : ℝ) : ℂ) := funext fun r => srcCoeff_uniform α (y α) r
    simp only [hsc, Finset.sum_const, nsmul_eq_mul, card_torus] at hg
    have hg' := hg h2 h3
    rw [hns, shift_zero, div_self hN.ne', one_mul, ← twist_zero] at hg'
    set H := hamGen S t' h (twist d L α) with hH
    set X := ((l / s : ℝ) : ℂ) • srcOp p Finset.univ
      (fun _ => ((2 * Real.sin α * y α : ℝ) : ℂ)) with hX
    have hXh : X.IsHermitian := isHermitian_real_smul (srcOp_isHermitian _ _ _) _
    have h5 := freeEnergyAt_le_add (hHerm α) hXh.neg (T := 1 / β) (by positivity)
    rw [← sub_eq_add_neg, thermal_neg, Complex.neg_re] at h5
    obtain ⟨e, he, hmean⟩ := thermal_srcOp_uniform H (hHerm α) S (1 / β) p hp (l / s)
      (2 * Real.sin α * y α)
    rw [← hX] at hmean
    have h6 := gain_real (D := freeEnergyAt (1 / β) H -
      freeEnergyAt (1 / β) (hamGen S t' h (twist d L 0))) (z := Real.sin α) (l := l) hspos hK hN
      hMsq hsM he h4 (by
        change l / s * (2 * Real.sin α * y α) * _ ≤ K / s * ((L : ℝ) ^ d * y α ^ 2) + _
        rw [← hmean]
        linarith)
    rw [← freeEnergyAt_eq S hβ0, ← freeEnergyAt_eq S hβ0, ← hamGen_twist, ← hamGen_twist]
    refine le_trans ?_ h6
    have h7 := sq_div_four_le_sin_sq h1
    calc A * α ^ 2 = l ^ 2 * s ^ 3 * (α ^ 2 / 4) * (L : ℝ) ^ d * M ^ 2 / (16 * K) := by
          rw [hA]
          ring
      _ ≤ _ := by gcongr
  refine le_trans ?_ (stiffness_ge S hkey)
  have h1 : 2 * A / (L : ℝ) ^ d = t' ^ 2 * s * M ^ 2 / (512 * K * fSum S ^ 2) := by
    rw [hA, hl]
    field_simp
    ring
  rw [h1]
  have h2 : c₁ * |M| / 2 ≤ s := by linarith
  calc c₁ / (1024 * K * F₁ ^ 2) * t' ^ 2 * |M| ^ 3 =
        t' ^ 2 * (c₁ * |M| / 2) * |M| ^ 2 / (512 * K * F₁ ^ 2) := by
        field_simp
        ring
    _ = t' ^ 2 * (c₁ * |M| / 2) * M ^ 2 / (512 * K * F₁ ^ 2) := by rw [sq_abs]
    _ ≤ t' ^ 2 * s * M ^ 2 / (512 * K * fSum S ^ 2) := by gcongr

end MeissnerFlux
