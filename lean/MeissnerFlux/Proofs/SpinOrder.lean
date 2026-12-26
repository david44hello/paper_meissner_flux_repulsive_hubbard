-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SpinGauss
public import MeissnerFlux.Proofs.SpinIntegral
public import MeissnerFlux.Proofs.SpinOrderProfile
public import MeissnerFlux.Proofs.SpinOrderWeights

/-!
# Every state with nearly minimal energy is ordered at small wave vectors (Section 8)

The proof on the finite torus: a weak measurement of the operators `∑ P(mean over neighbours) S^x`
around every cell, with feedback, gives the infrared bound (`infrared_bound`). The polynomials are
chosen in `exists_profile`. Here the sum rule is used.
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix ComplexOrder
open SpinOrder

/-- A mean over the wave vectors is bounded by the mean of a polynomial. -/
private theorem mean_le_gamMean {d L : ℕ} [NeZero d] [NeZero L] (Q : Polynomial ℝ) {A δ : ℝ}
    (F : Torus d L → ℝ) (h : ∀ k, F k ≤ A * Q.eval (gam k) + δ) :
    ((L : ℝ) ^ d)⁻¹ * ∑ k, F k ≤ A * gamMean d L Q + δ := by
  have hN := torusCard_pos (d := d) (L := L)
  rw [inv_mul_le_iff₀ hN]
  refine (Finset.sum_le_sum fun k _ => h k).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, card_torus, gamMean]
  field_simp

/-- The sum rule with numbers. -/
private theorem final_numbers {X Z w Δ ε q T A s e : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 1 / 25)
    (hZ : |Z| ≤ 1 / 4) (hw : |w| ≤ 1 / 2000) (hε : ε ≤ 1 / 10 ^ 6)
    (hX : 1 / 4 - ε ≤ 2 * X + Δ * Z + 2 * w) (hA : A = X + Δ * Z + w + 1 / 2000 + ε)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hq : q ≤ 0.66 + 1 / 10 ^ 6) (hs : X - T - 1 / 10 ^ 6 / 4 ≤ s)
    (he : e ≤ 1 / 10 ^ 6)
    (hmain : 4 * (9 / 25) * s ≤ (A * q + 1 / 10 ^ 6) + (9 / 25) ^ 2 * (q + 1 / 10 ^ 6) + e) :
    1 / 4000 ≤ T := by
  have h1 := abs_le.1 hZ
  have h2 := abs_le.1 hw
  have h3 : Δ * Z ≤ Δ * (1 / 4) := mul_le_mul_of_nonneg_left h1.2 hΔ0
  have h4 : A * q ≤ A * (0.66 + 1 / 10 ^ 6) := mul_le_mul_of_nonneg_left hq hA0
  subst hA
  norm_num at *
  linarith

/-- **Propositions 8.1, 8.3 and 8.4 on a finite torus.** Let `D` be the density matrix of a state of the
effective spin model whose energy for each cell is close to the lowest one, and which is invariant
under the staggered rotations. Then the operators `T_k` with wave vectors close to zero have a
total weight of at least `1/1000`. -/
theorem spin_order {d : ℕ} [NeZero d] (hd : d = 2 ∨ d = 3) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε > 0, ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ Δ ζ : ℝ, 0 ≤ Δ → Δ ≤ 1 / 25 →
      |ζ| ≤ d / 500 → ∀ D : SpinOp d L, D.PosSemidef → D.trace = 1 → Commute D (stagZ d L) →
        (D * spinHam d L Δ ζ).trace.re ≤ sInf (spectrum ℝ (spinHam d L Δ ζ)) + ε * (L : ℝ) ^ d →
          1 / 1000 ≤ ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ Finset.univ.filter (fun k : Torus d L => 1 - κ < gam k),
            (D * ((spinT k)ᴴ * spinT k)).trace.re := by
  obtain ⟨P, R, Q, hprof⟩ := exists_profile hκ (δ := 1 / 10 ^ 6) (by norm_num)
  have hK := errConst_nonneg P R
  -- the strength of the measurement
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ^ 2 * (4 * polyNorm P ^ 2) ≤ 1 ∧
      errConst P R * η ^ 2 ≤ 1 / (2 * 10 ^ 6) := by
    set M : ℝ := 4 * polyNorm P ^ 2 + 2 * 10 ^ 6 * errConst P R + 1 with hM
    have h1 : 0 ≤ 4 * polyNorm P ^ 2 := by positivity
    have hM1 : 1 ≤ M := by linarith
    have hM0 : 0 < M := by linarith
    have h2 : M⁻¹ ^ 2 * M ≤ 1 := by
      rw [sq, mul_assoc, inv_mul_cancel₀ hM0.ne', mul_one]
      exact inv_le_one_of_one_le₀ hM1
    have h3 : 0 ≤ M⁻¹ ^ 2 := by positivity
    refine ⟨M⁻¹, inv_pos.2 hM0, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (by linarith) h3).trans h2
    · have h4 : M⁻¹ ^ 2 * (2 * 10 ^ 6 * errConst P R) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (by linarith) h3).trans h2
      rw [le_div_iff₀ (by norm_num)]
      linarith
  have hη3 : 0 < η ^ 2 := by positivity
  refine ⟨min (1 / 10 ^ 6) (η ^ 2 / (2 * 10 ^ 6)), lt_min (by norm_num) (by positivity),
    max 4 (Q.natDegree + 1), ?_⟩
  intro L _ hL hL0 Δ ζ hΔ0 hΔ hζ D hD hD1 hDc henergy
  have hL4 : 4 ≤ L := (le_max_left _ _).trans hL0
  have hLQ : Q.natDegree < L := (le_max_right _ _).trans hL0
  set ε : ℝ := min (1 / 10 ^ 6) (η ^ 2 / (2 * 10 ^ 6)) with hε
  have hε0 : 0 ≤ ε := (lt_min (by norm_num) (by positivity)).le
  have hε1 : ε ≤ 1 / 10 ^ 6 := min_le_left _ _
  have hN := torusCard_pos (d := d) (L := L)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (NeZero.ne d))
  have hgam : ∀ k : Torus d L, gam k ∈ Set.Icc (-1 : ℝ) 1 := fun k => abs_le.1 (abs_gam_le k)
  -- the error
  have herr : ε / (d * η ^ 2) + errConst P R * η ^ 2 ≤ 1 / 10 ^ 6 := by
    have h1 : ε / (d * η ^ 2) ≤ 1 / (2 * 10 ^ 6) := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : ε ≤ η ^ 2 / (2 * 10 ^ 6) := min_le_right _ _
      have h3 : 1 * η ^ 2 ≤ d * η ^ 2 := mul_le_mul_of_nonneg_right hd1 hη3.le
      calc ε ≤ η ^ 2 / (2 * 10 ^ 6) := h2
        _ = 1 / (2 * 10 ^ 6) * (1 * η ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by norm_num)
    calc _ ≤ 1 / (2 * 10 ^ 6) + 1 / (2 * 10 ^ 6) := add_le_add h1 hη2
      _ = _ := by norm_num
  -- the correlations
  have hX1 : |bondMean (corrX D)| ≤ 1 / 4 := abs_bondMean_le (abs_corrX_le hD hD1)
  have hZ1 : |bondMean (corrZ D)| ≤ 1 / 4 := abs_bondMean_le (abs_corrZ_le hD hD1)
  have hw : |ζ * cellMean (meanZ D) / (2 * d)| ≤ 1 / 2000 := by
    rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * d by positivity),
      div_le_iff₀ (by positivity)]
    refine (mul_le_mul hζ (abs_cellMean_le (abs_meanZ_le hD hD1)) (abs_nonneg _)
      (by positivity)).trans (le_of_eq ?_)
    ring
  have hlow := energy_lower hL (by omega) hDc hε0 henergy
  have hstiff := stiffB_le hL hL4 hD hD1 hDc hΔ0 hε0 henergy
  have hΔZ := mul_le_of_abs (abs_le.2 ⟨by linarith, hΔ⟩ : |Δ| ≤ 1 / 25) hZ1
  have hΔX := mul_le_of_abs (abs_le.2 ⟨by linarith, hΔ⟩ : |Δ| ≤ 1 / 25) hX1
  have hmain := infrared_bound hL hL4 hΔ0 (by linarith) (hζ.trans (by linarith)) hD hD1 hDc P R
    (τ := 9 / 25) hη0 hη1 (by norm_num) (by norm_num) henergy
  have hw2 : ζ * cellMean (meanZ D) / d = 2 * (ζ * cellMean (meanZ D) / (2 * d)) := by
    field_simp
  rw [hw2] at hlow
  have hAdef : stiffA D Δ ζ = bondMean (corrX D) + Δ * bondMean (corrZ D) +
    ζ * cellMean (meanZ D) / (2 * d) := rfl
  have hBdef : stiffB D Δ = bondMean (corrZ D) + Δ * bondMean (corrX D) := rfl
  have eX := abs_le.1 hX1
  have eZ := abs_le.1 hZ1
  have ew := abs_le.1 hw
  have ha1 : |stiffA D Δ ζ| ≤ 1 := by
    rw [hAdef]
    exact abs_le.2 ⟨by linarith [hΔZ.2], by linarith [hΔZ.1]⟩
  have hb1 : |stiffB D Δ| ≤ 1 := by
    rw [hBdef]
    exact abs_le.2 ⟨by linarith [hΔX.2], by linarith [hΔX.1]⟩
  have hε2 : ε ≤ 1 / 1000 := hε1.trans (by norm_num)
  have hA0 : 0 ≤ stiffA D Δ ζ + 1 / 2000 + ε := by
    rw [hAdef]
    linarith [hΔZ.1, hΔZ.2]
  have hA1 : stiffA D Δ ζ + 1 / 2000 + ε ≤ 1 := by
    rw [hAdef]
    linarith [hΔZ.1]
  -- the mean of `Q`
  have hq : gamMean d L Q ≤ 0.66 + 1 / 10 ^ 6 := by
    rw [gamMean, mean_polynomial_gam Q hLQ]
    exact torusMean_poly_le hd Q fun t ht => (hprof t ht).2.2.1
  -- the double commutator
  have h1 : gamMean d L (P * P) * stiffA D Δ ζ + gamMean d L (Polynomial.X * (P * P)) * stiffB D Δ ≤
      (stiffA D Δ ζ + 1 / 2000 + ε) * gamMean d L Q + 1 / 10 ^ 6 := by
    refine le_trans (le_of_eq ?_) (mean_le_gamMean Q (fun k : Torus d L =>
      P.eval (gam k) * P.eval (gam k) * (stiffA D Δ ζ + stiffB D Δ * gam k)) fun k =>
        (hprof _ (hgam k)).2.2.2 _ _ _ ha1 hb1 hA0 (by linarith) (by linarith))
    simp only [gamMean, Polynomial.eval_mul, Polynomial.eval_X]
    rw [mul_assoc, mul_assoc, ← mul_add, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  -- the sources
  have h2 : gamMean d L ((1 - Polynomial.X) * (R * R)) ≤ gamMean d L Q + 1 / 10 ^ 6 := by
    have h3 := mean_le_gamMean Q (A := 1) (δ := 1 / 10 ^ 6) (fun k : Torus d L =>
      (1 - gam k) * (R.eval (gam k) * R.eval (gam k))) fun k => by
        rw [one_mul]
        exact (hprof _ (hgam k)).2.1
    rw [one_mul] at h3
    refine le_trans (le_of_eq ?_) h3
    simp only [gamMean, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X]
  -- the sum rule
  set T := ∑ k ∈ Finset.univ.filter (fun k : Torus d L => 1 - κ < gam k), corrHat D k with hT
  have h3 : bondMean (corrX D) - T - 1 / 10 ^ 6 / 4 ≤
      ∑ k : Torus d L, ((1 - Polynomial.X) * (P * R)).eval (gam k) * corrHat D k := by
    have h4 : bondMean (corrX D) - T - 1 / 10 ^ 6 / 4 = ∑ k : Torus d L,
        (gam k - (if 1 - κ < gam k then 1 else 0) - 1 / 10 ^ 6) * corrHat D k := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [sum_gam_corrHat, ← Finset.mul_sum, sum_corrHat hD1, hT, Finset.sum_filter]
      simp only [ite_mul, one_mul, zero_mul]
      ring
    rw [h4]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (corrHat_nonneg hD k)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    exact (hprof _ (hgam k)).1
  have h5 : 1 / 4000 ≤ T := by
    refine final_numbers (A := stiffA D Δ ζ + 1 / 2000 + ε)
      (e := ε / (d * η ^ 2) + errConst P R * η ^ 2) hΔ0 hΔ hZ1 hw hε1 hlow (by rw [hAdef]) hA0 hA1
      hq h3 herr ?_
    have h6 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (9 / 25) ^ 2 by norm_num)
    linarith
  have h7 : ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ Finset.univ.filter (fun k : Torus d L => 1 - κ < gam k),
      (D * ((spinT k)ᴴ * spinT k)).trace.re = 4 * T := by
    rw [Finset.sum_congr rfl fun k _ => re_trace_spinT hD k, ← Finset.mul_sum, ← hT]
    field_simp
  rw [h7]
  linarith

end MeissnerFlux
