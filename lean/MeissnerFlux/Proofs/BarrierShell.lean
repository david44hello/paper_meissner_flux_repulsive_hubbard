-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.BarrierLines
public import MeissnerFlux.Proofs.BarrierTent

/-!
# The shells of wave vectors near the axis, and the wave vector zero (Section 12.5)
-/

@[expose] public section

namespace MeissnerFlux.Barrier

open scoped Matrix Matrix.Norms.L2Operator

variable {L : ℕ} [NeZero L] {C : Type} [Fintype C] {S : CellData C}

/-- The square of `q²` lines. -/
def squareLines (L : ℕ) [NeZero L] (q : ℕ) : Finset (ZMod L × ZMod L) :=
  (Finset.univ.filter fun r : ZMod L => r.val < q) ×ˢ (Finset.univ.filter fun r : ZMod L => r.val < q)

theorem card_squareLines {q : ℕ} (hq : q ≤ L) : (squareLines L q).card = q ^ 2 := by
  have h : (Finset.univ.filter fun r : ZMod L => r.val < q).card = q := by
    rw [Finset.card_filter, sum_box hq fun _ => 1]
    simp
  unfold squareLines
  rw [Finset.card_product, h, sq]

theorem fhat_square {q : ℕ} (hq : q ≤ L) (u : ZMod L → ℂ) (k : Torus 3 L) :
    ‖fhat (lineFun u (squareLines L q)) k‖ =
      ‖fhat1 u (k 0)‖ * (‖boxSum q (k 1)‖ * ‖boxSum q (k 2)‖) := by
  have h : lineFun u (squareLines L q) =
      fun x : Torus 3 L => u (x 0) * (boxInd q (x 1) * boxInd q (x 2)) := by
    funext x
    unfold lineFun squareLines boxInd
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : (x 1).val < q <;> by_cases h2 : (x 2).val < q <;> simp [h1, h2]
  rw [h, fhat_prod, norm_mul, norm_mul, norm_fhat1_boxInd hq, norm_fhat1_boxInd hq]

theorem kabs_neg (κ : ZMod L) : kabs (-κ) = kabs κ := ZMod.natAbs_valMinAbs_neg κ

theorem Near.neg {q : ℕ} {κ : ZMod L} (h : Near q κ) : Near q (-κ) := by
  intro j hj
  have h1 := h j hj
  rwa [neg_mul, ← ee_conj, Complex.conj_re]

open scoped Classical in
/-- The wave vectors with `2^i ≤ |k_1| < 2^{i+1}`, in units of `2π / L`, that are near the axis. -/
noncomputable def shellNear (L : ℕ) [NeZero L] (i q : ℕ) : Finset (Torus 3 L) :=
  Finset.univ.filter fun k => (2 ^ i ≤ kabs (k 0) ∧ kabs (k 0) < 2 * 2 ^ i) ∧ Near q (k 1) ∧
    Near q (k 2)

theorem mem_shellNear {i q : ℕ} {k : Torus 3 L} : k ∈ shellNear L i q ↔
    (2 ^ i ≤ kabs (k 0) ∧ kabs (k 0) < 2 * 2 ^ i) ∧ Near q (k 1) ∧ Near q (k 2) := by
  simp [shellNear]

/-- The free energy of the twist. -/
noncomputable def twistCost (S : CellData C) (L : ℕ) [NeZero L] (T t' α : ℝ) : ℝ :=
  freeEnergyAt T (hamTwist S 3 L t' α) - freeEnergyAt T (hamTwist S 3 L t' 0)

/-- The real numbers in the proof of `shell_weight`. -/
private lemma shell_real {c K₀ K' W Y κ' ϑ s δF t' ℓ q : ℝ} {J : ℝ} (hc : 0 < c) (hK₀ : 0 < K₀)
    (hK1 : 57600 * 36 * K₀ ≤ K') (hK2 : 12 * 57600 * (K₀ + 1) ≤ K')
    (hK3 : 240 ^ 2 * 6 * (1 / c + 1) ≤ K') (hJ : 0 < J) (hℓ : 0 < ℓ) (hYJ : Y = ℓ / J) (hY1 : 1 ≤ Y)
    (hq : 2 ≤ q) (hκ : 0 ≤ κ') (hϑ : 0 ≤ ϑ) (hs : 0 ≤ s) (ht : 0 < t') (hδ : δF ≤ κ' * t' ^ 2 * ℓ)
    (hW : K' * (Real.sqrt (κ' / J) + (Real.sqrt Y + ϑ * Y) / q ^ 2 + s) < W)
    (H : K₀ * (q ^ 4 * s + q ^ 2 * 36) ≤ (q ^ 2 / 240) ^ 2 * Real.sqrt W ^ 2 →
      K₀ * Y / (q ^ 2 / 240 * Real.sqrt W / q ^ 2) ^ 2 *
        (36 / (q ^ 2 * (q ^ 2 / 240 * Real.sqrt W / q ^ 2) ^ 2) + ϑ) + 1 ≤ q ^ 2 →
      c * t' ^ 2 * ℓ ^ 2 * (q ^ 2 / 240 * Real.sqrt W / q ^ 2) ^ 4 / (6 ^ 2 * Y) ≤ δF) : False := by
  have hK' : 0 < K' := lt_of_lt_of_le (by positivity) hK1
  have hq0 : 0 < q := by linarith
  have hY0 : 0 < Y := by linarith
  have hsY : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.2 hY1
  have hsκ : 0 ≤ Real.sqrt (κ' / J) := Real.sqrt_nonneg _
  have p1 : 0 ≤ (Real.sqrt Y + ϑ * Y) / q ^ 2 := by positivity
  have hW0 : 0 < W := lt_of_le_of_lt (by positivity) hW
  have hsW : Real.sqrt W ^ 2 = W := Real.sq_sqrt hW0.le
  have hb : q ^ 2 / 240 * Real.sqrt W / q ^ 2 = Real.sqrt W / 240 := by
    field_simp
  rw [hb] at H
  have hb2 : (Real.sqrt W / 240) ^ 2 = W / 57600 := by
    rw [div_pow, hsW]
    norm_num
  have hb4 : (Real.sqrt W / 240) ^ 4 = (W / 57600) ^ 2 := by
    rw [← hb2]
    ring
  rw [hb2, hb4, hsW] at H
  -- the parts of the lower bound for `W`
  have w1 : K' * Real.sqrt (κ' / J) < W := by
    refine lt_of_le_of_lt ?_ hW
    refine mul_le_mul_of_nonneg_left ?_ hK'.le
    linarith
  have w2 : K' * (Real.sqrt Y / q ^ 2) ≤ W := by
    refine le_trans ?_ hW.le
    refine mul_le_mul_of_nonneg_left ?_ hK'.le
    have h1 : (Real.sqrt Y + ϑ * Y) / q ^ 2 = Real.sqrt Y / q ^ 2 + ϑ * Y / q ^ 2 := add_div _ _ _
    have h2 : 0 ≤ ϑ * Y / q ^ 2 := by positivity
    linarith
  have w3 : K' * (ϑ * Y / q ^ 2) ≤ W := by
    refine le_trans ?_ hW.le
    refine mul_le_mul_of_nonneg_left ?_ hK'.le
    have h1 : (Real.sqrt Y + ϑ * Y) / q ^ 2 = Real.sqrt Y / q ^ 2 + ϑ * Y / q ^ 2 := add_div _ _ _
    have h2 : 0 ≤ Real.sqrt Y / q ^ 2 := by positivity
    linarith
  have w4 : K' * (s + 1 / q ^ 2) ≤ W := by
    refine le_trans ?_ hW.le
    refine mul_le_mul_of_nonneg_left ?_ hK'.le
    have h1 : 1 / q ^ 2 ≤ (Real.sqrt Y + ϑ * Y) / q ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : 0 ≤ ϑ * Y := by positivity
      linarith
    linarith
  have key := H ?_ ?_
  · -- the contradiction
    have h1 : c * t' ^ 2 * ℓ ^ 2 * (W / 57600) ^ 2 / (6 ^ 2 * Y) ≤ κ' * t' ^ 2 * ℓ := key.trans hδ
    have h2 : W ^ 2 ≤ 240 ^ 4 * 36 / c * (κ' / J) := by
      rw [hYJ, div_le_iff₀ (by positivity)] at h1
      have h3 : κ' * t' ^ 2 * ℓ * (6 ^ 2 * (ℓ / J)) = t' ^ 2 * ℓ ^ 2 * (36 * (κ' / J)) := by ring
      have h4 : c * t' ^ 2 * ℓ ^ 2 * (W / 57600) ^ 2 = t' ^ 2 * ℓ ^ 2 * (c * (W / 57600) ^ 2) := by
        ring
      rw [h3, h4] at h1
      have h5 := le_of_mul_le_mul_left h1 (by positivity)
      have h6 : W ^ 2 = 57600 ^ 2 / c * (c * (W / 57600) ^ 2) := by
        field_simp
      rw [h6]
      calc 57600 ^ 2 / c * (c * (W / 57600) ^ 2) ≤ 57600 ^ 2 / c * (36 * (κ' / J)) := by gcongr
        _ = _ := by ring
    have h7 : (K' * Real.sqrt (κ' / J)) ^ 2 < W ^ 2 := pow_lt_pow_left₀ w1 (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h7
    have h8 : 240 ^ 4 * 36 / c ≤ K' ^ 2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hK3 2)
      have h9 : 0 < 1 / c := by positivity
      have h10 : (240 : ℝ) ^ 4 * 36 / c = 240 ^ 4 * 36 * (1 / c) := by ring
      rw [h10]
      nlinarith [sq_nonneg (1 / c)]
    have h11 := mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ κ' / J)
    linarith
  · -- the first condition
    have h1 : 57600 * 36 * K₀ * (s + 1 / q ^ 2) ≤ W :=
      (mul_le_mul_of_nonneg_right hK1 (by positivity)).trans w4
    have h2 : (q ^ 2 / 240) ^ 2 * W = q ^ 4 / 57600 * W := by ring
    rw [h2]
    calc K₀ * (q ^ 4 * s + q ^ 2 * 36) ≤ q ^ 4 / 57600 * (57600 * 36 * K₀ * (s + 1 / q ^ 2)) := by
          have h3 : q ^ 4 / 57600 * (57600 * 36 * K₀ * (s + 1 / q ^ 2)) =
              K₀ * (36 * (q ^ 4 * s) + q ^ 2 * 36) := by
            field_simp
          rw [h3]
          have h4 : 0 ≤ q ^ 4 * s := by positivity
          refine mul_le_mul_of_nonneg_left ?_ hK₀.le
          linarith
      _ ≤ _ := by gcongr
  · -- the second condition
    have h1 : K₀ * Y / (W / 57600) * (36 / (q ^ 2 * (W / 57600))) ≤ q ^ 2 / 4 := by
      have h2 : (12 * 57600 * (K₀ + 1) * (Real.sqrt Y / q ^ 2)) ^ 2 ≤ W ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          ((mul_le_mul_of_nonneg_right hK2 (by positivity)).trans w2) 2
      have h3 : (12 * 57600 * (K₀ + 1) * (Real.sqrt Y / q ^ 2)) ^ 2 =
          144 * 57600 ^ 2 * (K₀ + 1) ^ 2 * Y / q ^ 4 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hY0.le]
        ring
      rw [h3, div_le_iff₀ (by positivity)] at h2
      have h4 : K₀ * Y / (W / 57600) * (36 / (q ^ 2 * (W / 57600))) =
          36 * 57600 ^ 2 * K₀ * Y / (W ^ 2 * q ^ 2) := by
        field_simp
      rw [h4, div_le_iff₀ (by positivity)]
      have h5 : K₀ ≤ (K₀ + 1) ^ 2 := by nlinarith
      have h6 : 144 * 57600 ^ 2 * K₀ * Y ≤ 144 * 57600 ^ 2 * (K₀ + 1) ^ 2 * Y := by gcongr
      have h7 : q ^ 2 / 4 * (W ^ 2 * q ^ 2) = W ^ 2 * q ^ 4 / 4 := by ring
      rw [h7]
      linarith
    have h2 : K₀ * Y / (W / 57600) * ϑ ≤ q ^ 2 / 4 := by
      have h3 : 12 * 57600 * (K₀ + 1) * (ϑ * Y / q ^ 2) ≤ W :=
        (mul_le_mul_of_nonneg_right hK2 (by positivity)).trans w3
      have h4 : 12 * 57600 * (K₀ + 1) * (ϑ * Y / q ^ 2) = 12 * 57600 * (K₀ + 1) * (ϑ * Y) / q ^ 2 := by
        ring
      rw [h4, div_le_iff₀ (by positivity)] at h3
      have h5 : K₀ * Y / (W / 57600) * ϑ = 57600 * K₀ * (ϑ * Y) / W := by
        field_simp
      rw [h5, div_le_iff₀ hW0]
      have h6 : 0 ≤ ϑ * Y := by positivity
      have h7 : 0 ≤ K₀ * (ϑ * Y) := by positivity
      nlinarith
    have h3 : 4 ≤ q ^ 2 := by nlinarith
    rw [mul_add]
    linarith

/-- **Equation (shell).** The weight of a shell of wave vectors near the axis. -/
theorem shell_weight (G : GoodCell S) (Cν : ℝ) :
    ∃ K > 0, ∃ t₁ > 0, t₁ ≤ 1 ∧ ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → ∀ t' μ T α : ℝ,
      0 < t' → t' ≤ t₁ → |μ| ≤ Cν * t' ^ 2 → 0 < T → T ≤ t' ^ 2 → |α| ≤ Real.pi / (2 * L) →
        ∃ s : ℕ → ℝ, (∀ i, 0 ≤ s i) ∧
          (∀ n : ℕ, (∀ i < n, 2 * 2 ^ i ≤ L) → ∑ i ∈ Finset.range n, s i ≤ K * t' ^ 2) ∧
          ∀ (i q : ℕ) (κ' : ℝ), 2 * 2 ^ i ≤ L → 2 ≤ q → q ≤ L → 0 ≤ κ' →
            twistCost (S.shift μ) L T t' α ≤ κ' * t' ^ 2 * L →
            ((L : ℝ) ^ 3)⁻¹ * ∑ k ∈ shellNear L i q, pairWeight G T t' μ α k ≤
              K * (Real.sqrt (κ' / 2 ^ i) +
                (Real.sqrt (L / 2 ^ i) + T / t' ^ 2 * (L / 2 ^ i)) / (q : ℝ) ^ 2 + s i) := by
  obtain ⟨c, hc, K₀, hK₀, t₁, ht₁, ht₁1, hgain⟩ := barrier_gain G Cν (Cv := 36) (by norm_num)
  obtain ⟨K', hK1, hK2, hK3, hK4⟩ : ∃ K' : ℝ, 57600 * 36 * K₀ ≤ K' ∧ 12 * 57600 * (K₀ + 1) ≤ K' ∧
      240 ^ 2 * 6 * (1 / c + 1) ≤ K' ∧ 7200 * K₀ ≤ K' := by
    have h1 : 0 < 1 / c := by positivity
    exact ⟨57600 * 36 * K₀ + 12 * 57600 * (K₀ + 1) + 240 ^ 2 * 6 * (1 / c + 1), by linarith,
      by linarith, by linarith, by linarith⟩
  have hK'0 : 0 < K' := lt_of_lt_of_le (by positivity) hK1
  refine ⟨K', hK'0, t₁, ht₁, ht₁1, ?_⟩
  intro L _ hL hL4 t' μ T α ht ht1 hμ hT hT1 hα
  obtain ⟨e, he0, hesum, hmain⟩ := hgain L hL hL4 t' μ T α ht ht1 hμ hT hT1
  have hLpos : (0 : ℝ) < L := Lpos
  set u : ℕ → ZMod L → ℂ := fun i => srcCoeff 0 α (tent (ell L i)) with hu
  refine ⟨fun i => ∑ k : Torus 3 L, (‖fhat1 (u i) (k 0)‖ ^ 2 + ‖fhat1 (u i) (-k 0)‖ ^ 2) * e k,
    fun i => Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (he0 k), ?_, ?_⟩
  · -- the sum over the shells
    intro n hn
    have hκ : ∀ κ : ZMod L, ∑ i ∈ Finset.range n, ‖fhat1 (u i) κ‖ ^ 2 ≤ 3600 := by
      intro κ
      have hm : (0 : ℝ) < max (kabs κ : ℝ) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      refine (Finset.sum_le_sum fun i hi =>
        shell_le hα (hn i (Finset.mem_range.1 hi)) κ).trans ?_
      rw [← Finset.mul_sum]
      have := sum_min_sq_le hm n
      linarith
    rw [Finset.sum_comm]
    calc ∑ k : Torus 3 L, ∑ i ∈ Finset.range n,
          (‖fhat1 (u i) (k 0)‖ ^ 2 + ‖fhat1 (u i) (-k 0)‖ ^ 2) * e k
        ≤ ∑ k : Torus 3 L, 7200 * e k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← Finset.sum_mul, Finset.sum_add_distrib]
          refine mul_le_mul_of_nonneg_right ?_ (he0 k)
          have h1 := hκ (k 0)
          have h2 := hκ (-k 0)
          linarith
      _ ≤ 7200 * (K₀ * t' ^ 2) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hesum (by norm_num)
      _ ≤ K' * t' ^ 2 := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hK4 (sq_nonneg _)
  · intro i q κ' hi hq hqL hκ' hcost
    by_contra hcon
    have hW := not_le.1 hcon
    have hJ : (0 : ℝ) < 2 ^ i := by positivity
    have hJL : (2 : ℝ) * 2 ^ i ≤ L := by exact_mod_cast hi
    have hY1 : 1 ≤ (L : ℝ) / 2 ^ i := by
      rw [le_div_iff₀ hJ]
      linarith
    have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : (0 : ℝ) < q := by linarith
    have hell1 : 1 ≤ ell L i := Nat.le_add_left 1 _
    have hϑ : 0 ≤ T / t' ^ 2 := by positivity
    have hcard : ((squareLines L q).card : ℝ) = (q : ℝ) ^ 2 := by
      rw [card_squareLines hqL]
      push_cast
      rfl
    have hW0 : 0 < ((L : ℝ) ^ 3)⁻¹ * ∑ k ∈ shellNear L i q, pairWeight G T t' μ α k := by
      refine lt_of_le_of_lt (mul_nonneg hK'0.le ?_) hW
      have h1 : 0 ≤ ∑ k : Torus 3 L, (‖fhat1 (u i) (k 0)‖ ^ 2 + ‖fhat1 (u i) (-k 0)‖ ^ 2) * e k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (he0 k)
      have h2 : 0 ≤ (Real.sqrt (L / 2 ^ i) + T / t' ^ 2 * (L / 2 ^ i)) / (q : ℝ) ^ 2 := by
        positivity
      have h3 := Real.sqrt_nonneg (κ' / 2 ^ i)
      exact add_nonneg (add_nonneg h3 h2) h1
    refine shell_real (Y := L / 2 ^ i) hc hK₀ hK1 hK2 hK3 hJ hLpos rfl hY1 hqr hκ' hϑ
      (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (he0 k)) ht hcost hW ?_
    intro H1 H2
    have hv : ∑ r, ‖u i r‖ ≤ 6 := by
      refine (sum_srcCoeff_tent_le hell1 α).trans ?_
      have h1 : (ell L i : ℝ) ≤ L := by exact_mod_cast ell_le_L hi
      have h2 : |α| * ell L i ≤ Real.pi / 2 := by
        calc |α| * ell L i ≤ Real.pi / (2 * L) * L := by gcongr
          _ = _ := by field_simp
      have h3 := Real.pi_lt_d2
      linarith
    have hv0 : 0 ≤ ∑ r, ‖u i r‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hw : ∑ r, ‖u i r‖ ^ 2 ≤ 36 := by
      refine (Finset.sum_sq_le_sq_sum_of_nonneg fun r _ => norm_nonneg (u i r)).trans ?_
      calc (∑ r, ‖u i r‖) ^ 2 ≤ 6 ^ 2 := pow_le_pow_left₀ hv0 hv 2
        _ = 36 := by norm_num
    have hbox : ∀ κ : ZMod L, ‖boxSum q κ‖ ≤ q := norm_boxSum_le q
    have hfh : ∀ k : Torus 3 L, ‖fhat (lineFun (u i) (squareLines L q)) k‖ ^ 2 ≤
        (q : ℝ) ^ 4 * ‖fhat1 (u i) (k 0)‖ ^ 2 := by
      intro k
      rw [fhat_square hqL]
      have h1 : ‖boxSum q (k 1)‖ * ‖boxSum q (k 2)‖ ≤ q * q :=
        mul_le_mul (hbox _) (hbox _) (norm_nonneg _) hq0.le
      calc (‖fhat1 (u i) (k 0)‖ * (‖boxSum q (k 1)‖ * ‖boxSum q (k 2)‖)) ^ 2
          ≤ (‖fhat1 (u i) (k 0)‖ * (q * q)) ^ 2 := by gcongr
        _ = _ := by ring
    have hge : ∀ k : Torus 3 L, 2 ^ i ≤ kabs (k 0) → kabs (k 0) < 2 * 2 ^ i → Near q (k 1) →
        Near q (k 2) → (q : ℝ) ^ 2 / 240 ≤ ‖fhat (lineFun (u i) (squareLines L q)) k‖ := by
      intro k h1 h2 h3 h4
      rw [fhat_square hqL]
      have h5 := shell_ge hα h1 h2
      calc (q : ℝ) ^ 2 / 240 = 1 / 60 * (q / 2 * (q / 2)) := by ring
        _ ≤ _ := by
          refine mul_le_mul h5 (mul_le_mul h3.le_boxSum h4.le_boxSum (by positivity)
            (norm_nonneg _)) (by positivity) (norm_nonneg _)
    have key := hmain (tent (ell L i)) (squareLines L q) (shellNear L i q) ((q : ℝ) ^ 2 / 240) 6 36
      (L / 2 ^ i) (Real.sqrt (((L : ℝ) ^ 3)⁻¹ * ∑ k ∈ shellNear L i q, pairWeight G T t' μ α k))
      (by positivity) (Real.sqrt_pos.2 hW0) ?_ (Real.sq_sqrt hW0.le).le hv hw ?_ (by linarith) ?_ ?_
    · rw [hcard] at key
      exact key
    · intro k hk
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_shellNear.1 hk
      refine ⟨hge k h1 h2 h3 h4, hge (-k) ?_ ?_ ?_ ?_⟩
      · rw [Pi.neg_apply, kabs_neg]
        exact h1
      · rw [Pi.neg_apply, kabs_neg]
        exact h2
      · exact h3.neg
      · exact h4.neg
    · exact (sum_tent_sq_le hell1 (ell_le_L hi)).trans (ell_le hi)
    · refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (le_of_eq (by rw [hcard]))) hK₀.le) H1
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_assoc, mul_add]
      refine mul_le_mul_of_nonneg_right (add_le_add (hfh k) ?_) (he0 k)
      exact hfh (-k)
    · rw [hcard]
      exact H2

/-! ### The wave vector zero -/

/-- The real numbers in the proof of `zero_weight`. -/
private lemma zero_real {K₀ w₀ r ϑ β ℓ θ2 : ℝ} (hK₀ : 0 < K₀) (hw₀ : 0 < w₀) (hr : r ^ 2 = w₀)
    (hϑ : 0 ≤ ϑ) (hβ : 0 < β) (hℓ : 4 ≤ ℓ) (hθ : 0 < θ2) (h : θ2 ≤ (β * ℓ) ^ 2)
    (hK : 2 * K₀ / w₀ * (1 / w₀ + 1) * (ϑ / ℓ + 1 / ℓ ^ 4) ≤ θ2) :
    K₀ * ℓ / (β * ℓ ^ 3 * r / ℓ ^ 2) ^ 2 *
      (β ^ 2 * ℓ / (ℓ ^ 2 * (β * ℓ ^ 3 * r / ℓ ^ 2) ^ 2) + ϑ) + 1 ≤ ℓ ^ 2 := by
  have hℓ0 : 0 < ℓ := by linarith
  have h1 : (β * ℓ ^ 3 * r / ℓ ^ 2) ^ 2 = (β * ℓ) ^ 2 * w₀ := by
    rw [← hr]
    field_simp
  rw [h1]
  have h5 : β ^ 2 * ℓ / (ℓ ^ 2 * ((β * ℓ) ^ 2 * w₀)) = 1 / (ℓ ^ 3 * w₀) := by
    field_simp
  rw [h5]
  have h6 : K₀ * ℓ / ((β * ℓ) ^ 2 * w₀) * (1 / (ℓ ^ 3 * w₀) + ϑ) ≤ ℓ ^ 2 / 2 := by
    calc K₀ * ℓ / ((β * ℓ) ^ 2 * w₀) * (1 / (ℓ ^ 3 * w₀) + ϑ)
        ≤ K₀ * ℓ / (θ2 * w₀) * (1 / (ℓ ^ 3 * w₀) + ϑ) := by gcongr
      _ = ℓ ^ 2 / 2 * (2 * K₀ / w₀ * (1 / w₀ * (1 / ℓ ^ 4) + ϑ / ℓ) / θ2) := by
        field_simp
      _ ≤ ℓ ^ 2 / 2 * 1 := by
        refine mul_le_mul_of_nonneg_left ((div_le_one hθ).2 (le_trans ?_ hK)) (by positivity)
        rw [mul_assoc (2 * K₀ / w₀)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h7 : 0 ≤ 1 / w₀ * (ϑ / ℓ) := by positivity
        have h8 : 0 ≤ 1 / ℓ ^ 4 := by positivity
        linarith
      _ = _ := mul_one _
  nlinarith

/-- The weight at the wave vector zero costs a free energy of the order `t'² θ² L`. -/
theorem zero_weight (G : GoodCell S) (Cν : ℝ) {w₀ : ℝ} (hw₀ : 0 < w₀) :
    ∃ c > 0, ∃ K > 0, ∃ t₁ > 0, ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → L₁ ≤ L →
      ∀ t' μ T θ : ℝ, 0 < t' → t' ≤ t₁ → |μ| ≤ Cν * t' ^ 2 → 0 < T → T ≤ t' ^ 2 →
        |θ| ≤ Real.pi / 2 → K * (T / t' ^ 2 / L + 1 / (L : ℝ) ^ 4) ≤ θ ^ 2 →
          w₀ ≤ ((L : ℝ) ^ 3)⁻¹ * pairWeight G T t' μ (θ / L) (0 : Torus 3 L) →
            c * t' ^ 2 * θ ^ 2 * L ≤ twistCost (S.shift μ) L T t' (θ / L) := by
  obtain ⟨c, hc, K₀, hK₀, t₁, ht₁, ht₁1, hgain⟩ := barrier_gain G Cν (Cv := 36) (by norm_num)
  refine ⟨c * w₀ ^ 2, by positivity, 2 * K₀ / w₀ * (1 / w₀ + 1), by positivity,
    min t₁ (w₀ / (4 * K₀ ^ 2 + w₀)), by positivity, ⌈2 * K₀ / w₀⌉₊, ?_⟩
  intro L _ hL hL4 hL₁ t' μ T θ ht ht1 hμ hT hT1 hθ hθK hw
  have ht1' : t' ≤ t₁ := ht1.trans (min_le_left _ _)
  have htw : t' * (4 * K₀ ^ 2 + w₀) ≤ w₀ := by
    have h1 := ht1.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h1
  have hLpos : (0 : ℝ) < L := Lpos
  have hLr : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hLK : 2 * K₀ / w₀ ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast hL₁)
  obtain ⟨e, he0, hesum, hmain⟩ := hgain L hL hL4 t' μ T (θ / L) ht ht1' hμ hT hT1
  clear hgain
  have hϑ : 0 ≤ T / t' ^ 2 := by positivity
  set α : ℝ := θ / L with hα
  have hαθ : |α| * L = |θ| := by
    rw [hα, abs_div, abs_of_pos hLpos]
    field_simp
  -- the size of `u`
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 2 * |Real.sin α| := ⟨_, rfl⟩
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hβθ : |θ| ≤ β * L := by
    have h1 : |α| ≤ Real.pi / 2 := by
      rw [hα, abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos]
      nlinarith [abs_nonneg θ]
    have h2 := Real.mul_abs_le_abs_sin h1
    have h3 : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg α)
    have h5 : |α| ≤ β := by
      rw [hβ]
      linarith
    rw [← hαθ]
    exact mul_le_mul_of_nonneg_right h5 hLpos.le
  have hθ0 : 0 < |θ| := by
    refine abs_pos.2 fun h => ?_
    rw [h] at hθK
    have h8 : 0 < 2 * K₀ / w₀ * (1 / w₀ + 1) * (T / t' ^ 2 / L + 1 / (L : ℝ) ^ 4) := by positivity
    rw [zero_pow two_ne_zero] at hθK
    exact absurd h8 (not_lt.2 hθK)
  have hβpos : 0 < β := by
    refine (mul_pos_iff_of_pos_right hLpos).1 (hθ0.trans_le hβθ)
  have hβle : β * L ≤ 6 := by
    have h1 : |Real.sin α| ≤ |α| := Real.abs_sin_le_abs
    calc β * L ≤ 2 * |α| * L := by
          rw [hβ]
          gcongr
      _ = 2 * |θ| := by rw [mul_assoc, hαθ]
      _ ≤ 6 := by linarith
  have hu : ∀ r : ZMod L, ‖srcCoeff 0 α (fun _ => 1) r‖ = β := by
    intro r
    have h1 : srcCoeff 0 α (fun _ => 1) r = -(2 * Complex.I) * (Real.sin α : ℂ) := by
      unfold srcCoeff
      have h2 : -(Complex.I * (α : ℂ)) = (-α : ℂ) * Complex.I := by ring
      have h3 : Complex.I * (α : ℂ) = (α : ℂ) * Complex.I := by ring
      rw [h2, h3, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_sin]
      push_cast
      ring
    rw [h1, norm_mul, norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, hβ]
    norm_num
  have hcardZ : ((Finset.univ : Finset (ZMod L × ZMod L)).card : ℝ) = (L : ℝ) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have hcardT : (Finset.univ : Finset (Torus 3 L)).card = L ^ 3 := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hcardL : (Finset.univ : Finset (ZMod L)).card = L := by rw [Finset.card_univ, ZMod.card]
  obtain ⟨f, hf⟩ : ∃ f : Torus 3 L → ℂ, f = lineFun (srcCoeff 0 α fun _ => 1) Finset.univ := ⟨_, rfl⟩
  have hfx : ∀ x, ‖f x‖ = β := by
    intro x
    rw [hf]
    unfold lineFun
    rw [ite_eq_left (Finset.mem_univ _)]
    exact hu _
  have hfle : ∀ k, ‖fhat f k‖ ≤ β * L ^ 3 := by
    intro k
    refine (norm_fhat_le f k).trans (le_of_eq ?_)
    simp only [hfx, Finset.sum_const, hcardT, nsmul_eq_mul]
    push_cast
    ring
  have hfconst : ∀ x y, f x = f y := by
    intro x y
    rw [hf]
    unfold lineFun srcCoeff
    simp
  have hf0 : ‖fhat f 0‖ = β * L ^ 3 := by
    have h1 : fhat f 0 = (L : ℂ) ^ 3 * f 0 := by
      unfold fhat
      have h2 : ∀ x : Torus 3 L, f x * starRingEnd ℂ (chr 0 x) = f 0 := by
        intro x
        have h3 : chr (0 : Torus 3 L) x = 1 := by
          unfold chr
          simp [ee]
        rw [h3, map_one, mul_one, hfconst x 0]
      simp only [h2, Finset.sum_const, hcardT, nsmul_eq_mul]
      push_cast
      rfl
    rw [h1, norm_mul, hfx, norm_pow, Complex.norm_natCast]
    ring
  have hsqw : Real.sqrt w₀ ^ 2 = w₀ := Real.sq_sqrt hw₀.le
  have key := hmain (fun _ => 1) Finset.univ {0} (β * L ^ 3) (β * L) (β ^ 2 * L) L (Real.sqrt w₀)
    (by positivity) (Real.sqrt_pos.2 hw₀) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the conclusion
    rw [hcardZ] at key
    refine le_trans ?_ key
    have h1 : β * (L : ℝ) ^ 3 * Real.sqrt w₀ / (L : ℝ) ^ 2 = β * L * Real.sqrt w₀ := by
      field_simp
    have h2 : (β * L * Real.sqrt w₀) ^ 4 = (β * L) ^ 4 * w₀ ^ 2 := by
      have h9 : Real.sqrt w₀ ^ 4 = w₀ ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hsqw]
      rw [mul_pow, h9]
    rw [h1, h2]
    have h3 : c * t' ^ 2 * (L : ℝ) ^ 2 * ((β * L) ^ 4 * w₀ ^ 2) / ((β * L) ^ 2 * L) =
        c * w₀ ^ 2 * t' ^ 2 * (β * L) ^ 2 * L := by
      field_simp
    rw [h3]
    have h4 : θ ^ 2 ≤ (β * L) ^ 2 := by
      rw [← sq_abs θ]
      exact pow_le_pow_left₀ (abs_nonneg _) hβθ 2
    gcongr
  · intro k hk
    rw [Finset.mem_singleton] at hk
    rw [hk, neg_zero, ← hf, hf0]
    exact ⟨le_rfl, le_rfl⟩
  · rw [Finset.sum_singleton, hsqw]
    exact hw
  · simp only [hu, Finset.sum_const, hcardL, nsmul_eq_mul]
    exact (mul_comm _ _).le
  · simp only [hu, Finset.sum_const, hcardL, nsmul_eq_mul]
    exact (mul_comm _ _).le
  · simp [hcardL]
  · have h1 : (β * L) ^ 2 ≤ 6 ^ 2 := pow_le_pow_left₀ (by positivity) hβle 2
    linarith
  · -- the first condition
    rw [← hf, hcardZ, hsqw]
    have h1 : ∑ k, (‖fhat f k‖ ^ 2 + ‖fhat f (-k)‖ ^ 2) * e k ≤
        2 * (β * L ^ 3) ^ 2 * (K₀ * t' ^ 2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hesum (by positivity))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (he0 k)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hfle k) 2
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (hfle (-k)) 2
      linarith
    have ht2 : t' ^ 2 ≤ t' := by
      have : t' ≤ 1 := ht1'.trans ht₁1
      nlinarith
    have h4 : 2 * K₀ ^ 2 * t' ^ 2 ≤ w₀ / 2 := by nlinarith [sq_nonneg K₀]
    have h5 : K₀ ≤ w₀ / 2 * L ^ 3 := by
      have h6 : 2 * K₀ ≤ L * w₀ := by rwa [div_le_iff₀ hw₀] at hLK
      have h7 : (L : ℝ) ≤ L ^ 3 := by nlinarith [mul_pos hLpos hLpos]
      nlinarith
    calc K₀ * (∑ k, (‖fhat f k‖ ^ 2 + ‖fhat f (-k)‖ ^ 2) * e k + (L : ℝ) ^ 2 * (β ^ 2 * L))
        ≤ K₀ * (2 * (β * L ^ 3) ^ 2 * (K₀ * t' ^ 2) + (L : ℝ) ^ 2 * (β ^ 2 * L)) := by gcongr
      _ = (β * L ^ 3) ^ 2 * (2 * K₀ ^ 2 * t' ^ 2) + β ^ 2 * (L : ℝ) ^ 3 * K₀ := by ring
      _ ≤ (β * L ^ 3) ^ 2 * (w₀ / 2) + β ^ 2 * (L : ℝ) ^ 3 * (w₀ / 2 * L ^ 3) := by gcongr
      _ = _ := by ring
  · -- the second condition
    rw [hcardZ]
    have h4 : θ ^ 2 ≤ (β * L) ^ 2 := by
      rw [← sq_abs θ]
      exact pow_le_pow_left₀ (abs_nonneg _) hβθ 2
    have hθ2 : 0 < θ ^ 2 := by
      rw [← sq_abs θ]
      exact pow_pos hθ0 2
    exact zero_real hK₀ hw₀ hsqw hϑ hβpos hLr hθ2 h4 hθK

end MeissnerFlux.Barrier
