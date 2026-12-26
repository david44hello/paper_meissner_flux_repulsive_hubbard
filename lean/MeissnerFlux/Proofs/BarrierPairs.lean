-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Sources
public import MeissnerFlux.Proofs.BarrierComm

/-!
# The operators of the windows on the doublets (Lemma 6.3 for Section 12)
-/

@[expose] public section

namespace MeissnerFlux.Barrier

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {L : ℕ} [NeZero L] {C : Type} [Fintype C] {S : CellData C}

/-- The splitting `p_x = a P_x^- + X_x + X'_x + E_x`: the operator `X_x` excites the cell `x`, the
operator `X'_x` vanishes unless the cell is excited, and `E_x` is small. -/
structure PairSplit (G : GoodCell S) (R a t' μ α : ℝ) (p X X' E : Torus 3 L → Op (Mode 3 L C)) :
    Prop where
  eq : ∀ x, p x = (a : ℂ) • pairMin G x + X x + X' x + E x
  gr : ∀ x, IsGr (totalNum 3 L C) (-2) (p x)
  norm_X : ∀ x, ‖X x‖ ≤ R
  norm_X' : ∀ x, ‖X' x‖ ≤ R
  norm_E : ∀ x, ‖E x‖ ≤ R * t'
  comm_X : ∀ x y, x ≠ y → Commute (X x) (pairMin G y) ∧ Commute (X x) (pairMin G y)ᴴ
  comm_X' : ∀ x y, x ≠ y → Commute (X' x) (pairMin G y) ∧ Commute (X' x) (pairMin G y)ᴴ
  small_X : ∀ T, 0 ≤ T → T ≤ t' ^ 2 → ∀ x,
    (thermal T (hamTwist (S.shift μ) 3 L t' α) (X x * (X x)ᴴ)).re ≤ R * t' ^ 2
  small_X' : ∀ T, 0 ≤ T → T ≤ t' ^ 2 → ∀ x,
    (thermal T (hamTwist (S.shift μ) 3 L t' α) ((X' x)ᴴ * X' x)).re ≤ R * t' ^ 2

theorem fSum_pos (S : CellData C) : 0 < fSum S := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 S.f_ne_zero
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hi
  unfold fSum
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun k _ => abs_nonneg _) ⟨k, Finset.mem_univ _, ?_⟩⟩
  exact abs_pos.2 hk

theorem twist_zero (d L : ℕ) [NeZero d] : twist d L 0 = 0 := by
  funext b
  simp [twist]

section Left

variable (G : GoodCell S) {T : ℝ} {H : Op (Mode 3 L C)}

/-- `⟨(W Q_x)† (W Q_x)⟩ ≤ ‖W‖² ⟨Q_x⟩`. -/
private lemma exc_sq_le (hH : H.IsHermitian) (x : Torus 3 L) (W : CellOp C) :
    (thermal T H ((cellMap S x (W * G.bar_exc))ᴴ * cellMap S x (W * G.bar_exc))).re ≤
      ‖W‖ ^ 2 * (thermal T H (excited G x)).re := by
  have h1 : (cellMap S x G.bar_exc)ᴴ * cellMap S x G.bar_exc = excited G x := by
    rw [← cellMap_adj, ← map_mul, G.bar_exc_adj, G.bar_exc_mul_exc]
    rfl
  have h2 := thermal_sq_mul_le hH T (cellMap S x W) (cellMap S x G.bar_exc)
  rwa [h1, norm_cellMap, ← map_mul] at h2

/-- An operator with the projection `Q_x` on the right or on the left. -/
private lemma lowOp_small (hH : H.IsHermitian) (x : Torus 3 L) (q : CellOp C) :
    (eps x = 1 →
      (thermal T H (lowOp S x (G.bar_exc * q) * (lowOp S x (G.bar_exc * q))ᴴ)).re ≤
          ‖q‖ ^ 2 * (thermal T H (excited G x)).re ∧
        (thermal T H ((lowOp S x (G.proj * q * G.bar_exc))ᴴ * lowOp S x (G.proj * q * G.bar_exc))).re ≤
          ‖G.proj * q‖ ^ 2 * (thermal T H (excited G x)).re) ∧
    (eps x ≠ 1 →
      (thermal T H (lowOp S x (G.proj * q * G.bar_exc) * (lowOp S x (G.proj * q * G.bar_exc))ᴴ)).re ≤
          ‖G.proj * q‖ ^ 2 * (thermal T H (excited G x)).re ∧
        (thermal T H ((lowOp S x (G.bar_exc * q))ᴴ * lowOp S x (G.bar_exc * q))).re ≤
          ‖q‖ ^ 2 * (thermal T H (excited G x)).re) := by
  have e1 : (G.bar_exc * q)ᴴ = qᴴ * G.bar_exc := by rw [Matrix.conjTranspose_mul, G.bar_exc_adj]
  have hn : ‖qᴴ‖ = ‖q‖ := Matrix.l2_opNorm_conjTranspose q
  constructor
  · intro hx
    have h1 := exc_sq_le (T := T) G hH x qᴴ
    have h2 := exc_sq_le (T := T) G hH x (G.proj * q)
    unfold lowOp
    rw [ite_eq_left hx, ite_eq_left hx]
    refine ⟨?_, h2⟩
    rw [hn, ← e1, cellMap_adj, Matrix.conjTranspose_conjTranspose] at h1
    exact h1
  · intro hx
    have h1 := exc_sq_le (T := T) G hH x qᴴ
    have h2 := exc_sq_le (T := T) G hH x (G.proj * q)
    unfold lowOp
    rw [ite_eq_right hx, ite_eq_right hx]
    simp only [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    constructor
    · rw [cellMap_adj, Matrix.conjTranspose_conjTranspose]
      exact h2
    · rw [hn, ← e1] at h1
      exact h1

end Left

private lemma div_le_of_half_le {K s s₁ : ℝ} (hK : 0 < K) (hs₁ : 0 < s₁) (hs : s₁ / 2 ≤ s) :
    K / s ≤ 2 * K / s₁ := by
  have hspos : 0 < s := by linarith
  rw [div_le_div_iff₀ hspos hs₁]
  have h := mul_le_mul_of_nonneg_left hs hK.le
  linarith

/-- **Lemma 6.3 and the operators of the windows.** All constants depend only on the cell. -/
theorem exists_pair_split (G : GoodCell S) (Cν : ℝ) :
    ∃ s₁ > 0, s₁ ≤ 1 / 2 ∧ ∃ a₀ > 0, ∃ R > 0, ∃ g₀ > 0, ∃ C₆ > 0, ∃ C₇ > 0, ∃ c₀ > 0, ∃ t₁ > 0,
      t₁ ≤ 1 ∧ ∀ s : ℝ, s₁ / 2 ≤ s → s ≤ s₁ → ∃ a : ℝ, a₀ ≤ |a| ∧
        ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → ∀ t' μ α : ℝ, 0 < t' → t' ≤ t₁ →
          |μ| ≤ Cν * t' ^ 2 → ∃ (p X X' E : Torus 3 L → Op (Mode 3 L C)) (g : ℝ),
            g₀ * t' ≤ g ∧ PairSplit G R a t' μ α p X X' E ∧
            ∀ (n : ℕ) (Z : Finset (Torus 3 L)) (y : ZMod L → ℝ), 2 ≤ n →
              (∀ x, x + unitVec 0 ∈ Z ↔ x ∈ Z) →
              C₇ * t' * ∑ x ∈ Z, ‖srcCoeff 0 α y (x 0)‖ ≤ c₀ →
              C₇ ^ 2 * t' ^ 2 * ∑ x ∈ Z, y (x 0) ^ 2 ≤ c₀ →
              freeEnergyAt (1 / (n * s)) (hamTwist (S.shift μ) 3 L t' α) -
                  freeEnergyAt (1 / (n * s)) (hamTwist (S.shift μ) 3 L t' α -
                    (g : ℂ) • srcOp p Z (srcCoeff 0 α y)) ≤
                C₆ * ∑ x ∈ Z, y (x 0) ^ 2 + (Z.card : ℝ) / (L : ℝ) ^ 3 *
                  (freeEnergyAt (1 / (n * s)) (hamTwist (S.shift μ) 3 L t' α) -
                    freeEnergyAt (1 / (n * s)) (hamTwist (S.shift μ) 3 L t' 0)) := by
  obtain ⟨s₀, hs₀, c₀, hc₀, K, hK, hs₀1, hsrc⟩ :=
    exists_sources (d := 3) (by norm_num) S.kappa S.f (cellNorm S)
  obtain ⟨sa, hsa, b₀, hb₀, hamp⟩ := G.bar_exists_amplitude K
  obtain ⟨Ke, hKe, te, hte, hexc⟩ := excited_le G 3 Cν
  have hf := fSum_pos S
  set s₁ : ℝ := min (min s₀ sa) (1 / 2) with hs₁
  have hs₁pos : 0 < s₁ := by positivity
  set Rq : ℝ := ‖cellPair S‖ + K with hRq
  have hRqpos : 0 < Rq := by positivity
  set cD : ℝ := ‖G.proj‖ with hcD
  set cQ : ℝ := ‖G.bar_exc‖ with hcQ
  have hcD0 : 0 ≤ cD := norm_nonneg _
  have hcQ0 : 0 ≤ cQ := norm_nonneg _
  set R : ℝ := cQ * Rq + cD * Rq * cQ + K * (1 + |Cν|) + Rq ^ 2 * Ke + (cD * Rq) ^ 2 * Ke with hR
  have hC : 0 < 1 / (4 * fSum S) := by positivity
  refine ⟨s₁, hs₁pos, min_le_right _ _, b₀ * (s₁ / 2) ^ 2, by positivity, R, by positivity,
    1 / (4 * fSum S), hC, 2 * K / s₁, by positivity, 1 / (4 * fSum S), hC, c₀, hc₀,
    min te (1 / (|Cν| + 1)), by positivity, ?_, ?_⟩
  · refine (min_le_right _ _).trans ((div_le_one (by positivity)).2 ?_)
    linarith [abs_nonneg Cν]
  intro s hs hs'
  have hspos : 0 < s := by linarith
  have hss₀ : s ≤ s₀ := hs'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hssa : s ≤ sa := hs'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs1 : s ≤ 1 := hss₀.trans hs₀1
  obtain ⟨q, hqgr, hqreal, hqn, hq⟩ := hsrc S rfl rfl le_rfl s hspos hss₀
  have hqgr' : IsGr (cellNum C) (-2) q := by
    unfold IsGr
    rw [hqgr]
    push_cast
    rfl
  have hqe : IsEvenOp q := isEvenOp_of_gr (-1) (by norm_num) hqgr'
  have hqR : ‖q‖ ≤ Rq := by
    have h1 : ‖q‖ ≤ ‖((s ^ 2 : ℝ) : ℂ) • cellPair S‖ + ‖q - ((s ^ 2 : ℝ) : ℂ) • cellPair S‖ := by
      have := norm_add_le (((s ^ 2 : ℝ) : ℂ) • cellPair S) (q - ((s ^ 2 : ℝ) : ℂ) • cellPair S)
      rwa [add_sub_cancel] at this
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg s)] at h1
    have h2 : s ^ 2 ≤ 1 := pow_le_one₀ hspos.le hs1
    have h3 : s ^ 3 ≤ 1 := pow_le_one₀ hspos.le hs1
    have h4 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (cellPair S))
    have h5 := mul_le_mul_of_nonneg_left h3 hK.le
    linarith
  set a : ℝ := (matElt G.p q G.o).re with ha
  have haeq : matElt G.p q G.o = (a : ℂ) :=
    (Complex.conj_eq_iff_re.1 (matElt_conj hqreal G.p G.o)).symm
  refine ⟨a, ?_, ?_⟩
  · have h1 := hamp s hspos hssa q hqn
    rw [haeq, Complex.norm_real, Real.norm_eq_abs] at h1
    refine le_trans ?_ h1
    gcongr
  intro L _ hL hL4 t' μ α ht ht1 hμ
  have hte' : t' ≤ te := ht1.trans (min_le_left _ _)
  have htC : t' * (|Cν| + 1) ≤ 1 := by
    have h1 := ht1.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h1
  have ht1' : t' ≤ 1 := by nlinarith [abs_nonneg Cν]
  have hμC : |μ| ≤ |Cν| * t' ^ 2 :=
    hμ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have hμ1 : |μ| ≤ 1 := by
    have h1 : t' ^ 2 ≤ t' := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg Cν)
    linarith
  obtain ⟨p, -, hpgr, hpE, hpn⟩ := hq L hL hL4 t' 0 μ α ht ht1' le_rfl zero_le_one hμ1
  have hpgr' : ∀ x, IsGr (totalNum 3 L C) (-2) (p x) := by
    intro x
    unfold IsGr
    rw [hpgr rfl x]
    push_cast
    rfl
  set X : Torus 3 L → Op (Mode 3 L C) := fun x =>
    if eps x = 1 then lowOp S x (G.bar_exc * q) else lowOp S x (G.proj * q * G.bar_exc) with hX
  set X' : Torus 3 L → Op (Mode 3 L C) := fun x =>
    if eps x = 1 then lowOp S x (G.proj * q * G.bar_exc) else lowOp S x (G.bar_exc * q) with hX'
  have hev1 : IsEvenOp (G.bar_exc * q) := by
    refine isEvenOp_of_gr (-1) (z := 0 + -2) (by norm_num) (G.bar_isGr_exc.mul hqgr')
  have hev2 : IsEvenOp (G.proj * q * G.bar_exc) := by
    refine isEvenOp_of_gr (-1) (z := 0 + -2 + 0) (by norm_num)
      ((G.bar_isGr_proj.mul hqgr').mul G.bar_isGr_exc)
  have hevl : IsEvenOp G.bar_lower := isEvenOp_of_gr (-1) (by norm_num) G.bar_isGr_lower
  have hn1 : ‖G.bar_exc * q‖ ≤ cQ * Rq :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hqR hcQ0)
  have hn3 : ‖G.proj * q‖ ≤ cD * Rq :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hqR hcD0)
  have hn2 : ‖G.proj * q * G.bar_exc‖ ≤ cD * Rq * cQ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hn3 hcQ0)
  have hK0 : 0 ≤ K * (1 + |Cν|) := by positivity
  have hR1 : 0 ≤ Rq ^ 2 * Ke := by positivity
  have hR2 : 0 ≤ (cD * Rq) ^ 2 * Ke := by positivity
  have hR3 : 0 ≤ cQ * Rq := by positivity
  have hR4 : 0 ≤ cD * Rq * cQ := by positivity
  refine ⟨p, X, X', fun x => p x - lowOp S x q, t' / (4 * s * fSum S) / s, ?_, ?_, ?_⟩
  · rw [div_div, one_div, inv_mul_eq_div]
    refine div_le_div_of_nonneg_left ht.le (by positivity) ?_
    nlinarith [mul_pos hf hspos, mul_le_mul_of_nonneg_left hs1 hf.le,
      mul_le_mul_of_nonneg_left hs1 (mul_pos hf hspos).le]
  · constructor
    · intro x
      have h1 : lowOp S x q = (a : ℂ) • pairMin G x + X x + X' x := by
        have h2 := G.bar_lower_split hqgr'
        rw [haeq] at h2
        conv_lhs => rw [h2]
        rw [lowOp_add, lowOp_add, lowOp_smul]
        simp only [hX, hX', pairMin]
        split_ifs
        · rfl
        · abel
      rw [← h1]
      abel
    · exact hpgr'
    · intro x
      simp only [hX]
      split_ifs <;> rw [norm_lowOp] <;> linarith
    · intro x
      simp only [hX']
      split_ifs <;> rw [norm_lowOp] <;> linarith
    · intro x
      have h1 := norm_le_of_gr ((hpgr' x).sub (isGr_lowOp S x hqgr'))
      have h2 : p x - lowOp S x q + (p x - lowOp S x q)ᴴ =
          p x + (p x)ᴴ - ((eps x : ℤ) : ℂ) • cellMap S x (q + qᴴ) := by
        rw [← lowOp_add_adj, Matrix.conjTranspose_sub]
        abel
      rw [h2] at h1
      refine (h1.trans (hpE x)).trans ?_
      have h3 : t' ^ 2 ≤ t' := by nlinarith
      have h4 : |μ| ≤ |Cν| * t' := hμC.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
      calc K * (t' + |μ| + 0) ≤ K * (t' + |Cν| * t') := by
            refine mul_le_mul_of_nonneg_left ?_ hK.le
            linarith
        _ = K * (1 + |Cν|) * t' := by ring
        _ ≤ R * t' := by
            refine mul_le_mul_of_nonneg_right ?_ ht.le
            linarith
    · intro x y hxy
      simp only [hX, pairMin]
      split_ifs
      · exact lowOp_commute S hxy hev1 hevl
      · exact lowOp_commute S hxy hev2 hevl
    · intro x y hxy
      simp only [hX', pairMin]
      split_ifs
      · exact lowOp_commute S hxy hev2 hevl
      · exact lowOp_commute S hxy hev1 hevl
    · intro T hT hT1 x
      have hQ := hexc L hL hL4 t' μ T α ht hte' hμ hT hT1 x
      have hH : (hamTwist (S.shift μ) 3 L t' α : Op (Mode 3 L C)).IsHermitian :=
        hamTwist_isHermitian _ _ _
      have h1 := lowOp_small (T := T) G hH x q
      have h2 : ‖q‖ ^ 2 * (Ke * t' ^ 2) ≤ R * t' ^ 2 := by
        have h3 := pow_le_pow_left₀ (norm_nonneg _) hqR 2
        calc ‖q‖ ^ 2 * (Ke * t' ^ 2) ≤ Rq ^ 2 * (Ke * t' ^ 2) := by gcongr
          _ = Rq ^ 2 * Ke * t' ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have h3 : ‖G.proj * q‖ ^ 2 * (Ke * t' ^ 2) ≤ R * t' ^ 2 := by
        have h3 := pow_le_pow_left₀ (norm_nonneg _) hn3 2
        calc ‖G.proj * q‖ ^ 2 * (Ke * t' ^ 2) ≤ (cD * Rq) ^ 2 * (Ke * t' ^ 2) := by gcongr
          _ = (cD * Rq) ^ 2 * Ke * t' ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      simp only [hX]
      split_ifs with hx
      · exact (h1.1 hx).1.trans ((mul_le_mul_of_nonneg_left hQ.2 (sq_nonneg _)).trans h2)
      · exact (h1.2 hx).1.trans ((mul_le_mul_of_nonneg_left hQ.2 (sq_nonneg _)).trans h3)
    · intro T hT hT1 x
      have hQ := hexc L hL hL4 t' μ T α ht hte' hμ hT hT1 x
      have hH : (hamTwist (S.shift μ) 3 L t' α : Op (Mode 3 L C)).IsHermitian :=
        hamTwist_isHermitian _ _ _
      have h1 := lowOp_small (T := T) G hH x q
      have h2 : ‖q‖ ^ 2 * (Ke * t' ^ 2) ≤ R * t' ^ 2 := by
        have h3 := pow_le_pow_left₀ (norm_nonneg _) hqR 2
        calc ‖q‖ ^ 2 * (Ke * t' ^ 2) ≤ Rq ^ 2 * (Ke * t' ^ 2) := by gcongr
          _ = Rq ^ 2 * Ke * t' ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have h3 : ‖G.proj * q‖ ^ 2 * (Ke * t' ^ 2) ≤ R * t' ^ 2 := by
        have h3 := pow_le_pow_left₀ (norm_nonneg _) hn3 2
        calc ‖G.proj * q‖ ^ 2 * (Ke * t' ^ 2) ≤ (cD * Rq) ^ 2 * (Ke * t' ^ 2) := by gcongr
          _ = (cD * Rq) ^ 2 * Ke * t' ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      simp only [hX']
      split_ifs with hx
      · exact (h1.1 hx).2.trans ((mul_le_mul_of_nonneg_left hQ.2 (sq_nonneg _)).trans h3)
      · exact (h1.2 hx).2.trans ((mul_le_mul_of_nonneg_left hQ.2 (sq_nonneg _)).trans h2)
  · intro n Z y hn hZ h1 h2
    have h3 : 0 ≤ ∑ x ∈ Z, ‖srcCoeff 0 α y (x 0)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h4 : 0 ≤ ∑ x ∈ Z, y (x 0) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e1 : t' / (4 * s * fSum S) * s ^ 2 = 1 / (4 * fSum S) * t' * s := by
      field_simp
    have h5 : t' / (4 * s * fSum S) * s ^ 2 ≤ 1 / (4 * fSum S) * t' := by
      rw [e1]
      exact mul_le_of_le_one_right (by positivity) hs1
    have h6 : (t' / (4 * s * fSum S)) ^ 2 * s ^ 4 ≤ (1 / (4 * fSum S)) ^ 2 * t' ^ 2 := by
      have h7 : (t' / (4 * s * fSum S)) ^ 2 * s ^ 4 = (t' / (4 * s * fSum S) * s ^ 2) ^ 2 := by ring
      rw [h7, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h5 2
    have key := (hpn n hn).2.2 0 Z y hZ ((mul_le_mul_of_nonneg_right h5 h3).trans h1)
      ((mul_le_mul_of_nonneg_right h6 h4).trans h2)
    have hzero : hamTwist (S.shift μ) 3 L t' 0 =
        hamGen (S.shift μ) t' 0 (0 : Bond 3 L → ℝ) := by
      unfold hamTwist
      rw [twist_zero]
    rw [hzero]
    refine key.trans (add_le_add ?_ le_rfl)
    refine mul_le_mul_of_nonneg_right ?_ h4
    exact div_le_of_half_le hK hs₁pos hs

end MeissnerFlux.Barrier
