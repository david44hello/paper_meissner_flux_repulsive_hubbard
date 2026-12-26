-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Infrared
public import MeissnerFlux.Proofs.OneScale
public import MeissnerFlux.Proofs.LatticeSums
public import MeissnerFlux.Proofs.LongRangeState

/-!
# Long-range order of the pair fields (Section 9)
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator

variable {C : Type} [Fintype C]

/-! ### The pair operator on the doublet -/

section Doublet

/-- Two annihilation operators remove two electrons. -/
private theorem ann_mul_ann_apply {M : Type*} [Fintype M] [LinearOrder M] {m m' : M}
    {s t : Finset M} (h : s.card + 2 ≠ t.card) : (ann m * ann m' : Op M) s t = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  unfold ann
  split_ifs with h1 h2
  · refine absurd ?_ h
    have e1 := Finset.card_erase_add_one h1.1
    have e2 := Finset.card_erase_add_one h2.1
    rw [h1.2]
    rw [← h2.2] at e2
    omega
  all_goals simp

private theorem cellPair_apply (S : CellData C) {s t : Finset (Mode 0 1 C)}
    (h : s.card + 2 ≠ t.card) : cellPair S s t = 0 := by
  unfold cellPair
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.smul_apply, ann_mul_ann_apply h, smul_zero]

private theorem conj_ann_apply {M : Type*} [Fintype M] [LinearOrder M] (m : M) (s t : Finset M) :
    starRingEnd ℂ ((ann m : Op M) s t) = (ann m : Op M) s t := by
  unfold ann jwSign
  split_ifs <;> simp

private theorem conj_cellPair_apply (S : CellData C) (s t : Finset (Mode 0 1 C)) :
    starRingEnd ℂ (cellPair S s t) = cellPair S s t := by
  unfold cellPair
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, map_sum, map_mul,
    conj_ann_apply, Complex.conj_ofReal]

private theorem matElt_eq_sum (v w : Finset (Mode 0 1 C) → ℝ) (X : CellOp C) :
    matElt v X w = ∑ s, ∑ t, (v s : ℂ) * (X s t * (w t : ℂ)) := by
  simp only [matElt, dotProduct, Matrix.mulVec, cvec, Finset.mul_sum]

private theorem ketBra_mul_mul (v w v' w' : Finset (Mode 0 1 C) → ℝ) (X : CellOp C) :
    ketBra v w * X * ketBra v' w' = matElt w X v' • ketBra v w' := by
  unfold ketBra matElt
  rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul',
    op_smul_eq_smul, Matrix.smul_vecMulVec]

variable {S : CellData C}

/-- On the doublet the pair operator `Δ + Δ†` is `α` times the exchange of the two states. -/
theorem proj_pair_proj (G : GoodCell S) :
    G.proj * (cellPair S + (cellPair S)ᴴ) * G.proj = (G.α : ℂ) • G.flip := by
  set D := cellPair S + (cellPair S)ᴴ with hD
  have hDapp : ∀ s t : Finset (Mode 0 1 C), s.card = t.card → D s t = 0 := by
    intro s t h
    rw [hD, Matrix.add_apply, Matrix.conjTranspose_apply, cellPair_apply S (by omega),
      cellPair_apply S (by omega), star_zero, add_zero]
  have hoo : matElt G.o D G.o = 0 := by
    rw [matElt_eq_sum]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases hs : G.o s = 0
    · simp [hs]
    by_cases ht : G.o t = 0
    · simp [ht]
    rw [hDapp s t ((Exc.card_of_o_ne G hs).trans (Exc.card_of_o_ne G ht).symm)]
    simp
  have hpp : matElt G.p D G.p = 0 := by
    rw [matElt_eq_sum]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases hs : G.p s = 0
    · simp [hs]
    by_cases ht : G.p t = 0
    · simp [ht]
    have h1 := Exc.card_of_p_ne G hs
    have h2 := Exc.card_of_p_ne G ht
    rw [hDapp s t (by omega)]
    simp
  have hreal : matElt G.p (cellPair S) G.o = (G.α : ℂ) := by
    have h : starRingEnd ℂ (matElt G.p (cellPair S) G.o) = matElt G.p (cellPair S) G.o := by
      rw [matElt_eq_sum]
      simp only [map_sum, map_mul, Complex.conj_ofReal, conj_cellPair_apply]
    exact (Complex.conj_eq_iff_re.1 h).symm
  have hpo : matElt G.p D G.o = (G.α : ℂ) := by
    rw [← hreal, matElt_eq_sum, matElt_eq_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases hs : G.p s = 0
    · simp [hs]
    by_cases ht : G.o t = 0
    · simp [ht]
    have h1 := Exc.card_of_p_ne G hs
    have h2 := Exc.card_of_o_ne G ht
    rw [hD, Matrix.add_apply, Matrix.conjTranspose_apply, cellPair_apply S (s := t) (t := s)
      (by omega), star_zero, add_zero]
  have hop : matElt G.o D G.p = (G.α : ℂ) := by
    rw [← hreal, matElt_eq_sum, matElt_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases hs : G.p s = 0
    · simp [hs]
    by_cases ht : G.o t = 0
    · simp [ht]
    have h1 := Exc.card_of_p_ne G hs
    have h2 := Exc.card_of_o_ne G ht
    have h3 : star (cellPair S s t) = cellPair S s t := conj_cellPair_apply S s t
    rw [hD, Matrix.add_apply, Matrix.conjTranspose_apply, cellPair_apply S (s := t) (t := s)
      (by omega), h3, zero_add]
    ring
  unfold GoodCell.proj GoodCell.flip
  simp only [Matrix.add_mul, Matrix.mul_add, ketBra_mul_mul, hoo, hpp, hpo, hop, zero_smul,
    zero_add, add_zero, smul_add]

theorem α_ne_zero (G : GoodCell S) : G.α ≠ 0 := by
  intro h
  refine G.pair_ne_zero ?_
  have h1 : starRingEnd ℂ (matElt G.p (cellPair S) G.o) = matElt G.p (cellPair S) G.o := by
    rw [matElt_eq_sum]
    simp only [map_sum, map_mul, Complex.conj_ofReal, conj_cellPair_apply]
  rw [← Complex.conj_eq_iff_re.1 h1]
  exact Complex.ofReal_eq_zero.2 h

theorem flip_adjoint (G : GoodCell S) : G.flipᴴ = G.flip := by
  unfold GoodCell.flip
  rw [Matrix.conjTranspose_add, Exc.ketBra_adjoint, Exc.ketBra_adjoint, add_comm]

/-- The splitting of the pair operator of one cell. -/
theorem pair_split (G : GoodCell S) : cellPair S + (cellPair S)ᴴ = (G.α : ℂ) • G.flip +
    ((1 - G.proj) * (cellPair S + (cellPair S)ᴴ) +
      G.proj * (cellPair S + (cellPair S)ᴴ) * (1 - G.proj)) := by
  rw [← proj_pair_proj G]
  noncomm_ring

end Doublet

/-! ### From the doublets to the electrons -/

section Transfer

variable {S : CellData C} {d L : ℕ} [NeZero d] [NeZero L]

theorem cellMean_smul (S : CellData C) (w : ℂ) (W : Torus d L → CellOp C) :
    cellMean S d L (fun x => w • W x) = w • cellMean S d L W := by
  unfold cellMean
  rw [smul_comm w, Finset.smul_sum (r := w)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, smul_comm]

/-- The mean of the pair fields on the doublets. -/
theorem pairWeight_zero (G : GoodCell S) (T t' μ α : ℝ) :
    pairWeight G T t' μ α (0 : Torus d L) = (L : ℝ) ^ d *
      stateNorm T (hamTwist (S.shift μ) d L t' α) (cellMean S d L fun _ => G.flip) ^ 2 := by
  have hN := volume_pos d L
  have hH : (hamTwist (S.shift μ) d L t' α).IsHermitian := hamGen_isHermitian _ t' 0 _
  have h1 : fourierOp (pairP G) (0 : Torus d L) =
      ((Real.sqrt ((L : ℝ) ^ d) : ℝ) : ℂ) • cellMean S d L fun _ => G.flip := by
    unfold fourierOp cellMean pairP
    rw [smul_smul, ← Complex.ofReal_mul]
    congr 1
    · congr 1
      rw [Real.sqrt_inv, ← div_eq_mul_inv, Real.sqrt_div_self]
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp [dotK]
  rw [pairWeight, ← stateNorm_sq hH, h1, stateNorm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hN.le]

/-- The order of the electron pairs is at least the one of the doublets, up to small errors. -/
theorem order_transfer (G : GoodCell S) {H : Op (Mode d L C)} (hH : H.IsHermitian) (T : ℝ) {q : ℝ}
    (hq : 0 ≤ q) (hex : ∀ x : Torus d L, stateNorm T H (excited G x) ≤ q) :
    |G.α| * stateNorm T H (cellMean S d L fun _ => G.flip) ≤ stateNorm T H (meanField S d L) +
      2 * ‖cellPair S + (cellPair S)ᴴ‖ * (q + 1 / Real.sqrt ((L : ℝ) ^ d)) := by
  have hN := volume_pos d L
  set D := cellPair S + (cellPair S)ᴴ with hD
  have hDe : IsEvenOp D := (isEvenOp_cellPair S).add (isEvenOp_cellPair S).adjoint
  have hDh : Dᴴ = D := by rw [hD, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hQe : IsEvenOp (1 - G.proj) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ]
    exact Exc.isEvenOp_one.add ((Exc.isEvenOp_proj G).smul _)
  have hQh := Exc.one_sub_proj_isHermitian G
  have hQn : ‖1 - G.proj‖ ≤ 1 := Exc.norm_proj_le hQh (Exc.one_sub_proj_sq G)
  have hPn : ‖G.proj‖ ≤ 1 := Exc.norm_proj_le (Exc.proj_isHermitian G) (Exc.proj_mul_proj G)
  set X := cellMean S d L fun _ => (1 - G.proj) * D with hX
  set Y := cellMean S d L fun _ => G.proj * D * (1 - G.proj) with hY
  set B := cellMean S d L fun _ => G.flip with hB
  have hsplit : (G.α : ℂ) • B = meanField S d L + (-1 : ℂ) • X + (-1 : ℂ) • Y := by
    have h1 : meanField S d L = (G.α : ℂ) • B + (X + Y) := by
      have hs := pair_split G
      rw [← hD] at hs
      rw [meanField_eq_cellMean, hX, hY, ← cellMean_add, ← hD]
      conv_lhs => rw [hs]
      rw [cellMean_add (W := fun _ => (G.α : ℂ) • G.flip)]
      congr 1
      rw [hB, cellMean_smul]
    rw [h1]
    module
  -- the part with an excited state on the right
  have hYn : stateNorm T H Y ≤ ‖D‖ * q := by
    refine stateNorm_cellMean_le S hH T _ fun x => ?_
    rw [map_mul]
    refine (stateNorm_mul_le hH T _ _).trans ?_
    rw [norm_cellMap]
    have h1 : ‖G.proj * D‖ ≤ ‖D‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hPn)
    exact mul_le_mul h1 (hex x) (stateNorm_nonneg _ _ _) (norm_nonneg _)
  -- the part with an excited state on the left
  have hXa : Xᴴ = cellMean S d L fun _ => D * (1 - G.proj) := by
    rw [hX, cellMean_adjoint]
    simp only [Matrix.conjTranspose_mul, hDh, hQh.eq]
  have hXan : stateNorm T H Xᴴ ≤ ‖D‖ * q := by
    rw [hXa]
    refine stateNorm_cellMean_le S hH T _ fun x => ?_
    rw [map_mul]
    refine (stateNorm_mul_le hH T _ _).trans ?_
    rw [norm_cellMap]
    exact mul_le_mul_of_nonneg_left (hex x) (norm_nonneg _)
  have hXn : stateNorm T H X ≤ ‖D‖ * q + 2 * ‖D‖ * (1 / Real.sqrt ((L : ℝ) ^ d)) := by
    have h1 := stateNorm_sq_cellMean_le S hH T (fun _ : Torus d L => (1 - G.proj) * D)
      (fun _ => Exc.isEvenOp_iff_commute.2 ((Exc.isEvenOp_iff_commute.1 hQe).mul_right
        (Exc.isEvenOp_iff_commute.1 hDe))) (b := ‖D‖) fun _ =>
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hQn)
    rw [← hX] at h1
    have hD0 := norm_nonneg D
    have hs : 0 < Real.sqrt ((L : ℝ) ^ d) := Real.sqrt_pos.2 hN
    refine le_of_sq_le_sq (h1.trans ?_) (by positivity)
    have h2 : stateNorm T H Xᴴ ^ 2 ≤ (‖D‖ * q) ^ 2 :=
      pow_le_pow_left₀ (stateNorm_nonneg _ _ _) hXan 2
    have h3 : 2 * ‖D‖ ^ 2 / (L : ℝ) ^ d ≤ (2 * ‖D‖ * (1 / Real.sqrt ((L : ℝ) ^ d))) ^ 2 := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hN.le, mul_one_div]
      gcongr
      nlinarith [sq_nonneg ‖D‖]
    have h4 : 0 ≤ ‖D‖ * q * (2 * ‖D‖ * (1 / Real.sqrt ((L : ℝ) ^ d))) := by positivity
    nlinarith
  have h5 := stateNorm_add_le hH T (meanField S d L + (-1 : ℂ) • X) ((-1 : ℂ) • Y)
  have h6 := stateNorm_add_le hH T (meanField S d L) ((-1 : ℂ) • X)
  rw [← hsplit, stateNorm_smul, stateNorm_smul, Complex.norm_real, Real.norm_eq_abs] at h5
  rw [stateNorm_smul] at h6
  simp only [norm_neg, norm_one, one_mul] at h5 h6
  linarith

/-- The mean value of `O²` is nearly twice the long-range order. -/
theorem stateNorm_meanField_le (S : CellData C) (T t' : ℝ) :
    stateNorm T (hamTwist S d L t' 0) (meanField S d L) ^ 2 ≤
      2 * longRangeOrder S d L T t' + 2 * ‖cellPair S‖ ^ 2 / (L : ℝ) ^ d := by
  have hH : (hamTwist S d L t' 0).IsHermitian := hamGen_isHermitian _ t' 0 _
  have hHeq : hamiltonian S t' 0 (0 : Torus d L → ℝ) = hamTwist S d L t' 0 := hamTwist_eq S t' 0
  rw [longRangeOrder_eq, hHeq]
  set H := hamTwist S d L t' 0 with hHdef
  set A := cellMean S d L (pairCell S) with hA
  -- a phase that turns `A A` around
  set z : ℂ := Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) with hz
  have hz1 : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj', hz, Complex.norm_exp_ofReal_mul_I]
    simp
  have hz4 : z ^ 4 = -1 := by
    rw [hz, ← Complex.exp_nat_mul]
    have : ((4 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_pi_mul_I]
  have hrotA : rot z A = starRingEnd ℂ z ^ 2 • A := by
    rw [hA]
    unfold cellMean
    rw [rot_smul, rot_sum, smul_comm (starRingEnd ℂ z ^ 2),
      Finset.smul_sum (r := starRingEnd ℂ z ^ 2)]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [rot_smul, cellMap_pairCell, rot_pairOp hz1, smul_comm]
  have hAA : thermal T H (A * A) = 0 := by
    refine thermal_eq_zero_of_rot hz1 hH (rot_hamGen hz1 S t' _) (w := -1) (by norm_num) ?_ T
    rw [rot_mul hz1, hrotA, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [← pow_add, ← map_pow, hz4]
    simp
  have hAA' : thermal T H (Aᴴ * Aᴴ) = 0 := by
    rw [← Matrix.conjTranspose_mul, Exc.thermal_adjoint hH, hAA, map_zero]
  have h1 : stateNorm T H (meanField S d L) ^ 2 = stateNorm T H A ^ 2 + stateNorm T H Aᴴ ^ 2 := by
    rw [stateNorm_sq hH, stateNorm_sq hH, stateNorm_sq hH, meanField_eq_add, ← hA,
      Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    have e : (Aᴴ + A) * (A + Aᴴ) = Aᴴ * A + A * Aᴴ + (A * A + Aᴴ * Aᴴ) := by noncomm_ring
    rw [e, Exc.thermal_add, Exc.thermal_add, Exc.thermal_add, hAA, hAA']
    simp
  have h2 := stateNorm_sq_cellMean_le S hH T (fun x : Torus d L => (pairCell S x)ᴴ)
    (fun x => (isEvenOp_pairCell S x).adjoint) (b := ‖cellPair S‖) fun x => by
      rw [Matrix.l2_opNorm_conjTranspose, norm_pairCell]
  rw [← cellMean_adjoint, Matrix.conjTranspose_conjTranspose, ← hA] at h2
  linarith

end Transfer

/-! ### The weight at `k = 0` -/

theorem gam_zero (d L : ℕ) [NeZero d] [NeZero L] : gam (0 : Torus d L) = 1 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  simp [gam, hd]

theorem bigE_nonneg {d L : ℕ} [NeZero d] [NeZero L] (k : Torus d L) : 0 ≤ bigE k :=
  Finset.sum_nonneg fun j _ => by linarith [Real.cos_le_one (2 * Real.pi / L * (k j).val)]

/-- One neighborhood of `k = 0` for both sums. -/
private theorem exists_scale {d : ℕ} [NeZero d] (hd : d = 2 ∨ d = 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ (L : ℕ) [NeZero L],
      ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ Finset.univ.filter (fun k : Torus d L => k ≠ 0 ∧ 1 - κ < gam k),
        (bigE k).sqrt⁻¹ ≤ ε ∧
      (d = 3 → ((L : ℝ) ^ d)⁻¹ *
        ∑ k ∈ Finset.univ.filter (fun k : Torus d L => k ≠ 0 ∧ 1 - κ < gam k), (bigE k)⁻¹ ≤ ε) := by
  obtain ⟨κ₁, hκ₁, h₁⟩ := sum_inv_sqrt_bigE hd hε
  obtain ⟨κ₂, hκ₂, h₂⟩ := sum_inv_bigE hε
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun L _ => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (h₁ L)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ =>
      inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 (volume_pos d L).le)
    refine Finset.monotone_filter_right _ fun k _ hk => ⟨hk.1, ?_⟩
    linarith [hk.2, min_le_left κ₁ κ₂]
  · rintro rfl
    refine le_trans ?_ (h₂ L)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ =>
      inv_nonneg.2 (bigE_nonneg k)) (inv_nonneg.2 (volume_pos 3 L).le)
    refine Finset.monotone_filter_right _ fun k _ hk => ⟨hk.1, ?_⟩
    linarith [hk.2, min_le_right κ₁ κ₂]

/-- **Equation (final).** Long-range order of the pair fields, uniformly in the parameters. -/
theorem long_range_order {S : CellData C} (G : GoodCell S) {d : ℕ} [NeZero d] (hd : d = 2 ∨ d = 3) :
    ∃ c > 0, ∃ t₁ > 0, ∃ ϑ₀ > 0, ∃ L₀ : ℕ, ϑ₀ ≤ 1 ∧ ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → 4 ≤ L →
      ∀ t' μ T : ℝ, 0 < t' → t' ≤ t₁ → |μ + d / 2 * G.K1 * t' ^ 2| ≤ G.ξ₀ d * t' ^ 2 → 0 ≤ T →
        T ≤ ϑ₀ * t' ^ 2 → (d = 2 → T = 0) →
          c ≤ (thermal T (hamTwist (S.shift μ) d L t' 0)
            (meanField (S.shift μ) d L * meanField (S.shift μ) d L)).re ∧
          c ≤ longRangeOrder (S.shift μ) d L T t' := by
  set Cν : ℝ := |d / 2 * G.K1| + |G.ξ₀ d| with hCν
  obtain ⟨Ki, hKi, ti, hti, hir⟩ := infrared_sum G (d := d) (by omega) Cν
  obtain ⟨Ke, hKe, te, hte, hexc⟩ := excited_le G d Cν
  obtain ⟨κ, hκ, hsum⟩ := exists_scale (d := d) hd (ε := 1 / (16000 * Ki)) (by positivity)
  obtain ⟨t₂, ht₂, ϑ₂, hϑ₂, L₂, hone⟩ := one_scale G hd hκ
  set a := |G.α| with ha
  have hapos : 0 < a := abs_pos.2 (α_ne_zero G)
  set b := ‖cellPair S + (cellPair S)ᴴ‖ + ‖cellPair S‖ + 1 with hb
  have hbpos : 0 < b := by positivity
  have hb1 : ‖cellPair S + (cellPair S)ᴴ‖ ≤ b := by
    linarith [norm_nonneg (cellPair S)]
  have hb2 : ‖cellPair S‖ ≤ b := by
    linarith [norm_nonneg (cellPair S + (cellPair S)ᴴ)]
  set t₃ := a / (800 * b * Real.sqrt Ke) with ht₃
  have hKes : 0 < Real.sqrt Ke := Real.sqrt_pos.2 hKe
  have ht₃pos : 0 < t₃ := by positivity
  set L₃ : ℕ := ⌈(800 * b / a) ^ 2⌉₊ with hL₃
  refine ⟨a ^ 2 / 40000, by positivity, min (min ti te) (min t₂ (min t₃ (1 / (8000 * Ki)))),
    by positivity, min ϑ₂ 1, by positivity, L₂ + L₃, min_le_right _ _, ?_⟩
  intro L _ hL hLL hL4 t' μ T ht ht1 hμ hT hT1 hd2
  have hti1 : t' ≤ ti := ht1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hte1 : t' ≤ te := ht1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht21 : t' ≤ t₂ := ht1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht31 : t' ≤ t₃ :=
    ht1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht41 : t' ≤ 1 / (8000 * Ki) :=
    ht1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ht2 : 0 < t' ^ 2 := by positivity
  have hTt : T ≤ t' ^ 2 := by
    refine hT1.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) ht2.le).trans (one_mul _).le)
  have hTϑ : T ≤ ϑ₂ * t' ^ 2 := hT1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht2.le)
  have hμ1 : |μ| ≤ Cν * t' ^ 2 := by
    have h1 : |μ| ≤ |μ + d / 2 * G.K1 * t' ^ 2| + |d / 2 * G.K1 * t' ^ 2| := by
      have := abs_sub (μ + d / 2 * G.K1 * t' ^ 2) (d / 2 * G.K1 * t' ^ 2)
      rwa [add_sub_cancel_right] at this
    have h2 : |d / 2 * G.K1 * t' ^ 2| = |d / 2 * G.K1| * t' ^ 2 := by
      rw [abs_mul (d / 2 * G.K1), abs_of_pos ht2]
    have h3 : G.ξ₀ d * t' ^ 2 ≤ |G.ξ₀ d| * t' ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) ht2.le
    rw [hCν, add_mul]
    linarith
  have hN := volume_pos d L
  set N : ℝ := (L : ℝ) ^ d with hNdef
  set H := hamTwist (S.shift μ) d L t' 0 with hHdef
  have hH : H.IsHermitian := hamGen_isHermitian _ t' 0 _
  -- the weight at `k = 0`
  set W : Torus d L → ℝ := fun k => pairWeight G T t' μ 0 k with hW
  set 𝒦 := Finset.univ.filter (fun k : Torus d L => k ≠ 0 ∧ 1 - κ < gam k) with h𝒦
  have hup : N⁻¹ * ∑ k ∈ 𝒦, W k ≤ 1 / 4000 := by
    have h1 := hir L hL hL4 t' μ T ht hti1 hμ1 hT hTt 𝒦 fun k hk => (Finset.mem_filter.1 hk).2.1
    refine h1.trans ?_
    obtain ⟨h2, h3⟩ := hsum L
    have h4 : N⁻¹ * ∑ k ∈ 𝒦, ((bigE k).sqrt⁻¹ + T / t' ^ 2 * (bigE k)⁻¹) ≤ 1 / (8000 * Ki) := by
      rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
      have h5 : N⁻¹ * (T / t' ^ 2 * ∑ k ∈ 𝒦, (bigE k)⁻¹) ≤ 1 / (16000 * Ki) := by
        rcases hd with hd' | hd'
        · rw [hd2 hd']
          simp only [zero_div, zero_mul, mul_zero]
          positivity
        · have h6 : T / t' ^ 2 ≤ 1 := (div_le_one ht2).2 hTt
          have h7 : 0 ≤ N⁻¹ * ∑ k ∈ 𝒦, (bigE k)⁻¹ :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => inv_nonneg.2 (bigE_nonneg k))
          calc N⁻¹ * (T / t' ^ 2 * ∑ k ∈ 𝒦, (bigE k)⁻¹) =
                T / t' ^ 2 * (N⁻¹ * ∑ k ∈ 𝒦, (bigE k)⁻¹) := by ring
            _ ≤ 1 * (N⁻¹ * ∑ k ∈ 𝒦, (bigE k)⁻¹) := by gcongr
            _ ≤ _ := by
              rw [one_mul]
              exact h3 hd'
      have h8 : 1 / (8000 * Ki) = 1 / (16000 * Ki) + 1 / (16000 * Ki) := by
        field_simp
        norm_num
      rw [h8]
      exact add_le_add h2 h5
    calc Ki * N⁻¹ * ∑ k ∈ 𝒦, ((bigE k).sqrt⁻¹ + T / t' ^ 2 * (bigE k)⁻¹) + Ki * t' =
          Ki * (N⁻¹ * ∑ k ∈ 𝒦, ((bigE k).sqrt⁻¹ + T / t' ^ 2 * (bigE k)⁻¹)) + Ki * t' := by ring
      _ ≤ Ki * (1 / (8000 * Ki)) + Ki * (1 / (8000 * Ki)) := by gcongr
      _ = 1 / 4000 := by
        field_simp
        norm_num
  have hlow := hone L hL (by omega) hL4 t' μ T 0 ht ht21 hμ hT hTϑ (by
    rw [abs_zero]
    exact Real.pi_pos.le)
  rw [zero_div] at hlow
  have hzero : (0 : Torus d L) ∈ Finset.univ.filter (fun k : Torus d L => 1 - κ < gam k) := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [gam_zero]
    linarith
  have herase : (Finset.univ.filter (fun k : Torus d L => 1 - κ < gam k)).erase 0 = 𝒦 := by
    ext k
    simp [h𝒦]
  rw [← Finset.add_sum_erase _ _ hzero, herase, mul_add] at hlow
  have hW0 : 1 / 4000 ≤ stateNorm T H (cellMean S d L fun _ => G.flip) ^ 2 := by
    have h1 : N⁻¹ * pairWeight G T t' μ 0 (0 : Torus d L) =
        stateNorm T H (cellMean S d L fun _ => G.flip) ^ 2 := by
      rw [pairWeight_zero, ← hNdef, ← hHdef, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
    rw [← h1]
    linarith
  have hW1 : 1 / 64 ≤ stateNorm T H (cellMean S d L fun _ => G.flip) :=
    le_of_sq_le_sq (le_trans (by norm_num) hW0) (stateNorm_nonneg _ _ _)
  -- from the doublets to the electrons
  have hq : ∀ x : Torus d L, stateNorm T H (excited G x) ≤ Real.sqrt Ke * t' := by
    intro x
    have h1 := (hexc L hL hL4 t' μ T 0 ht hte1 hμ1 hT hTt x).2
    rw [stateNorm, (Exc.excited_isHermitian G x).eq, Exc.excited_sq]
    calc _ ≤ Real.sqrt (Ke * t' ^ 2) := Real.sqrt_le_sqrt h1
      _ = _ := by rw [Real.sqrt_mul hKe.le, Real.sqrt_sq ht.le]
  have htrans := order_transfer G hH T (by positivity) hq
  have hLN : (800 * b / a) ^ 2 ≤ N := by
    have h1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    calc (800 * b / a) ^ 2 ≤ L₃ := Nat.le_ceil _
      _ ≤ (L : ℝ) := by exact_mod_cast (by omega : L₃ ≤ L)
      _ = (L : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ N := pow_le_pow_right₀ h1 (Nat.one_le_iff_ne_zero.2 (NeZero.ne d))
  have hs : 800 * b / a ≤ Real.sqrt N := Real.le_sqrt_of_sq_le hLN
  have he1 : 2 * b * (Real.sqrt Ke * t') ≤ a / 400 := by
    calc 2 * b * (Real.sqrt Ke * t') ≤ 2 * b * (Real.sqrt Ke * t₃) := by gcongr
      _ = a / 400 := by
        rw [ht₃]
        field_simp
        norm_num
  have he2 : 2 * b * (1 / Real.sqrt N) ≤ a / 400 := by
    calc 2 * b * (1 / Real.sqrt N) ≤ 2 * b * (1 / (800 * b / a)) := by gcongr
      _ = a / 400 := by
        field_simp
        norm_num
  have hO : a / 100 ≤ stateNorm T H (meanField S d L) := by
    have h1 : a * (1 / 64) ≤ a * stateNorm T H (cellMean S d L fun _ => G.flip) := by gcongr
    have h2 : 2 * ‖cellPair S + (cellPair S)ᴴ‖ * (Real.sqrt Ke * t' + 1 / Real.sqrt N) ≤
        2 * b * (Real.sqrt Ke * t' + 1 / Real.sqrt N) := by gcongr
    rw [mul_add] at h2
    linarith
  have hO2 : a ^ 2 / 10000 ≤ stateNorm T H (meanField S d L) ^ 2 := by
    calc a ^ 2 / 10000 = (a / 100) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hO 2
  have hmf : meanField (S.shift μ) d L = meanField S d L := rfl
  refine ⟨?_, ?_⟩
  · have h1 := stateNorm_sq hH T (meanField S d L)
    rw [(meanField_isHermitian S).eq] at h1
    rw [hmf, ← h1]
    nlinarith [sq_nonneg a]
  · have h1 := stateNorm_meanField_le (d := d) (L := L) (S.shift μ) T t'
    rw [hmf, ← hHdef] at h1
    have h2 : 2 * ‖cellPair (S.shift μ)‖ ^ 2 / (L : ℝ) ^ d ≤ a ^ 2 / 20000 := by
      have h3 : ‖cellPair (S.shift μ)‖ ≤ b := hb2
      calc 2 * ‖cellPair (S.shift μ)‖ ^ 2 / (L : ℝ) ^ d ≤ 2 * b ^ 2 / (800 * b / a) ^ 2 := by gcongr
        _ = a ^ 2 / 320000 := by
          field_simp
          norm_num
        _ ≤ _ := by gcongr; norm_num
    linarith

end MeissnerFlux
