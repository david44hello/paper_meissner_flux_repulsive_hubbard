-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.ExcitedHop
public import MeissnerFlux.Proofs.Law

/-!
# Few cells are excited (Lemma 6.2), and the upper bound for the flux (Lemma 10.1)
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator

variable {C : Type} [Fintype C]

section Helpers

open Exc

variable {d L : ℕ} [NeZero d] [NeZero L]

private lemma card_torus (d L : ℕ) [NeZero L] : (Fintype.card (Torus d L) : ℝ) = (L : ℝ) ^ d := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  rfl

/-- The inequality for `q = ⟨Q_x⟩` at the end of the proof of Lemma 6.2. -/
private lemma le_of_quadratic {g a b q t : ℝ} (hg : 0 < g) (hq : 0 ≤ q)
    (h : 1 / 2 * g * q ≤ a * t * Real.sqrt q + b * t ^ 2) :
    q ≤ 4 / g * (a ^ 2 / g + b) * t ^ 2 := by
  have hs := Real.sq_sqrt hq
  set s := Real.sqrt q
  have h1 : g * (a * t * s) ≤ 1 / 4 * g ^ 2 * s ^ 2 + a ^ 2 * t ^ 2 := by
    nlinarith [sq_nonneg (1 / 2 * g * s - a * t)]
  have h2 : 1 / 4 * g ^ 2 * q ≤ (a ^ 2 + g * b) * t ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left h hg.le
    rw [hs] at h1
    nlinarith
  have h4 : 4 / g * (a ^ 2 / g + b) * t ^ 2 = 4 / g ^ 2 * ((a ^ 2 + g * b) * t ^ 2) := by
    field_simp
  rw [h4, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- The mean value of the hopping is even in the vector potential, if the state is real. -/
private lemma re_thermal_hop (S : CellData C) (t' : ℝ) {T : ℝ} (hT : 0 ≤ T) (x : Torus d L)
    (l : Fin d) (A : ℝ) :
    (thermal T (hamTwist S d L t' 0) (hop S x l A)).re =
      Real.cos A * (thermal T (hamTwist S d L t' 0) (hop S x l 0)).re := by
  have hH : (hamTwist S d L t' 0).IsHermitian := hamGen_isHermitian S t' 0 _
  have h1 := thermal_mirror (W := 1) (by simp) hH hT (hop S x l A)
  rw [hamTwist_conj, neg_zero, hop_conj] at h1
  have h2 : hop S x l A + hop S x l (-A) = ((2 * Real.cos A : ℝ) : ℂ) • hop S x l 0 := by
    have hc : Complex.exp (Complex.I * A) + Complex.exp (-(Complex.I * A)) = 2 * Complex.cos A := by
      rw [Complex.two_cos, mul_comm Complex.I, neg_mul]
    unfold hop
    rw [← smul_add, smul_comm]
    congr 1
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_add, smul_comm]
    congr 1
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    push_cast
    rw [← hc]
    simp only [mul_neg, neg_neg, mul_zero, neg_zero, Complex.exp_zero, one_smul, add_smul,
      smul_add]
    abel
  have h3 := congrArg (fun X => (thermal T (hamTwist S d L t' 0) X).re) h2
  simp only [thermal_add, thermal_smul, Complex.add_re, Complex.re_ofReal_mul] at h3
  rw [h1, Complex.conj_re] at h3
  linarith

end Helpers

open Exc

/-- **Lemma 6.2 and equation (fluxexc).** The probability that a cell is excited is at most
`K t'²`, for every uniform twist and all temperatures `0 ≤ T ≤ t'²`. -/
theorem excited_le {S : CellData C} (G : GoodCell S) (d : ℕ) [NeZero d] (Cν : ℝ) :
    ∃ K > 0, ∃ t₁ > 0, ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → ∀ t' μ T α : ℝ, 0 < t' → t' ≤ t₁ →
      |μ| ≤ Cν * t' ^ 2 → 0 ≤ T → T ≤ t' ^ 2 → ∀ x : Torus d L,
        0 ≤ (thermal T (hamTwist (S.shift μ) d L t' α) (excited G x)).re ∧
          (thermal T (hamTwist (S.shift μ) d L t' α) (excited G x)).re ≤ K * t' ^ 2 := by
  have hg := G.g₀_pos
  set D : ℝ := ((Fintype.card (Finset (Mode 0 1 C)) : ℕ) : ℝ) / G.g₀ with hD
  have hD0 : 0 ≤ D := by positivity
  set a : ℝ := 8 * d * Fintype.card C with ha
  set b : ℝ := D + 2 * |Cν| * ‖numDev C‖ with hb
  have hb0 : 0 ≤ b := by positivity
  refine ⟨4 / G.g₀ * (a ^ 2 / G.g₀ + b) + 1, by positivity, 1, one_pos, ?_⟩
  intro L _ hL hL4 t' μ T α ht' ht1 hμ hT hTt x
  set H := hamTwist (S.shift μ) d L t' α with hHdef
  have hH : H.IsHermitian := hamGen_isHermitian _ t' 0 _
  set q := (thermal T H (excited G x)).re with hq
  have hq0 : 0 ≤ q := thermal_re_nonneg hH T (excited_posSemidef G x)
  refine ⟨hq0, ?_⟩
  -- the mean value does not depend on the cell
  have hall : ∀ y : Torus d L, (thermal T H (excited G y)).re = q := by
    intro y
    have h := thermal_cellMap_eq (S.shift μ) hL hL4 t' α hT (X := 1 - G.proj)
      (by
        rw [sub_eq_add_neg, ← neg_one_smul ℂ]
        exact isEvenOp_one.add ((isEvenOp_proj G).smul _))
      (by
        rw [Matrix.map_sub _ (map_sub _), proj_map_conj,
          Matrix.map_one _ (map_zero _) (map_one _)]) y x
    rw [cellMap_congr (S := S.shift μ) (S' := S) rfl, cellMap_congr (S := S.shift μ) (S' := S) rfl]
      at h
    exact h
  set N : ℝ := (Fintype.card (Torus d L) : ℝ) with hN
  have hNpos : 0 < N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  have hK : G.g₀ * (N * q) ≤ (thermal T H (bigK G d L)).re := by
    have h := thermal_bigK_ge G hH T
    rw [Finset.sum_congr rfl fun y _ => hall y, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h
    exact h
  have hV : -(N * a * Real.sqrt q) ≤ (thermal T H (bigV S d L α)).re := by
    have h : ‖thermal T H (bigV S d L α)‖ ≤ N * a * Real.sqrt q := by
      unfold bigV
      rw [thermal_sum]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ y ∈ (Finset.univ : Finset (Bond d L)),
          ‖thermal T H (hop S y.1 y.2 (twist d L α y))‖ ≤
            8 * Fintype.card C * Real.sqrt q := by
        intro y _
        have h1 := norm_thermal_odd_le G hH T y.1 (cellPar_hop S hL4 y.1 y.2 (twist d L α y))
        rw [hall] at h1
        have h2 := norm_hop_le S y.1 y.2 (twist d L α y)
        nlinarith [mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg q)]
      refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [ha]
      ring
    have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h)).1
    exact h3
  have hE := energy_le (d := d) (L := L) G hL4 μ t' α hT
  rw [← hHdef, ← hN, ← hD] at hE
  have hμ' : |μ| ≤ |Cν| * t' ^ 2 :=
    hμ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have hT2 : T ^ 2 ≤ t' ^ 2 := by
    refine pow_le_pow_left₀ hT ?_ 2
    nlinarith
  have hmain : 1 / 2 * G.g₀ * q ≤ a * t' * Real.sqrt q + b * t' ^ 2 := by
    have h1 : N * (1 / 2 * G.g₀ * q) ≤ N * (a * t' * Real.sqrt q + b * t' ^ 2) := by
      have h2 := mul_le_mul_of_nonneg_left hV ht'.le
      have h3 : N * D * T ^ 2 ≤ N * D * t' ^ 2 := mul_le_mul_of_nonneg_left hT2 (by positivity)
      have h4 : 2 * |μ| * (N * ‖numDev C‖) ≤ 2 * (|Cν| * t' ^ 2) * (N * ‖numDev C‖) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [hb]
      linarith
    exact le_of_mul_le_mul_left h1 hNpos
  have h5 := le_of_quadratic hg hq0 hmain
  nlinarith [sq_nonneg t']

/-- **Equation (odd).** The mean value of an operator that is odd in a cell is small. -/
theorem odd_mean_le {S : CellData C} (G : GoodCell S) (d : ℕ) [NeZero d] (Cν : ℝ) :
    ∃ K > 0, ∃ t₁ > 0, ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → ∀ t' μ T α : ℝ, 0 < t' → t' ≤ t₁ →
      |μ| ≤ Cν * t' ^ 2 → 0 ≤ T → T ≤ t' ^ 2 → ∀ (y : Torus d L) (O : Op (Mode d L C)),
        cellMap S y (parity (Mode 0 1 C)) * O * cellMap S y (parity (Mode 0 1 C)) = -O →
          ‖thermal T (hamTwist (S.shift μ) d L t' α) O‖ ≤ K * t' * ‖O‖ := by
  obtain ⟨K, hK, t₁, ht₁, h⟩ := excited_le G d Cν
  refine ⟨2 * Real.sqrt K, by positivity, t₁, ht₁, ?_⟩
  intro L _ hL hL4 t' μ T α ht' ht1 hμ hT hTt y O hO
  have h1 := (h L hL hL4 t' μ T α ht' ht1 hμ hT hTt y).2
  have hH : (hamTwist (S.shift μ) d L t' α).IsHermitian := hamGen_isHermitian _ t' 0 _
  refine (norm_thermal_odd_le G hH T y hO).trans ?_
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul hK.le, Real.sqrt_sq ht'.le] at h2
  nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg O)]

/-- **Lemma 10.1**, the upper bound: a uniform twist costs at most `K t'² α²` for each cell. -/
theorem twist_upper {S : CellData C} (G : GoodCell S) (d : ℕ) [NeZero d] (Cν : ℝ) :
    ∃ K > 0, ∃ t₁ > 0, ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → ∀ t' μ T α : ℝ, 0 < t' → t' ≤ t₁ →
      |μ| ≤ Cν * t' ^ 2 → 0 ≤ T → T ≤ t' ^ 2 →
        freeEnergyAt T (hamTwist (S.shift μ) d L t' α) -
          freeEnergyAt T (hamTwist (S.shift μ) d L t' 0) ≤ K * t' ^ 2 * α ^ 2 * (L : ℝ) ^ d := by
  obtain ⟨K, hK, t₁, ht₁, h⟩ := odd_mean_le G d Cν
  have hC : (0 : ℝ) < Fintype.card C := by
    have := G.two_le_card
    exact_mod_cast (by omega : 0 < Fintype.card C)
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨2 * d * Fintype.card C * K, by positivity, t₁, ht₁, ?_⟩
  intro L _ hL hL4 t' μ T α ht' ht1 hμ hT hTt
  set H := hamTwist (S.shift μ) d L t' 0 with hHdef
  have hH : H.IsHermitian := hamGen_isHermitian _ t' 0 _
  set X : Op (Mode d L C) :=
    (t' : ℂ) • ∑ b : Bond d L, (hop S b.1 b.2 (twist d L α b) - hop S b.1 b.2 0) with hX
  have hXH : X.IsHermitian := IsHermitian.real_smul_complex
    (isHermitian_finset_sum _ _ fun b _ => (hop_isHermitian S _ _ _).sub (hop_isHermitian S _ _ _)) t'
  have hsum : hamTwist (S.shift μ) d L t' α = H + X := by
    have h0 : ∀ b : Bond d L, twist d L 0 b = 0 := fun b => by simp [twist]
    rw [hHdef, hamTwist_expand, hamTwist_expand, hX, Finset.sum_sub_distrib, smul_sub, add_assoc]
    simp only [h0]
    have h1 : ∀ (x : Torus d L) (l : Fin d) (A : ℝ), hop (S.shift μ) x l A = hop S x l A :=
      fun _ _ _ => rfl
    simp only [h1]
    rw [add_sub_cancel]
  have h1 := freeEnergyAt_le_add hH hXH hT
  rw [← hsum] at h1
  have hterm : ∀ b ∈ (Finset.univ : Finset (Bond d L)),
      (thermal T H (hop S b.1 b.2 (twist d L α b) - hop S b.1 b.2 0)).re ≤
        α ^ 2 / 2 * (K * t' * (4 * Fintype.card C)) := by
    intro b _
    have h2 : (thermal T H (hop S b.1 b.2 (twist d L α b))).re =
        Real.cos (twist d L α b) * (thermal T H (hop S b.1 b.2 0)).re :=
      re_thermal_hop (S.shift μ) t' hT b.1 b.2 _
    have h3 := h L hL hL4 t' μ T 0 ht' ht1 hμ hT hTt b.1 _ (cellPar_hop S hL4 b.1 b.2 0)
    rw [← hHdef] at h3
    have h4 : |(thermal T H (hop S b.1 b.2 0)).re| ≤ K * t' * (4 * Fintype.card C) :=
      (Complex.abs_re_le_norm _).trans (h3.trans
        (mul_le_mul_of_nonneg_left (norm_hop_le S _ _ _) (by positivity)))
    have h5 : twist d L α b ^ 2 ≤ α ^ 2 := by
      unfold twist
      split_ifs
      · exact le_refl _
      · rw [zero_pow two_ne_zero]
        exact sq_nonneg _
    have h6 := Real.one_sub_sq_div_two_le_cos (x := twist d L α b)
    have h7 := Real.cos_le_one (twist d L α b)
    rw [thermal_sub, Complex.sub_re, h2]
    have h8 := (abs_le.1 h4).1
    have h9 : 0 ≤ K * t' * (4 * Fintype.card C) := (abs_nonneg _).trans h4
    calc Real.cos (twist d L α b) * (thermal T H (hop S b.1 b.2 0)).re -
          (thermal T H (hop S b.1 b.2 0)).re
        = (1 - Real.cos (twist d L α b)) * -(thermal T H (hop S b.1 b.2 0)).re := by ring
      _ ≤ (1 - Real.cos (twist d L α b)) * (K * t' * (4 * Fintype.card C)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h9
  have h2 : (thermal T H X).re ≤
      t' * ((Fintype.card (Torus d L) * d) * (α ^ 2 / 2 * (K * t' * (4 * Fintype.card C)))) := by
    rw [hX, thermal_smul, Complex.re_ofReal_mul, thermal_sum, Complex.re_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm).trans (le_of_eq ?_)) ht'.le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  rw [card_torus] at h2
  have h3 : t' * (((L : ℝ) ^ d * d) * (α ^ 2 / 2 * (K * t' * (4 * Fintype.card C)))) =
      2 * d * Fintype.card C * K * t' ^ 2 * α ^ 2 * (L : ℝ) ^ d := by ring
  linarith

/-- **Lemma 10.1**, the lower bound and the symmetries, for every system of the class. -/
theorem flux_symmetries (S : CellData C) (d L : ℕ) [NeZero d] [NeZero L] (hL : Even L)
    (hL4 : 4 ≤ L) (t' : ℝ) {T : ℝ} (hT : 0 ≤ T) (θ : ℝ) :
    freeEnergyAt T (hamTwist S d L t' (-θ / L)) = freeEnergyAt T (hamTwist S d L t' (θ / L)) ∧
      freeEnergyAt T (hamTwist S d L t' ((θ + 2 * Real.pi) / L)) =
        freeEnergyAt T (hamTwist S d L t' (θ / L)) ∧
      freeEnergyAt T (hamTwist S d L t' 0) ≤ freeEnergyAt T (hamTwist S d L t' (θ / L)) := by
  have hH : ∀ α : ℝ, (hamTwist S d L t' α).IsHermitian := fun α => hamGen_isHermitian S t' 0 _
  refine ⟨?_, ?_, ?_⟩
  · rw [neg_div, ← hamTwist_conj]
    exact freeEnergyAt_mirror (by simp) (hH _) hT
  · obtain ⟨U, hU, hU1, -⟩ := exists_gauge (d := d) S (by omega : 2 ≤ L) t' θ 0
    obtain ⟨U', hU', hU1', -⟩ :=
      exists_gauge (d := d) S (by omega : 2 ≤ L) t' (θ + 2 * Real.pi) 0
    rw [← freeEnergyAt_unitary (hH (θ / L)) hU hT,
      ← freeEnergyAt_unitary (hH ((θ + 2 * Real.pi) / L)) hU' hT, hU1, hU1']
    congr 1
    unfold hamGen
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold planeTwist
    split_ifs
    · have h1 : Complex.exp (Complex.I * (θ + 2 * Real.pi : ℝ)) = Complex.exp (Complex.I * θ) := by
        push_cast
        rw [mul_add, show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
          Complex.exp_periodic]
      have h2 : Complex.exp (-(Complex.I * (θ + 2 * Real.pi : ℝ))) =
          Complex.exp (-(Complex.I * θ)) := by
        rw [Complex.exp_neg, Complex.exp_neg, h1]
      unfold hop
      rw [h1, h2]
    · rfl
  · have h0 : hamTwist S d L t' 0 = hamGen S t' 0 (0 : Bond d L → ℝ) := by
      unfold hamTwist
      congr 1
      funext b
      simp [twist]
    have h := freeEnergyAt_le_of_pos (hH 0) (hH (θ / L)) (g := fun _ => 0) continuous_const ?_ hT
    · simpa using h
    intro T hT
    rw [freeEnergyAt_of_pos _ hT, freeEnergyAt_of_pos _ hT, add_zero, h0]
    have h1 := partitionGen_le_zero S hL hL4 (1 / T) t' 0 (twist d L (θ / L))
    have h2 := Real.log_le_log (partitionGen_pos S (1 / T) t' 0 (twist d L (θ / L))) h1
    unfold partitionGen at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hT.le
    unfold hamTwist
    linarith

end MeissnerFlux
