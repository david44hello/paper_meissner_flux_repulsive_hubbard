-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Sources
public import MeissnerFlux.Proofs.Excited
public import MeissnerFlux.Proofs.InfraredCommon

/-!
# The infrared bound for the pair field (Section 6)
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator Topology

/-- The bound for all small positive temperatures gives the bound for `T = 0`. -/
private theorem infrared_zero {C : Type} [Fintype C] {S : CellData C} (G : GoodCell S) {d L : ℕ}
    [NeZero d] [NeZero L] {K t' μ α : ℝ} (ht' : 0 < t') (𝒦 : Finset (Torus d L)) (e : Torus d L → ℝ)
    (h : ∀ T : ℝ, 0 < T → T ≤ t' ^ 2 → ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, pairWeight G T t' μ α k ≤
      K * ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, ((e k).sqrt⁻¹ + T / t' ^ 2 * (e k)⁻¹) + K * t') :
    ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, pairWeight G 0 t' μ α k ≤
      K * ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, ((e k).sqrt⁻¹ + 0 / t' ^ 2 * (e k)⁻¹) + K * t' := by
  have hH : (hamTwist (S.shift μ) d L t' α).IsHermitian := hamGen_isHermitian _ t' 0 _
  have hl : Filter.Tendsto (fun T : ℝ => ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, pairWeight G T t' μ α k)
      (𝓝[>] 0) (𝓝 (((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, pairWeight G 0 t' μ α k)) :=
    (tendsto_finsetSum _ fun k _ =>
      (Complex.continuous_re.tendsto _).comp (tendsto_thermal hH _)).const_mul _
  have hr : Filter.Tendsto (fun T : ℝ => K * ((L : ℝ) ^ d)⁻¹ *
      ∑ k ∈ 𝒦, ((e k).sqrt⁻¹ + T / t' ^ 2 * (e k)⁻¹) + K * t') (𝓝[>] 0)
      (𝓝 (K * ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, ((e k).sqrt⁻¹ + 0 / t' ^ 2 * (e k)⁻¹) + K * t')) := by
    refine Filter.Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds
    fun_prop
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < t' ^ 2)] with T hT
  exact h T hT.1 hT.2.le

/-- **Theorem 6.1**, as a bound for each set of wave vectors, at all temperatures
`0 ≤ T ≤ t'²`, without a twist. -/
theorem infrared_sum {C : Type} [Fintype C] {S : CellData C} (G : GoodCell S) {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) (Cν : ℝ) :
    ∃ K > 0, ∃ t₁ > 0, ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → ∀ t' μ T : ℝ, 0 < t' → t' ≤ t₁ →
      |μ| ≤ Cν * t' ^ 2 → 0 ≤ T → T ≤ t' ^ 2 → ∀ 𝒦 : Finset (Torus d L), (∀ k ∈ 𝒦, k ≠ 0) →
        ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, pairWeight G T t' μ 0 k ≤
          K * ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, ((bigE k).sqrt⁻¹ + T / t' ^ 2 * (bigE k)⁻¹) + K * t' := by
  obtain ⟨K, hK, t₁, ht₁, h⟩ := IR.infrared_pos G hd Cν
  refine ⟨K, hK, t₁, ht₁, ?_⟩
  intro L _ hL hL4 t' μ T ht' ht1 hμ hT hTt 𝒦 h𝒦
  have hpos : ∀ T : ℝ, 0 < T → T ≤ t' ^ 2 → _ := fun T hT hTt =>
    h L hL hL4 t' μ T 0 ht' ht1 hμ hT hTt 𝒦 bigE fun k hk => Or.inr ⟨rfl, h𝒦 k hk, rfl⟩
  rcases hT.eq_or_lt with h0 | h0
  · subst h0
    exact infrared_zero G ht' 𝒦 bigE hpos
  · exact hpos T h0 hTt

/-- **Lemma 12.2.** The same for each uniform twist and for wave vectors that are not parallel to
`e_1`. -/
theorem infrared_sum_twist {C : Type} [Fintype C] {S : CellData C} (G : GoodCell S) {d : ℕ}
    [NeZero d] (hd : 2 ≤ d) (Cν : ℝ) :
    ∃ K > 0, ∃ t₁ > 0, ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → ∀ t' μ T α : ℝ, 0 < t' → t' ≤ t₁ →
      |μ| ≤ Cν * t' ^ 2 → 0 ≤ T → T ≤ t' ^ 2 → ∀ 𝒦 : Finset (Torus d L),
        (∀ k ∈ 𝒦, ∃ j, j ≠ 0 ∧ k j ≠ 0) →
        ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, pairWeight G T t' μ α k ≤
          K * ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, ((bigEperp k).sqrt⁻¹ + T / t' ^ 2 * (bigEperp k)⁻¹) +
            K * t' := by
  obtain ⟨K, hK, t₁, ht₁, h⟩ := IR.infrared_pos G hd Cν
  refine ⟨K, hK, t₁, ht₁, ?_⟩
  intro L _ hL hL4 t' μ T α ht' ht1 hμ hT hTt 𝒦 h𝒦
  have hpos : ∀ T : ℝ, 0 < T → T ≤ t' ^ 2 → _ := fun T hT hTt =>
    h L hL hL4 t' μ T α ht' ht1 hμ hT hTt 𝒦 bigEperp fun k hk => Or.inl ⟨h𝒦 k hk, rfl⟩
  rcases hT.eq_or_lt with h0 | h0
  · subst h0
    exact infrared_zero G ht' 𝒦 bigEperp hpos
  · exact hpos T h0 hTt

end MeissnerFlux
