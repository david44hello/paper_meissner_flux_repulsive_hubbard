-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Excited
public import MeissnerFlux.Proofs.SpinOrder
public import MeissnerFlux.Proofs.OneScaleDensity
public import MeissnerFlux.Proofs.OneScaleProd
public import MeissnerFlux.Proofs.OneScaleModel

/-!
# Order of the pairs at small wave vectors (Section 7, Propositions 8.5 and 10.2)
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator

/-- **Propositions 8.5 and 10.2.** The pair field has a fixed weight at small wave vectors, for all
small `t'`, at low temperature, on large tori and for every flux. -/
theorem one_scale {C : Type} [Fintype C] {S : CellData C} (G : GoodCell S) {d : ℕ} [NeZero d]
    (hd : d = 2 ∨ d = 3) {κ : ℝ} (hκ : 0 < κ) :
    ∃ t₂ > 0, ∃ ϑ₂ > 0, ∃ L₂ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₂ ≤ L → 4 ≤ L →
      ∀ t' μ T θ : ℝ, 0 < t' → t' ≤ t₂ → |μ + d / 2 * G.K1 * t' ^ 2| ≤ G.ξ₀ d * t' ^ 2 → 0 ≤ T →
        T ≤ ϑ₂ * t' ^ 2 → |θ| ≤ Real.pi →
          1 / 2000 ≤ ((L : ℝ) ^ d)⁻¹ *
            ∑ k ∈ Finset.univ.filter (fun k : Torus d L => 1 - κ < gam k),
              pairWeight G T t' μ (θ / L) k := by
  obtain ⟨ε, hε, L₀, hspin⟩ := spin_order hd hκ
  obtain ⟨A, hA, K, hK, t₁, ht₁, hstate⟩ :=
    OneScale.exists_spin_state G d (d / 2 * |G.K1| + G.ξ₀ d)
  have hu : 0 < G.u := G.u_pos
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * G.u * ε / (3 * A) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrA : A * (3 * r) = 2 * G.u * ε := by rw [hr]; field_simp
  refine ⟨min (min t₁ 1) (min r (1 / (2000 * K))), by positivity, min 1 r, by positivity,
    max L₀ (⌈Real.pi / r⌉₊), ?_⟩
  intro L _ hL hL2 hL4 t' μ T θ ht' ht2 hμ hT hTt hθ
  have b1 : t' ≤ t₁ := ht2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have b2 : t' ≤ 1 := ht2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have b3 : t' ≤ r := ht2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have b4 : t' ≤ 1 / (2000 * K) := ht2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht2p : 0 < t' ^ 2 := by positivity
  have b5 : T ≤ t' ^ 2 := hTt.trans (by nlinarith [min_le_left (1 : ℝ) r])
  have b6 : T ≤ r * t' ^ 2 := hTt.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht2p.le)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL4' : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have b7 : |θ / L| ≤ 1 := by
    rw [abs_div, abs_of_pos hL0, div_le_one hL0]
    linarith [Real.pi_lt_four]
  have b8 : |θ / L| ≤ r := by
    have h1 : Real.pi / r ≤ L :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL2)
    rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    rw [div_le_iff₀ hr0] at h1
    linarith
  have b9 : |μ| ≤ (d / 2 * |G.K1| + G.ξ₀ d) * t' ^ 2 := by
    have h1 : μ = (μ + d / 2 * G.K1 * t' ^ 2) - d / 2 * G.K1 * t' ^ 2 := by ring
    have h2 : |(d : ℝ) / 2 * G.K1 * t' ^ 2| = d / 2 * |G.K1| * t' ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos ht2p, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d / 2)]
    calc |μ| ≤ |μ + d / 2 * G.K1 * t' ^ 2| + |d / 2 * G.K1 * t' ^ 2| := by
          conv_lhs => rw [h1]
          exact abs_sub _ _
      _ ≤ _ := by rw [h2]; linarith
  obtain ⟨E, hE, hEc, hEw, hEe⟩ := hstate L hL hL4 t' μ T (θ / L) ht' b1 b9 hT b5 b7
  have hN : 0 < (L : ℝ) ^ d := by positivity
  have hΔ0 : 0 ≤ G.Kz / (2 * G.u) := div_nonneg (OneScale.Kz_nonneg G) (by positivity)
  have hΔ1 : G.Kz / (2 * G.u) ≤ 1 / 25 := by
    have h1 : G.Kz ≤ 2 * G.u / 25 := G.kz_le
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hζ : |(μ / t' ^ 2 + (d : ℝ) / 2 * G.K1) / G.u| ≤ (d : ℝ) / 500 := by
    have h1 : μ / t' ^ 2 + d / 2 * G.K1 = (μ + d / 2 * G.K1 * t' ^ 2) / t' ^ 2 := by field_simp
    rw [h1, abs_div, abs_div, abs_of_pos ht2p, abs_of_pos hu, div_le_iff₀ hu, div_le_iff₀ ht2p]
    refine hμ.trans (le_of_eq ?_)
    unfold GoodCell.ξ₀
    ring
  have henergy : (E * spinHam d L (G.Kz / (2 * G.u))
      ((μ / t' ^ 2 + d / 2 * G.K1) / G.u)).trace.re ≤
        sInf (spectrum ℝ (spinHam d L (G.Kz / (2 * G.u))
          ((μ / t' ^ 2 + d / 2 * G.K1) / G.u))) + ε * (L : ℝ) ^ d := by
    have h1 : A * (t' ^ 3 + T + t' ^ 2 * |θ / L|) * (L : ℝ) ^ d ≤
        t' ^ 2 * (2 * G.u) * (ε * (L : ℝ) ^ d) := by
      have h2 : t' ^ 3 + T + t' ^ 2 * |θ / L| ≤ t' ^ 2 * (3 * r) := by nlinarith
      calc _ ≤ A * (t' ^ 2 * (3 * r)) * (L : ℝ) ^ d := by gcongr
        _ = t' ^ 2 * (A * (3 * r)) * (L : ℝ) ^ d := by ring
        _ = _ := by rw [hrA]; ring
    have h3 : 0 < t' ^ 2 * (2 * G.u) := by positivity
    refine le_of_mul_le_mul_left ?_ h3
    rw [mul_add]
    exact hEe.trans (by linarith)
  have hmain := hspin L hL ((le_max_left _ _).trans hL2) _ _ hΔ0 hΔ1 hζ E hE.pos hE.tr hEc henergy
  obtain ⟨F, hF⟩ : ∃ F, F = Finset.univ.filter fun k : Torus d L => 1 - κ < gam k := ⟨_, rfl⟩
  rw [← hF] at hmain ⊢
  have hcard : (F.card : ℝ) ≤ (L : ℝ) ^ d := by
    rw [← OneScale.card_torus]
    exact_mod_cast Finset.card_le_univ F
  have hsmall : K * t' ^ 2 ≤ 1 / 2000 := by
    have h1 : K * t' ≤ 1 / 2000 := by
      rw [le_div_iff₀ (by positivity)] at b4
      linarith
    nlinarith
  have hsum : ∑ k ∈ F, (E * ((spinT k)ᴴ * spinT k)).trace.re ≤
      ∑ k ∈ F, pairWeight G T t' μ (θ / L) k + (L : ℝ) ^ d * (1 / 2000) := by
    refine (Finset.sum_le_sum fun k _ => hEw k).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 : (F.card : ℝ) * (K * t' ^ 2) ≤ (L : ℝ) ^ d * (1 / 2000) := by gcongr
    linarith
  have h1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN.le)
  rw [mul_add, ← mul_assoc _ ((L : ℝ) ^ d), inv_mul_cancel₀ hN.ne', one_mul] at h1
  linarith

end MeissnerFlux
