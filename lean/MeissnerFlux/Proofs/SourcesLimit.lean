-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SourcesSums
public import MeissnerFlux.Proofs.SourcesCharge
public import MeissnerFlux.Proofs.SourcesLog

/-!
# The limit of fine slices

All limits are taken along one ultrafilter on the numbers of the slices, so all bounded families of
operators on the given torus converge.
-/

@[expose] public section

namespace MeissnerFlux.Src

open scoped Matrix Matrix.Norms.L2Operator Topology

/-- The ultrafilter for the number of slices. -/
noncomputable abbrev 𝒰 : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

theorem 𝒰_le : 𝒰 ≤ Filter.atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact Filter.hyperfilter_le_cofinite

theorem eventually_pos : ∀ᶠ M : ℕ in 𝒰, 0 < M := 𝒰_le (Filter.eventually_gt_atTop 0)

theorem tendsto_one_div : Filter.Tendsto (fun M : ℕ => (1 : ℝ) / M) 𝒰 (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat.mono_left 𝒰_le

/-- Bounded families of matrices converge along the ultrafilter. -/
theorem exists_lim {n : Type*} [Fintype n] [DecidableEq n] (X : ℕ → Matrix n n ℂ) (r : ℝ)
    (h : ∀ M, 0 < M → ‖X M‖ ≤ r) : ∃ Y, Filter.Tendsto X 𝒰 (𝓝 Y) := by
  have hprop : ProperSpace (Matrix n n ℂ) := FiniteDimensional.proper ℂ _
  obtain ⟨Y, _, hY⟩ := (isCompact_closedBall (0 : Matrix n n ℂ) r).ultrafilter_le_nhds
    ((Filter.hyperfilter ℕ).map X) (by
      rw [Filter.le_principal_iff]
      change ∀ᶠ M in 𝒰, X M ∈ Metric.closedBall (0 : Matrix n n ℂ) r
      filter_upwards [eventually_pos] with M hM
      rw [mem_closedBall_zero_iff]
      exact h M hM)
  exact ⟨Y, hY⟩

section Domination

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- A lower bound for the partition functions with finitely many slices in the limit. -/
theorem limit_le (S : CellData C) (t' h s γ : ℝ) (n : ℕ) (A : Bond d L → ℝ)
    (φ : Fin n → Bond d L → ℝ) {F : ℕ → ℝ} {F' κ Z : ℝ} (hF : Filter.Tendsto F 𝒰 (𝓝 F'))
    (hle : ∀ M, 0 < M → F M * κ ≤ ‖Zsrc S t' h s γ n M A φ‖)
    (hZ : Zlim S t' h s γ n A φ ≤ Z) : F' * κ ≤ Z := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨B, hB⟩ := Zsrc_bounded S t' h s γ n A φ
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      fun M : ℕ => ‖Zsrc S t' h s γ n M A φ‖ :=
    ⟨B, Filter.eventually_map.2 (Filter.Eventually.of_forall hB)⟩
  have hev : ∀ᶠ M : ℕ in Filter.atTop, ‖Zsrc S t' h s γ n M A φ‖ < Z + δ := by
    refine Filter.eventually_lt_of_limsup_lt ?_ hbdd
    exact lt_of_le_of_lt hZ (by linarith)
  refine le_of_tendsto (hF.mul_const κ) ?_
  filter_upwards [𝒰_le hev, eventually_pos] with M h1 h2
  exact (hle M h2).trans h1.le

theorem inv_cos_arctan_le (y : ℝ) : 1 ≤ Real.cos (Real.arctan y) * Real.exp (y ^ 2 / 2) := by
  have h1 : Real.sqrt (1 + y ^ 2) ≤ Real.exp (y ^ 2 / 2) := by
    rw [← Real.sqrt_sq (Real.exp_pos (y ^ 2 / 2)).le]
    refine Real.sqrt_le_sqrt ?_
    rw [← Real.exp_nat_mul]
    have := Real.add_one_le_exp (y ^ 2)
    rw [show ((2 : ℕ) : ℝ) * (y ^ 2 / 2) = y ^ 2 by push_cast; ring]
    linarith
  have h2 : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [Real.cos_arctan, one_div, ← div_eq_inv_mul, le_div_iff₀ h2, one_mul]
  exact h1

/-- The product of the cosines. -/
theorem prod_cos_ge (y : Bond d L → ℝ) (n : ℕ) :
    Real.exp (-(n * (∑ b, y b ^ 2) / 2)) ≤ (∏ b, Real.cos (Real.arctan (y b))) ^ n := by
  have h1 : Real.exp (-((∑ b, y b ^ 2) / 2)) ≤ ∏ b, Real.cos (Real.arctan (y b)) := by
    rw [Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun b _ => (Real.exp_pos _).le) fun b _ => ?_
    have h2 := inv_cos_arctan_le (y b)
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    exact h2
  calc _ = Real.exp (-((∑ b, y b ^ 2) / 2)) ^ n := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 n

theorem prod_cos_pos (y : Bond d L → ℝ) : 0 < ∏ b, Real.cos (Real.arctan (y b)) :=
  Finset.prod_pos fun b _ => Real.cos_arctan_pos (y b)

/-! ### The limits of the pair operators -/

variable {S : CellData C} {H : Op (Mode d L C)} {s K : ℝ}

/-- The operators `p_x` are the limits of the pair operators with annihilation operators. -/
def IsPairLimit (S : CellData C) (H : Op (Mode d L C)) (s : ℝ) (p : Torus d L → Op (Mode d L C)) :
    Prop := ∀ x, Filter.Tendsto (fun M : ℕ => ((eps x : ℤ) : ℂ) • psum S H s M x false) 𝒰 (𝓝 (p x))

/-- `p_x` and its adjoint. -/
def ppart (p : Torus d L → Op (Mode d L C)) (x : Torus d L) : Bool → Op (Mode d L C)
  | false => p x
  | true => (p x)ᴴ

theorem tendsto_W_Q (hH : H.IsHermitian) (hB : ∀ M, 0 < M → LetterBounds H s M K)
    {p : Torus d L → Op (Mode d L C)} (hp : IsPairLimit S H s p) (x : Torus d L) (σ : Bool) :
    Filter.Tendsto (fun M : ℕ => if hM : 0 < M then
      (winAlg S hM (hB M hM)).W ((winAlg S hM (hB M hM)).Q x σ) else 0) 𝒰 (𝓝 (ppart p x σ)) := by
  have hfalse : Filter.Tendsto (fun M : ℕ => if hM : 0 < M then
      (winAlg S hM (hB M hM)).W ((winAlg S hM (hB M hM)).Q x false) else 0) 𝒰 (𝓝 (p x)) := by
    refine (hp x).congr' ?_
    filter_upwards [eventually_pos] with M hM
    rw [dite_eq_left hM, W_Q_eq_psum]
    simp
  cases σ
  · exact hfalse
  · have hct : Continuous fun X : Op (Mode d L C) => Xᴴ := continuous_star
    refine ((hct.tendsto (p x)).comp hfalse).congr' ?_
    filter_upwards [eventually_pos] with M hM
    simp only [Function.comp, dite_eq_left hM]
    exact W_Q_conjTranspose S hH hM (hB M hM) x false

theorem tendsto_W_lin (hH : H.IsHermitian) (hB : ∀ M, 0 < M → LetterBounds H s M K)
    {p : Torus d L → Op (Mode d L C)} (hp : IsPairLimit S H s p) (v : Torus d L → Bool → ℂ) :
    Filter.Tendsto (fun M : ℕ => if hM : 0 < M then
      (winAlg S hM (hB M hM)).W ((winAlg S hM (hB M hM)).lin v) else 0) 𝒰
        (𝓝 (∑ x, ∑ σ, v x σ • ppart p x σ)) := by
  have h1 : Filter.Tendsto (fun M : ℕ => ∑ x, ∑ σ, v x σ • if hM : 0 < M then
      (winAlg S hM (hB M hM)).W ((winAlg S hM (hB M hM)).Q x σ) else 0) 𝒰
        (𝓝 (∑ x, ∑ σ, v x σ • ppart p x σ)) :=
    tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun σ _ =>
      (tendsto_W_Q hH hB hp x σ).const_smul (v x σ)
  refine h1.congr' ?_
  filter_upwards [eventually_pos] with M hM
  simp only [dite_eq_left hM, WinAlg.lin, map_sum, map_smul]

omit [NeZero d] in
theorem ex_eq_halfW (H : Op (Mode d L C)) (s : ℝ) : halfW H s = ex H (-(s / 2)) := rfl

theorem lin_sum {M : ℕ} (hM : 0 < M) (hB : LetterBounds H s M K) (v : Bond d L → Torus d L → Bool → ℂ) :
    ((Finset.univ : Finset (Bond d L)).toList.map fun b => (winAlg S hM hB).lin (v b)).sum =
      (winAlg S hM hB).lin fun x σ => ∑ b, v b x σ := by
  rw [Finset.sum_map_toList]
  unfold WinAlg.lin
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_smul]

/-- The coefficient of the source of a bond is linear in the strength of the source. -/
theorem lin_srcCoef_smul {M : ℕ} (hM : 0 < M) (hB : LetterBounds H s M K) (t' γ : ℝ)
    (A y : Bond d L → ℝ) (ε : ℝ) (b : Bond d L) :
    (winAlg S hM hB).lin (srcCoef S t' s γ A (fun b => ε * y b) b) =
      (ε : ℂ) • (winAlg S hM hB).lin (srcCoef S t' s γ A y b) := by
  unfold WinAlg.lin
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  unfold srcCoef
  push_cast
  ring

end Domination

end MeissnerFlux.Src
