-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SourcesLimit
public import MeissnerFlux.Proofs.LatticeOps

/-!
# The infrared bound (Corollaries 3.3 and 3.5, and the first half of Lemma 12.2 of the paper)
-/

@[expose] public section

namespace MeissnerFlux.Src

open scoped Matrix Matrix.Norms.L2Operator Topology

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

theorem partitionGen_eq (S : CellData C) (β t' h : ℝ) (A : Bond d L → ℝ) :
    partitionGen S β t' h A = reTr (ex (hamGen S t' h A) (-β)) := by
  unfold partitionGen ex
  rw [reTr_apply]
  push_cast
  rfl

theorem fSum_pos (S : CellData C) : 0 < fSum S := by
  refine lt_of_le_of_ne (fSum_nonneg S) fun h => S.f_ne_zero ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => abs_nonneg (S.f i k)).1 h.symm
  funext i k
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => abs_nonneg (S.f i k)).1
    (h1 i (Finset.mem_univ i)) k (Finset.mem_univ k)
  exact abs_eq_zero.1 h2

theorem srcB_pos (S : CellData C) {t' s : ℝ} (ht' : 0 < t') (hs : 0 < s) : 0 < srcB S t' s := by
  have := fSum_pos S
  unfold srcB
  positivity

/-- The divergence of a function on the bonds. -/
noncomputable def dvg {R : Type*} [Ring R] (g : Bond d L → R) (x : Torus d L) : R :=
  ∑ b, g b * ((if x = b.1 then 1 else 0) - if x = bondEnd b then 1 else 0)

/-- The Hermitian operators `p_x + p_x†`. -/
def herm (p : Torus d L → Op (Mode d L C)) (x : Torus d L) : Op (Mode d L C) := p x + (p x)ᴴ

omit [NeZero d] in
theorem herm_isHermitian (p : Torus d L → Op (Mode d L C)) (x : Torus d L) :
    (herm p x).IsHermitian := Matrix.isHermitian_add_transpose_self (p x)

/-- The constant in the error of the infrared bound. -/
noncomputable def errC (S : CellData C) (d : ℕ) (s K Kd : ℝ) : ℝ :=
  2 * cW S s K ^ 2 * (Kd * (16 * d)) + 16 * cW S s K ^ 2

/-- The coefficients of one window as operators. -/
theorem exists_window_coeff (S : CellData C) {H : Op (Mode d L C)} {s K : ℝ} {M : ℕ} (hM : 0 < M)
    (hB : LetterBounds H s M K) (t' : ℝ) (A y : Bond d L → ℝ) {Kd : ℝ}
    (hKd : ∀ x : Torus d L, ∑ y, Real.exp (-(tdist x y : ℝ)) ≤ Kd) :
    ∃ a : ℕ → Op (Mode d L C), a 0 = 1 ∧
      a 1 = (winAlg S hM hB).W ((winAlg S hM hB).lin fun x σ => ∑ b, srcCoef S t' s 0 A y b x σ) ∧
      ‖(2 : ℂ) • a 2 - a 1 * a 1‖ ≤ errC S d s K Kd * ∑ b, (y b / srcB S t' s) ^ 2 +
        1 / M * (2 * cW S s K ^ 2 *
          (∑ x, size (fun x σ => ∑ b, srcCoef S t' s 0 A y b x σ) x) ^ 2) ∧
      (∀ k, ‖a k‖ ≤ ∏ b, (1 + cW S s K * (4 * |y b / srcB S t' s|))) ∧
      ∀ ε : ℝ, (winAlg S hM hB).W (((Finset.univ : Finset (Bond d L)).toList.map fun b =>
        1 + (winAlg S hM hB).lin (srcCoef S t' s 0 A (fun b => ε * y b) b)).prod) =
          ∑ k ∈ Finset.range (Fintype.card (Bond d L) + 3), ((ε : ℂ) ^ k) • a k := by
  have hc0 : 0 ≤ cW S s K := cW_nonneg S s K
  have hYn : ∀ b, ‖(winAlg S hM hB).lin (srcCoef S t' s 0 A y b)‖ ≤
      cW S s K * (4 * |y b / srcB S t' s|) := fun b =>
    ((winAlg S hM hB).norm_lin_le _).trans
      (mul_le_mul_of_nonneg_left (sum_size_srcCoef_le S t' s 0 A y b) hc0)
  obtain ⟨a, h0, h1, h2, h3, h4⟩ := (winAlg S hM hB).exists_coeff hc0 (wt_nonneg M)
    (Finset.univ : Finset (Bond d L)).toList (srcCoef S t' s 0 A y) _
    (lin_sum hM hB fun b => srcCoef S t' s 0 A y b)
  refine ⟨a, h0, h1, h2.trans ?_, fun k => (h3 k).trans ?_, fun ε => ?_⟩
  · have h9 := pairSum_le hKd M fun x σ => ∑ b, srcCoef S t' s 0 A y b x σ
    have h10 := sum_size_sq_le S t' s 0 A y
    have hKd0 : 0 ≤ Kd := (Finset.sum_nonneg fun y _ => (Real.exp_pos _).le).trans (hKd 0)
    have h12 := h9.trans (add_le_add (mul_le_mul_of_nonneg_left h10 hKd0) le_rfl)
    have h13 := mul_le_mul_of_nonneg_left h12 (show 0 ≤ 2 * cW S s K ^ 2 by positivity)
    have h11 : ((Finset.univ : Finset (Bond d L)).toList.map fun b =>
        ‖(winAlg S hM hB).lin (srcCoef S t' s 0 A y b)‖ ^ 2).sum ≤
          16 * cW S s K ^ 2 * ∑ b, (y b / srcB S t' s) ^ 2 := by
      rw [Finset.sum_map_toList, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (hYn b) 2).trans (le_of_eq ?_)
      rw [← sq_abs (y b / srcB S t' s)]
      ring
    refine (add_le_add h13 h11).trans (le_of_eq ?_)
    unfold errC
    ring
  · rw [Finset.prod_map_toList]
    refine Finset.prod_le_prod₀ (fun b _ => by positivity) fun b _ => ?_
    linarith [hYn b]
  · have h7 : ((Finset.univ : Finset (Bond d L)).toList.map fun b =>
        1 + (winAlg S hM hB).lin (srcCoef S t' s 0 A (fun b => ε * y b) b)) =
        (Finset.univ : Finset (Bond d L)).toList.map fun b =>
          1 + (ε : ℂ) • (winAlg S hM hB).lin (srcCoef S t' s 0 A y b) := by
      refine List.map_congr_left fun b _ => ?_
      rw [lin_srcCoef_smul hM hB]
    rw [h7, h4, Finset.length_toList]
    rfl

/-- **Corollary 3.5 for real functions on the bonds.** -/
theorem infrared_real (S : CellData C) {t' h s : ℝ} (ht' : 0 < t') (hs : 0 < s) {n : ℕ}
    (hn : 2 ≤ n) (A : Bond d L → ℝ) {K : ℝ}
    (hB : ∀ M, 0 < M → LetterBounds (hamGen S t' h A) s M K)
    {p : Torus d L → Op (Mode d L C)} (hp : IsPairLimit S (hamGen S t' h A) s p) {Kd : ℝ}
    (hKd : ∀ x : Torus d L, ∑ y, Real.exp (-(tdist x y : ℝ)) ≤ Kd) (g : Bond d L → ℝ)
    (hgA : ∀ b, g b ≠ 0 → A b = 0)
    (hdom : ∀ ε : ℝ, Zlim S t' h s 0 n A (fun _ b => Real.arctan (ε * (srcB S t' s * g b))) ≤
      partitionGen S (n * s) t' h A) :
    ∑ m ∈ Finset.Ico 1 n, reTr (ex (hamGen S t' h A) (-((n - m) * s)) *
      (∑ x, ((dvg g x : ℝ) : ℂ) • herm p x) * ex (hamGen S t' h A) (-(m * s)) *
        ∑ x, ((dvg g x : ℝ) : ℂ) • herm p x) ≤
      reTr (ex (hamGen S t' h A) (-(n * s))) *
        ((srcB S t' s ^ 2 + errC S d s K Kd) * ∑ b, g b ^ 2) := by
  set H := hamGen S t' h A with hH
  have hHh : H.IsHermitian := hamGen_isHermitian S t' h A
  have hBpos := srcB_pos S ht' hs
  set y : Bond d L → ℝ := fun b => srcB S t' s * g b with hy
  have hyg : ∀ b, y b / srcB S t' s = g b := fun b => mul_div_cancel_left₀ _ hBpos.ne'
  set P : Op (Mode d L C) := ∑ x, ((dvg g x : ℝ) : ℂ) • herm p x with hP
  have hPh : P.IsHermitian := isHermitian_finset_sum _ _ fun x _ =>
    IsHermitian.real_smul_complex (herm_isHermitian p x) _
  -- the coefficients of the sum of all sources
  have hv : ∀ x σ, ∑ b, srcCoef S t' s 0 A y b x σ = ((dvg g x : ℝ) : ℂ) := by
    intro x σ
    unfold dvg
    push_cast
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold srcCoef
    rw [hyg]
    by_cases hg : g b = 0
    · simp [hg]
    · have h1 : ph 0 σ = 1 := by cases σ <;> simp [ph]
      rw [hgA b hg, sub_zero, add_zero, h1]
      split_ifs <;> simp
  have hex : ∀ M : ℕ, ∃ a : ℕ → Op (Mode d L C), ∀ hM : 0 < M, a 0 = 1 ∧
      a 1 = (winAlg S hM (hB M hM)).W ((winAlg S hM (hB M hM)).lin
        fun x σ => ∑ b, srcCoef S t' s 0 A y b x σ) ∧
      ‖(2 : ℂ) • a 2 - a 1 * a 1‖ ≤ errC S d s K Kd * ∑ b, (y b / srcB S t' s) ^ 2 +
        1 / M * (2 * cW S s K ^ 2 *
          (∑ x, size (fun x σ => ∑ b, srcCoef S t' s 0 A y b x σ) x) ^ 2) ∧
      (∀ k, ‖a k‖ ≤ ∏ b, (1 + cW S s K * (4 * |y b / srcB S t' s|))) ∧
      ∀ ε : ℝ, (winAlg S hM (hB M hM)).W (((Finset.univ : Finset (Bond d L)).toList.map fun b =>
        1 + (winAlg S hM (hB M hM)).lin (srcCoef S t' s 0 A (fun b => ε * y b) b)).prod) =
          ∑ k ∈ Finset.range (Fintype.card (Bond d L) + 3), ((ε : ℂ) ^ k) • a k := by
    intro M
    by_cases hM : 0 < M
    · obtain ⟨a, ha⟩ := exists_window_coeff S hM (hB M hM) t' A y hKd
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hM⟩
  choose a ha using hex
  have hlimex : ∀ k, ∃ Y, Filter.Tendsto (fun M => a M k) 𝒰 (𝓝 Y) := fun k =>
    exists_lim _ _ fun M hM => (ha M hM).2.2.2.1 k
  choose a' ha' using hlimex
  have h0 : a' 0 = 1 := by
    refine tendsto_nhds_unique (ha' 0) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_pos] with M hM
    exact (ha M hM).1.symm
  have h1 : a' 1 = P := by
    have h3 := tendsto_W_lin hHh hB hp fun x σ => ∑ b, srcCoef S t' s 0 A y b x σ
    have h4 : ∑ x, ∑ σ, (∑ b, srcCoef S t' s 0 A y b x σ) • ppart p x σ = P := by
      simp only [hv, Fintype.sum_bool, ppart]
      rw [hP]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [herm, smul_add, add_comm]
    rw [h4] at h3
    refine tendsto_nhds_unique (ha' 1) (h3.congr' ?_)
    filter_upwards [eventually_pos] with M hM
    rw [dite_eq_left hM]
    exact (ha M hM).2.1.symm
  have h2 : ‖(2 : ℂ) • a' 2 - P * P‖ ≤ errC S d s K Kd * ∑ b, g b ^ 2 := by
    rw [← h1]
    have h3 : Filter.Tendsto (fun M => ‖(2 : ℂ) • a M 2 - a M 1 * a M 1‖) 𝒰
        (𝓝 ‖(2 : ℂ) • a' 2 - a' 1 * a' 1‖) :=
      (((ha' 2).const_smul (2 : ℂ)).sub ((ha' 1).mul (ha' 1))).norm
    have h4 : Filter.Tendsto (fun M : ℕ => errC S d s K Kd * ∑ b, (y b / srcB S t' s) ^ 2 +
        1 / M * (2 * cW S s K ^ 2 *
          (∑ x, size (fun x σ => ∑ b, srcCoef S t' s 0 A y b x σ) x) ^ 2)) 𝒰
        (𝓝 (errC S d s K Kd * ∑ b, (y b / srcB S t' s) ^ 2 + 0 * (2 * cW S s K ^ 2 *
          (∑ x, size (fun x σ => ∑ b, srcCoef S t' s 0 A y b x σ) x) ^ 2))) :=
      tendsto_const_nhds.add (tendsto_one_div.mul_const _)
    rw [zero_mul, add_zero] at h4
    simp only [hyg] at h4
    refine le_of_tendsto_of_tendsto h3 h4 ?_
    filter_upwards [eventually_pos] with M hM
    have h5 := (ha M hM).2.2.1
    simp only [hyg] at h5
    exact h5
  set β : ℝ := ∑ b, y b ^ 2 with hβ
  have hdom' : ∀ ε : ℝ, reTr ((ex H (-(s / 2)) *
      (∑ k ∈ Finset.range (Fintype.card (Bond d L) + 3), ((ε : ℂ) ^ k) • a' k) *
        ex H (-(s / 2))) ^ n) ≤ reTr (ex H (-(n * s))) * Real.exp (n * β * ε ^ 2 / 2) := by
    intro ε
    have hlim : Filter.Tendsto (fun M => reTr ((ex H (-(s / 2)) *
        (∑ k ∈ Finset.range (Fintype.card (Bond d L) + 3), ((ε : ℂ) ^ k) • a M k) *
          ex H (-(s / 2))) ^ n)) 𝒰 (𝓝 (reTr ((ex H (-(s / 2)) *
        (∑ k ∈ Finset.range (Fintype.card (Bond d L) + 3), ((ε : ℂ) ^ k) • a' k) *
          ex H (-(s / 2))) ^ n))) := by
      refine (reTr.continuous.tendsto _).comp (Filter.Tendsto.pow ?_ n)
      refine Filter.Tendsto.mul_const _ (Filter.Tendsto.const_mul _ ?_)
      exact tendsto_finsetSum _ fun k _ => (ha' k).const_smul _
    set κ : ℝ := (∏ b, Real.cos (Real.arctan (ε * y b))) ^ n with hκ
    have hκpos : 0 < κ := pow_pos (prod_cos_pos _) n
    have h3 := limit_le S t' h s 0 n A (fun _ b => Real.arctan (ε * y b)) hlim (κ := κ) ?_
      (hdom ε)
    · rw [partitionGen_eq, ← hH] at h3
      have h4 := prod_cos_ge (fun b => ε * y b) n
      have h5 : ∑ b, (ε * y b) ^ 2 = β * ε ^ 2 := by
        rw [hβ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      rw [h5, ← hκ] at h4
      set F := reTr ((ex H (-(s / 2)) *
        (∑ k ∈ Finset.range (Fintype.card (Bond d L) + 3), ((ε : ℂ) ^ k) • a' k) *
          ex H (-(s / 2))) ^ n)
      have hZpos : 0 < reTr (ex H (-(n * s))) :=
        trace_exp_pos (IsHermitian.real_smul_complex hHh (-(n * s)))
      have h6 : 1 ≤ κ * Real.exp (n * β * ε ^ 2 / 2) := by
        have h7 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (n * β * ε ^ 2 / 2)).le
        rw [← Real.exp_add] at h7
        refine le_trans (le_of_eq ?_) h7
        rw [eq_comm, Real.exp_eq_one_iff]
        ring
      rcases le_total F 0 with hF | hF
      · exact hF.trans (by positivity)
      · calc F ≤ F * (κ * Real.exp (n * β * ε ^ 2 / 2)) := le_mul_of_one_le_right hF h6
          _ = F * κ * Real.exp (n * β * ε ^ 2 / 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    · intro M hM
      rw [Zsrc_eq S hM t' h 0 n A (fun b => ε * y b) (hB M hM), (ha M hM).2.2.2.2 ε, norm_mul,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg (prod_cos_pos _).le, ← hκ, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hκpos.le
      exact Complex.re_le_norm _
  have key := second_order hHh hs hn (Fintype.card (Bond d L)) a' hPh h0 h1 h2 hdom'
  refine key.trans (le_of_eq ?_)
  have hβ2 : β = srcB S t' s ^ 2 * ∑ b, g b ^ 2 := by
    rw [hβ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hy]
    ring
  rw [hβ2]
  ring

end MeissnerFlux.Src
