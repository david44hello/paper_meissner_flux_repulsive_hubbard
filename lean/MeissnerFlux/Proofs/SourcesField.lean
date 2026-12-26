-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SourcesInfrared

/-!
# The gain of free energy in a pair field (Lemma 12.4 of the paper)
-/

@[expose] public section

namespace MeissnerFlux.Src

open scoped Matrix Matrix.Norms.L2Operator Topology

section Abstract

variable {𝔅 : Type*} [NormedRing 𝔅] [NormOneClass 𝔅] [NormedAlgebra ℂ 𝔅] [CompleteSpace 𝔅]
  {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  {X : Type*} [Fintype X] {c : ℝ} {w : X → X → ℝ}

/-- The window with many small sources is close to the exponential of the sum of their operators. -/
theorem _root_.MeissnerFlux.Src.WinAlg.norm_W_prod_sub_le (𝒲 : WinAlg 𝔅 𝔸 X c w) (hc : 0 ≤ c)
    (hw : ∀ x y, 0 ≤ w x y) {ι : Type*} (l : List ι) (v : ι → X → Bool → ℂ) (v' : X → Bool → ℂ)
    (hsum : (l.map fun b => 𝒲.lin (v b)).sum = 𝒲.lin v') (h1 : ‖𝒲.lin v'‖ ≤ 1) {r : ℝ}
    (h2 : (l.map fun b => ‖𝒲.lin (v b)‖ ^ 2).sum ≤ r) (hr : r ≤ 1 / 3) :
    ‖𝒲.W ((l.map fun b => 1 + 𝒲.lin (v b)).prod) - NormedSpace.exp (𝒲.W (𝒲.lin v'))‖ ≤
      6 * Real.exp 1 * r + Real.exp 3 * (2 * c ^ 2 * pairSum w v') := by
  have h3 : ∀ b ∈ l, ‖𝒲.lin (v b)‖ ≤ 1 := by
    intro b hb
    have h4 : ‖𝒲.lin (v b)‖ ^ 2 ≤ (l.map fun b => ‖𝒲.lin (v b)‖ ^ 2).sum :=
      List.single_le_sum (fun x hx => by
        obtain ⟨b', _, rfl⟩ := List.mem_map.1 hx
        positivity) _ (List.mem_map.2 ⟨b, hb, rfl⟩)
    have h5 := norm_nonneg (𝒲.lin (v b))
    nlinarith
  have h4 := norm_list_prod_sub_exp_le l (fun b => 𝒲.lin (v b)) (fun b b' => 𝒲.commute_lin _ _) h3
    (h2.trans hr)
  rw [hsum] at h4
  have h5 := 𝒲.norm_W_exp_sub_le hc hw v'
  have hr0 : 0 ≤ (l.map fun b => ‖𝒲.lin (v b)‖ ^ 2).sum := List.sum_nonneg fun x hx => by
    obtain ⟨b', _, rfl⟩ := List.mem_map.1 hx
    positivity
  have hp := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg c)) (pairSum_nonneg hw v')
  have h6 : 𝒲.W ((l.map fun b => 1 + 𝒲.lin (v b)).prod) - NormedSpace.exp (𝒲.W (𝒲.lin v')) =
      𝒲.W ((l.map fun b => 1 + 𝒲.lin (v b)).prod - NormedSpace.exp (𝒲.lin v')) +
        (𝒲.W (NormedSpace.exp (𝒲.lin v')) - NormedSpace.exp (𝒲.W (𝒲.lin v'))) := by
    rw [map_sub]
    abel
  rw [h6]
  refine (norm_add_le _ _).trans (add_le_add ((𝒲.norm_W _).trans (h4.trans ?_)) (h5.trans ?_))
  · gcongr
  · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hp

end Abstract

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- The coefficients `u(r)` of the paper. -/
noncomputable def uco {L : ℕ} (γ α : ℝ) (y : ZMod L → ℝ) (r : ZMod L) : ℂ :=
  Complex.exp (Complex.I * γ) * (Complex.exp (-(Complex.I * α)) * y r -
    Complex.exp (Complex.I * α) * y (r - 1))

theorem mem_sub_iff {R : Finset (Torus d L)} (hR : ∀ x, x + unitVec 0 ∈ R ↔ x ∈ R)
    (x : Torus d L) : x - unitVec 0 ∈ R ↔ x ∈ R := by
  rw [← hR, sub_add_cancel]

/-- The sum of the coefficients of all sources on the lines of `R`. -/
theorem sum_srcCoef_line (S : CellData C) (t' s γ α : ℝ) (R : Finset (Torus d L))
    (hR : ∀ x, x + unitVec 0 ∈ R ↔ x ∈ R) (y : ZMod L → ℝ) (x : Torus d L) (σ : Bool) :
    ∑ b, srcCoef S t' s γ (twist d L α) (lineSource R y) b x σ =
      if x ∈ R then (((srcB S t' s)⁻¹ : ℝ) : ℂ) *
        (if σ then starRingEnd ℂ (uco γ α y (x 0)) else uco γ α y (x 0)) else 0 := by
  classical
  have h1 : ∑ b, srcCoef S t' s γ (twist d L α) (lineSource R y) b x σ =
      ∑ j : Fin d, (((lineSource R y (x, j) / srcB S t' s : ℝ) : ℂ) *
        ph (γ - twist d L α (x, j)) σ - ((lineSource R y (x - unitVec j, j) / srcB S t' s : ℝ) : ℂ) *
          ph (γ + twist d L α (x - unitVec j, j)) σ) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : ∀ z : Torus d L, (x = z + unitVec j) = (x - unitVec j = z) := fun z =>
      propext sub_eq_iff_eq_add.symm
    simp only [srcCoef, bondEnd, h2, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [h1, Finset.sum_eq_single 0]
  · have h3 : (x - unitVec 0 : Torus d L) 0 = x 0 - 1 := by simp [unitVec]
    simp only [lineSource, twist, true_and, ite_true, mem_sub_iff hR, h3]
    by_cases hx : x ∈ R
    · simp only [hx, ite_true]
      have e1 : ∀ r : ℝ, ph (γ - r) false = Complex.exp (Complex.I * γ) *
          Complex.exp (-(Complex.I * r)) := by
        intro r
        rw [← Complex.exp_add]
        unfold ph
        congr 1
        push_cast
        ring_nf
      have e2 : ∀ r : ℝ, ph (γ + r) false = Complex.exp (Complex.I * γ) *
          Complex.exp (Complex.I * r) := by
        intro r
        rw [← Complex.exp_add]
        unfold ph
        congr 1
        push_cast
        ring_nf
      have e3 : ∀ r : ℝ, ph r true = starRingEnd ℂ (ph r false) := fun r => (conj_exp_I r).symm
      have hfalse : ((y (x 0) / srcB S t' s : ℝ) : ℂ) * ph (γ - α) false -
          ((y (x 0 - 1) / srcB S t' s : ℝ) : ℂ) * ph (γ + α) false =
          (((srcB S t' s)⁻¹ : ℝ) : ℂ) * uco γ α y (x 0) := by
        rw [e1, e2]
        unfold uco
        push_cast
        ring
      cases σ
      · simpa using hfalse
      · have h4 := congrArg (starRingEnd ℂ) hfalse
        simp only [map_sub, map_mul, Complex.conj_ofReal] at h4
        rw [e3, e3]
        simpa using h4
    · simp [hx]
  · intro j _ hj
    simp [lineSource, hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [NeZero d] in
theorem norm_uco_sq_le (γ α : ℝ) (y : ZMod L → ℝ) (r : ZMod L) :
    ‖uco γ α y r‖ ^ 2 ≤ 2 * y r ^ 2 + 2 * y (r - 1) ^ 2 := by
  have h1 : ∀ r : ℝ, ‖Complex.exp (Complex.I * r)‖ = 1 := fun r => by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I r
  have h2 : ‖Complex.exp (-(Complex.I * α))‖ = 1 := by
    rw [← h1 (-α)]
    congr 2
    push_cast
    ring
  have h3 : ‖uco γ α y r‖ ≤ |y r| + |y (r - 1)| := by
    unfold uco
    rw [norm_mul, h1, one_mul]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, h1, h2, Complex.norm_real, Complex.norm_real, one_mul, one_mul]
    rfl
  refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
  have h4 := sq_abs (y r)
  have h5 := sq_abs (y (r - 1))
  nlinarith [sq_nonneg (|y r| - |y (r - 1)|)]

/-- The sum of the squares of the coefficients `u` is at most four times the one of `y`. -/
theorem sum_uco_sq_le (γ α : ℝ) (R : Finset (Torus d L)) (hR : ∀ x, x + unitVec 0 ∈ R ↔ x ∈ R)
    (y : ZMod L → ℝ) :
    ∑ x ∈ R, ‖uco γ α y (x 0)‖ ^ 2 ≤ 4 * ∑ x ∈ R, y (x 0) ^ 2 := by
  have h1 : ∑ x ∈ R, y (x 0 - 1) ^ 2 = ∑ x ∈ R, y (x 0) ^ 2 := by
    refine Finset.sum_bij (fun x _ => x - unitVec 0) (fun x hx => (mem_sub_iff hR x).2 hx)
      (fun x _ x' _ h => sub_left_injective h) (fun x hx => ⟨x + unitVec 0, (hR x).2 hx, by simp⟩)
      fun x _ => ?_
    have : (x - unitVec 0 : Torus d L) 0 = x 0 - 1 := by simp [unitVec]
    rw [this]
  calc _ ≤ ∑ x ∈ R, (2 * y (x 0) ^ 2 + 2 * y (x 0 - 1) ^ 2) :=
        Finset.sum_le_sum fun x _ => norm_uco_sq_le γ α y (x 0)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]
        ring

/-- The sum of the squares of the line sources. -/
theorem sum_lineSource_sq (R : Finset (Torus d L)) (y : ZMod L → ℝ) :
    ∑ b, lineSource R y b ^ 2 = ∑ x ∈ R, y (x 0) ^ 2 := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single 0]
  · simp [lineSource, ite_pow]
  · intro j _ hj
    simp [lineSource, hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The constant of the errors in the field. -/
noncomputable def fldC (S : CellData C) (s K Kd : ℝ) : ℝ :=
  cW S s K ^ 2 * (96 * Real.exp 1 + 32 * Real.exp 3 * Kd)

/-- **Lemma 12.4 before the logarithm.** -/
theorem field_bound (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) {t' h s : ℝ} (ht' : 0 < t')
    (hs : 0 < s) {n : ℕ} (hn : 0 < n) (γ α : ℝ) {K : ℝ}
    (hB : ∀ M, 0 < M → LetterBounds (hamGen S t' h (twist d L α)) s M K)
    {p : Torus d L → Op (Mode d L C)} (hp : IsPairLimit S (hamGen S t' h (twist d L α)) s p)
    {Kd : ℝ} (hKd : ∀ x : Torus d L, ∑ y, Real.exp (-(tdist x y : ℝ)) ≤ Kd)
    (R : Finset (Torus d L)) (hR : ∀ x, x + unitVec 0 ∈ R ↔ x ∈ R) (y : ZMod L → ℝ)
    (h1 : cW S s K * (2 * ((srcB S t' s)⁻¹ * ∑ x ∈ R, ‖uco γ α y (x 0)‖)) ≤ 1)
    (h2 : 16 * cW S s K ^ 2 * ((srcB S t' s)⁻¹ ^ 2 * ∑ x ∈ R, y (x 0) ^ 2) ≤ 1 / 3)
    (h3 : Real.exp 1 * (fldC S s K Kd * ((srcB S t' s)⁻¹ ^ 2 * ∑ x ∈ R, y (x 0) ^ 2)) ≤ 1 / 2) :
    Real.exp (-(n * (2 * (Real.exp 1 *
        (fldC S s K Kd * ((srcB S t' s)⁻¹ ^ 2 * ∑ x ∈ R, y (x 0) ^ 2)))))) *
      reTr (NormedSpace.exp ((n : ℂ) • ((((srcB S t' s)⁻¹ : ℝ) : ℂ) •
        (∑ x ∈ R, (uco γ α y (x 0) • p x + starRingEnd ℂ (uco γ α y (x 0)) • (p x)ᴴ)) -
          ((s : ℝ) : ℂ) • hamGen S t' h (twist d L α)))) *
      Real.exp (-(n * (∑ x ∈ R, y (x 0) ^ 2) / 2)) ≤
        partitionGen S (n * s) t' h (twist d L α) *
          (partitionGen S (n * s) t' h (0 : Bond d L → ℝ) /
            partitionGen S (n * s) t' h (twist d L α)) ^ ((R.card : ℝ) / (L : ℝ) ^ d) := by
  classical
  set H := hamGen S t' h (twist d L α) with hH
  have hHh : H.IsHermitian := hamGen_isHermitian S t' h _
  have hBpos := srcB_pos S ht' hs
  set lam := (srcB S t' s)⁻¹ with hlam
  have hlam0 : 0 < lam := inv_pos.2 hBpos
  set Y2 := ∑ x ∈ R, y (x 0) ^ 2 with hY2
  have hY20 : 0 ≤ Y2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  set c := cW S s K with hc
  have hc0 : 0 ≤ c := cW_nonneg S s K
  have hKd0 : 0 ≤ Kd := (Finset.sum_nonneg fun y _ => (Real.exp_pos _).le).trans (hKd 0)
  set v : Torus d L → Bool → ℂ := fun x σ =>
    ∑ b, srcCoef S t' s γ (twist d L α) (lineSource R y) b x σ with hv
  set δ := fldC S s K Kd * (lam ^ 2 * Y2) with hδ
  have hsize : ∀ x, size v x = if x ∈ R then 2 * lam * ‖uco γ α y (x 0)‖ else 0 := by
    intro x
    unfold size
    simp only [hv, sum_srcCoef_line S t' s γ α R hR y, Fintype.sum_bool, ← hlam]
    by_cases hx : x ∈ R
    · have h4 : ∀ z : ℂ, ‖((lam : ℝ) : ℂ) * z‖ = lam * ‖z‖ := fun z => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
      simp only [hx, ite_true, Bool.false_eq_true, ite_false, h4, RCLike.norm_conj]
      ring
    · simp [hx]
  have hsum1 : ∑ x, size v x = 2 * (lam * ∑ x ∈ R, ‖uco γ α y (x 0)‖) := by
    simp only [hsize, Finset.sum_ite_mem, Finset.univ_inter]
    rw [← Finset.mul_sum]
    ring
  have hsum2 : ∑ x, size v x ^ 2 ≤ 16 * (lam ^ 2 * Y2) := by
    simp only [hsize, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_ite_mem, Finset.univ_inter, mul_pow]
    rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (sum_uco_sq_le γ α R hR y)
      (show 0 ≤ 2 ^ 2 * lam ^ 2 by positivity)
    refine this.trans (le_of_eq ?_)
    ring
  set S1 := ∑ x, size v x with hS1
  set XX : Op (Mode d L C) := ((lam : ℝ) : ℂ) •
    ∑ x ∈ R, (uco γ α y (x 0) • p x + starRingEnd ℂ (uco γ α y (x 0)) • (p x)ᴴ) with hXX
  have hXXeq : ∑ x, ∑ σ, v x σ • ppart p x σ = XX := by
    simp only [hv, sum_srcCoef_line S t' s γ α R hR y, Fintype.sum_bool, ppart]
    rw [hXX, Finset.smul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ R)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun x => x ∉ R) fun x hx => by
      simp [(Finset.mem_filter.1 hx).2], add_zero]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [hx, ite_true, Bool.false_eq_true, ite_false]
    rw [smul_add, smul_smul, smul_smul, add_comm]
  -- the operators for finitely many slices
  have hest : ∀ (M : ℕ) (hM : 0 < M),
      ‖(winAlg S hM (hB M hM)).W (((Finset.univ : Finset (Bond d L)).toList.map fun b =>
        1 + (winAlg S hM (hB M hM)).lin
          (srcCoef S t' s γ (twist d L α) (lineSource R y) b)).prod) -
        NormedSpace.exp ((winAlg S hM (hB M hM)).W ((winAlg S hM (hB M hM)).lin v))‖ ≤
      δ + 1 / M * (Real.exp 3 * (2 * c ^ 2 * S1 ^ 2)) ∧
      ‖(winAlg S hM (hB M hM)).W ((winAlg S hM (hB M hM)).lin v)‖ ≤ 1 := by
    intro M hM
    have h4 : ‖(winAlg S hM (hB M hM)).lin v‖ ≤ 1 := by
      refine ((winAlg S hM (hB M hM)).norm_lin_le v).trans ?_
      rw [← hS1, hsum1]
      exact h1
    refine ⟨?_, ((winAlg S hM (hB M hM)).norm_W _).trans h4⟩
    have h5 : ((Finset.univ : Finset (Bond d L)).toList.map fun b => ‖(winAlg S hM (hB M hM)).lin
        (srcCoef S t' s γ (twist d L α) (lineSource R y) b)‖ ^ 2).sum ≤
          16 * c ^ 2 * (lam ^ 2 * Y2) := by
      rw [Finset.sum_map_toList, hY2, ← sum_lineSource_sq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      have h6 := ((winAlg S hM (hB M hM)).norm_lin_le _).trans (mul_le_mul_of_nonneg_left
        (sum_size_srcCoef_le S t' s γ (twist d L α) (lineSource R y) b) hc0)
      refine (pow_le_pow_left₀ (norm_nonneg _) h6 2).trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, sq_abs, div_pow, hlam]
      field_simp
      ring
    refine ((winAlg S hM (hB M hM)).norm_W_prod_sub_le hc0 (wt_nonneg M) _ _ v
      (lin_sum hM (hB M hM) _) h4 h5 h2).trans ?_
    have h7 := (pairSum_le hKd M v).trans
      (add_le_add (mul_le_mul_of_nonneg_left hsum2 hKd0) le_rfl)
    have h8 := mul_le_mul_of_nonneg_left h7
      (show 0 ≤ Real.exp 3 * (2 * c ^ 2) by positivity)
    have h9 : δ = 6 * Real.exp 1 * (16 * c ^ 2 * (lam ^ 2 * Y2)) +
        Real.exp 3 * (2 * c ^ 2) * (Kd * (16 * (lam ^ 2 * Y2))) := by
      rw [hδ]
      unfold fldC
      rw [← hc]
      ring
    rw [h9, ← mul_assoc (Real.exp 3)]
    refine (add_le_add le_rfl h8).trans (le_of_eq ?_)
    ring
  set Γ : ℕ → Op (Mode d L C) := fun M => if hM : 0 < M then
    (winAlg S hM (hB M hM)).W (((Finset.univ : Finset (Bond d L)).toList.map fun b =>
      1 + (winAlg S hM (hB M hM)).lin
        (srcCoef S t' s γ (twist d L α) (lineSource R y) b)).prod) else 0 with hΓ
  set XM : ℕ → Op (Mode d L C) := fun M => if hM : 0 < M then
    (winAlg S hM (hB M hM)).W ((winAlg S hM (hB M hM)).lin v) else 0 with hXM
  have hXlim : Filter.Tendsto XM 𝒰 (𝓝 XX) := by
    rw [← hXXeq]
    exact tendsto_W_lin hHh hB hp v
  have hXn : ‖XX‖ ≤ 1 := by
    refine le_of_tendsto hXlim.norm ?_
    filter_upwards [eventually_pos] with M hM
    simp only [hXM, dite_eq_left hM]
    exact (hest M hM).2
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    unfold fldC
    positivity
  obtain ⟨G, hG⟩ := exists_lim Γ (Real.exp 1 + (δ + 1 * (Real.exp 3 * (2 * c ^ 2 * S1 ^ 2)))) (by
    intro M hM
    simp only [hΓ, dite_eq_left hM]
    have h4 := (hest M hM).1
    have h5 : ‖NormedSpace.exp ((winAlg S hM (hB M hM)).W ((winAlg S hM (hB M hM)).lin v))‖ ≤
        Real.exp 1 := (norm_exp_le _).trans (Real.exp_le_exp.2 (hest M hM).2)
    have h6 : (1 : ℝ) / M ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hM)]
      exact_mod_cast hM
    have h7 := mul_le_mul_of_nonneg_right h6
      (show 0 ≤ Real.exp 3 * (2 * c ^ 2 * S1 ^ 2) by positivity)
    have h8 := norm_le_norm_add_norm_sub' ((winAlg S hM (hB M hM)).W
      (((Finset.univ : Finset (Bond d L)).toList.map fun b => 1 + (winAlg S hM (hB M hM)).lin
        (srcCoef S t' s γ (twist d L α) (lineSource R y) b)).prod))
      (NormedSpace.exp ((winAlg S hM (hB M hM)).W ((winAlg S hM (hB M hM)).lin v)))
    linarith)
  have hGh : G.IsHermitian := by
    have hct : Continuous fun X : Op (Mode d L C) => Xᴴ := continuous_star
    refine tendsto_nhds_unique (((hct.tendsto G).comp hG)) (hG.congr' ?_)
    filter_upwards [eventually_pos] with M hM
    simp only [Function.comp, hΓ, dite_eq_left hM]
    exact (isHermitian_W_prod S hHh hM (hB M hM) t' γ (twist d L α) (lineSource R y)).symm
  have hXXh : XX.IsHermitian := by
    refine IsHermitian.real_smul_complex (isHermitian_finset_sum _ _ fun x _ => ?_) lam
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, add_comm]
    simp
  have hGX : ‖G - NormedSpace.exp XX‖ ≤ δ := by
    have hexp : Filter.Tendsto (fun M => NormedSpace.exp (XM M)) 𝒰 (𝓝 (NormedSpace.exp XX)) := by
      have hct : Continuous (NormedSpace.exp : Op (Mode d L C) → Op (Mode d L C)) := by
        let _ : NormedAlgebra ℚ (Op (Mode d L C)) := NormedAlgebra.restrictScalars ℚ ℂ _
        exact NormedSpace.exp_continuous
      exact (hct.tendsto XX).comp hXlim
    have h4 : Filter.Tendsto (fun M : ℕ => δ + 1 / M * (Real.exp 3 * (2 * c ^ 2 * S1 ^ 2))) 𝒰
        (𝓝 (δ + 0 * (Real.exp 3 * (2 * c ^ 2 * S1 ^ 2)))) :=
      tendsto_const_nhds.add (tendsto_one_div.mul_const _)
    rw [zero_mul, add_zero] at h4
    refine le_of_tendsto_of_tendsto (hG.sub hexp).norm h4 ?_
    filter_upwards [eventually_pos] with M hM
    simp only [hΓ, hXM, dite_eq_left hM]
    exact (hest M hM).1
  have htr := trace_field_ge hHh hXXh hGh hXn hGX h3 hn s
  -- the domination of the sources on the lines
  have hφ : (fun (_ : Fin n) (b : Bond d L) => Real.arctan (lineSource R y b)) =
      fun _ => lineSource R fun r => Real.arctan (y r) := by
    funext _ b
    unfold lineSource
    split_ifs <;> simp
  have hdom := Zlim_lines_le S hL hL4 ht' hs h γ α n R hR fun r => Real.arctan (y r)
  rw [← hφ] at hdom
  have hF : Filter.Tendsto (fun M => reTr ((ex H (-(s / 2)) * Γ M * ex H (-(s / 2))) ^ n)) 𝒰
      (𝓝 (reTr ((ex H (-(s / 2)) * G * ex H (-(s / 2))) ^ n))) :=
    (reTr.continuous.tendsto _).comp (((hG.const_mul _).mul_const _).pow n)
  set κ : ℝ := (∏ b, Real.cos (Real.arctan (lineSource R y b))) ^ n with hκ
  have hκpos : 0 < κ := pow_pos (prod_cos_pos _) n
  have hfin := limit_le S t' h s γ n (twist d L α)
    (fun _ b => Real.arctan (lineSource R y b)) hF (κ := κ) (fun M hM => by
      rw [Zsrc_eq S hM t' h γ n (twist d L α) (lineSource R y) (hB M hM), norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (prod_cos_pos _).le, ← hκ, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hκpos.le
      simp only [hΓ, dite_eq_left hM]
      exact Complex.re_le_norm _) hdom
  have hκge := prod_cos_ge (lineSource R y) n
  rw [sum_lineSource_sq, ← hκ, ← hY2] at hκge
  refine le_trans ?_ hfin
  have hT : 0 ≤ Real.exp (-(n * (2 * (Real.exp 1 * δ)))) *
      reTr (NormedSpace.exp ((n : ℂ) • (XX - ((s : ℝ) : ℂ) • H))) := by
    refine mul_nonneg (Real.exp_pos _).le (le_of_lt ?_)
    refine trace_exp_pos ?_
    have := IsHermitian.real_smul_complex
      (hXXh.sub (IsHermitian.real_smul_complex hHh s)) (n : ℝ)
    simpa using this
  exact mul_le_mul htr hκge (Real.exp_pos _).le (hT.trans htr)

end MeissnerFlux.Src
