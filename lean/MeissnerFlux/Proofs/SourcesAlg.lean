-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Exponentials of commuting symbols (proof of Lemma 12.4 of the paper)

A window is a linear map `W` from a normed algebra `𝔅` of symbols to operators. The symbols `Q x b`
of the pairs commute. A symbol can be taken out of the window at the price of its commutator with an
element `N x` that counts the events near the cell `x`.
-/

@[expose] public section

namespace MeissnerFlux.Src

open scoped Topology

section Banach

variable {𝔅 : Type*} [NormedRing 𝔅] [NormOneClass 𝔅] [NormedAlgebra ℂ 𝔅] [CompleteSpace 𝔅]

theorem norm_exp_le' (X : 𝔅) : ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  rw [NormedSpace.exp_eq_tsum ℂ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X)).trans ?_
  refine Summable.tsum_le_tsum (fun k => ?_) (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X)
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖X‖)
  rw [norm_smul, smul_eq_mul]
  gcongr
  · simp
  · exact norm_pow_le X k

omit [NormOneClass 𝔅] in
theorem exp_add_comm {X Y : 𝔅} (h : Commute X Y) :
    NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y := by
  let _ : NormedAlgebra ℚ 𝔅 := NormedAlgebra.restrictScalars ℚ ℂ 𝔅
  exact NormedSpace.exp_add_of_commute h

theorem norm_exp_sub_one_sub_le (X : 𝔅) (hX : ‖X‖ ≤ 1) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ ‖X‖ ^ 2 := by
  have h1 : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • X ^ k) (NormedSpace.exp X) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) X).hasSum
  have h2 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • ‖X‖ ^ k) (Real.exp ‖X‖) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖X‖).hasSum
  have h1' := (hasSum_nat_add_iff' 2).2 h1
  have h2' := (hasSum_nat_add_iff' 2).2 h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one,
    inv_one, pow_zero, one_smul, zero_add, Nat.factorial_one, pow_one] at h1' h2'
  have h3 : ‖NormedSpace.exp X - (1 + X)‖ ≤ Real.exp ‖X‖ - (1 + ‖X‖) := by
    rw [← h1'.tsum_eq, ← h2'.tsum_eq]
    have hle : ∀ k : ℕ, ‖(((k + 2).factorial : ℂ)⁻¹) • X ^ (k + 2)‖ ≤
        (((k + 2).factorial : ℝ)⁻¹) • ‖X‖ ^ (k + 2) := by
      intro k
      rw [norm_smul, smul_eq_mul]
      gcongr
      · simp
      · exact norm_pow_le X (k + 2)
    exact tsum_of_norm_bounded h2'.summable.hasSum hle
  have h4 := Real.norm_exp_sub_one_sub_id_le (x := ‖X‖) (by simpa using hX)
  rw [norm_norm] at h4
  rw [sub_sub]
  refine h3.trans ?_
  rw [← sub_sub]
  exact (le_abs_self _).trans h4

/-! ### Products of factors close to one -/

theorem norm_list_prod_sub_one_le {ι : Type*} (l : List ι) (Z : ι → 𝔅) :
    ‖(l.map fun b => 1 + Z b).prod - 1‖ ≤ Real.exp (l.map fun b => ‖Z b‖).sum - 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    set P := (l.map fun b => 1 + Z b).prod
    set s := (l.map fun b => ‖Z b‖).sum
    have h1 : (1 + Z b) * P - 1 = (P - 1) + Z b * P := by noncomm_ring
    have h2 : ‖P‖ ≤ Real.exp s := by
      have h3 : ‖P‖ ≤ ‖P - 1‖ + ‖(1 : 𝔅)‖ := by
        have := norm_add_le (P - 1) 1
        rwa [sub_add_cancel] at this
      rw [norm_one] at h3
      linarith
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h4 := (norm_mul_le (Z b) P).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    have h5 : 1 + ‖Z b‖ ≤ Real.exp ‖Z b‖ := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    have h6 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos s).le
    rw [Real.exp_add]
    linarith

/-- The product of the factors `1 + Y b` is close to the exponential of the sum. -/
theorem norm_list_prod_sub_exp_le {ι : Type*} (l : List ι) (Y : ι → 𝔅)
    (hcomm : ∀ b b', Commute (Y b) (Y b')) (hY : ∀ b ∈ l, ‖Y b‖ ≤ 1)
    (hsum : (l.map fun b => ‖Y b‖ ^ 2).sum ≤ 1 / 3) :
    ‖(l.map fun b => 1 + Y b).prod - NormedSpace.exp (l.map Y).sum‖ ≤
      6 * Real.exp ‖(l.map Y).sum‖ * (l.map fun b => ‖Y b‖ ^ 2).sum := by
  set Z : ι → 𝔅 := fun b => NormedSpace.exp (-Y b) * (1 + Y b) - 1 with hZ
  have hinv : ∀ b, NormedSpace.exp (Y b) * NormedSpace.exp (-Y b) = 1 := by
    intro b
    rw [← exp_add_comm ((Commute.refl (Y b)).neg_right), add_neg_cancel,
      NormedSpace.exp_zero]
  have hfac : ∀ b, 1 + Y b = NormedSpace.exp (Y b) * (1 + Z b) := by
    intro b
    simp only [hZ, add_sub_cancel]
    rw [← mul_assoc, hinv, one_mul]
  have hZcomm : ∀ b X, (∀ b', Commute (Y b') X) → Commute (Z b) X := by
    intro b X hX
    refine Commute.sub_left (Commute.mul_left ?_ ?_) (Commute.one_left X)
    · exact ((hX b).neg_left.symm.exp_right).symm
    · exact (Commute.one_left X).add_left (hX b)
  have hprod : ∀ l : List ι, (l.map fun b => 1 + Y b).prod =
      NormedSpace.exp (l.map Y).sum * (l.map fun b => 1 + Z b).prod := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      have hsumc : ∀ b', Commute (Y b') (l.map Y).sum := by
        intro b'
        refine Commute.list_sum_right _ _ fun X hX => ?_
        obtain ⟨b'', _, rfl⟩ := List.mem_map.1 hX
        exact hcomm b' b''
      have h1 : Commute (1 + Z b) (NormedSpace.exp (l.map Y).sum) :=
        (Commute.one_left _).add_left (hZcomm b _ fun b' => (hsumc b').exp_right)
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, List.map_cons,
        List.prod_cons, ih, exp_add_comm (hsumc b), hfac b]
      calc _ = NormedSpace.exp (Y b) * ((1 + Z b) * NormedSpace.exp (l.map Y).sum) *
            (l.map fun b => 1 + Z b).prod := by simp only [mul_assoc]
        _ = _ := by
            rw [h1.eq]
            simp only [mul_assoc]
  have hZn : ∀ b ∈ l, ‖Z b‖ ≤ 3 * ‖Y b‖ ^ 2 := by
    intro b hb
    have h1 : Z b = (NormedSpace.exp (-Y b) - 1 - -Y b) * (1 + Y b) - Y b * Y b := by
      simp only [hZ]
      noncomm_ring
    have h2 := norm_exp_sub_one_sub_le (-Y b) (by rw [norm_neg]; exact hY b hb)
    rw [norm_neg] at h2
    have h3 : ‖1 + Y b‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      linarith [hY b hb]
    have h4 := mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
    have h5 := (norm_mul_le (NormedSpace.exp (-Y b) - 1 - -Y b) (1 + Y b)).trans h4
    have h6 := norm_mul_le (Y b) (Y b)
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    nlinarith
  have hZsum : (l.map fun b => ‖Z b‖).sum ≤ 3 * (l.map fun b => ‖Y b‖ ^ 2).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum hZn
  have hZ0 : 0 ≤ (l.map fun b => ‖Z b‖).sum :=
    List.sum_nonneg fun r hr => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hr
      exact norm_nonneg _
  have hP := norm_list_prod_sub_one_le l Z
  have hexp : Real.exp (l.map fun b => ‖Z b‖).sum - 1 ≤ 2 * (l.map fun b => ‖Z b‖).sum := by
    have h1 : |(l.map fun b => ‖Z b‖).sum| ≤ 1 := by
      rw [abs_of_nonneg hZ0]
      linarith
    have h2 := Real.norm_exp_sub_one_sub_id_le h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h2
    have h3 := (le_abs_self _).trans h2
    rw [abs_of_nonneg hZ0] at h1
    nlinarith
  rw [hprod l]
  have h1 : NormedSpace.exp (l.map Y).sum * (l.map fun b => 1 + Z b).prod -
      NormedSpace.exp (l.map Y).sum =
      NormedSpace.exp (l.map Y).sum * ((l.map fun b => 1 + Z b).prod - 1) := by noncomm_ring
  rw [h1]
  refine (norm_mul_le _ _).trans ?_
  have h2 := norm_exp_le' (l.map Y).sum
  calc _ ≤ Real.exp ‖(l.map Y).sum‖ * (6 * (l.map fun b => ‖Y b‖ ^ 2).sum) := by
        refine mul_le_mul h2 ?_ (norm_nonneg _) (Real.exp_pos _).le
        linarith
    _ = _ := by ring

/-- The product of the factors `1 + z Y b` as a polynomial in `z`. -/
theorem exists_coeff_list_prod {ι : Type*} (l : List ι) (Y : ι → 𝔅)
    (hcomm : ∀ b b', Commute (Y b) (Y b')) :
    ∃ q : ℕ → 𝔅, (∀ z : ℂ, (l.map fun b => 1 + z • Y b).prod =
      ∑ k ∈ Finset.range (l.length + 1), z ^ k • q k) ∧ q 0 = 1 ∧ q 1 = (l.map Y).sum ∧
      (2 : ℂ) • q 2 = (l.map Y).sum * (l.map Y).sum - (l.map fun b => Y b * Y b).sum ∧
      (∀ k, l.length < k → q k = 0) ∧ ∀ k, ‖q k‖ ≤ (l.map fun b => 1 + ‖Y b‖).prod := by
  induction l with
  | nil =>
    refine ⟨fun k => if k = 0 then 1 else 0, fun z => by simp, by simp, by simp, by simp,
      fun k hk => by simp at hk; simp [hk.ne'], fun k => ?_⟩
    by_cases hk : k = 0 <;> simp [hk]
  | cons b l ih =>
    obtain ⟨q, h1, h2, h3, h4, h5, h6⟩ := ih
    have hsumc : Commute (Y b) (l.map Y).sum := by
      refine Commute.list_sum_right _ _ fun X hX => ?_
      obtain ⟨b'', _, rfl⟩ := List.mem_map.1 hX
      exact hcomm b b''
    refine ⟨fun k => q k + if k = 0 then 0 else Y b * q (k - 1), fun z => ?_, by simp [h2],
      by simp [h2, h3, add_comm], ?_, fun k hk => ?_, fun k => ?_⟩
    · rw [List.map_cons, List.prod_cons, h1, List.length_cons]
      simp only [smul_add, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ (fun k => z ^ k • q k) (l.length + 1), h5 _ (Nat.lt_succ_self _),
        smul_zero, add_zero, Finset.sum_range_succ' (fun k => z ^ k • _) (l.length + 1), add_mul,
        one_mul, Finset.mul_sum]
      simp only [ite_true, smul_zero, add_zero, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false,
        Nat.add_eq_zero_iff, one_ne_zero, and_false]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_smul_comm, pow_succ']
    · simp only [List.map_cons, List.sum_cons, smul_add, h4]
      rw [ite_eq_right (by norm_num), show 2 - 1 = 1 from rfl, h3, two_smul]
      simp only [add_mul, mul_add]
      rw [← hsumc.eq]
      abel
    · rw [List.length_cons] at hk
      simp only
      rw [h5 k (by omega), ite_eq_right (by omega), h5 (k - 1) (by omega), mul_zero, add_zero]
    · rw [List.map_cons, List.prod_cons]
      set P := (l.map fun b => 1 + ‖Y b‖).prod
      have hP : 0 ≤ P := (norm_nonneg _).trans (h6 0)
      refine (norm_add_le _ _).trans ?_
      rw [add_mul, one_mul]
      refine add_le_add (h6 k) ?_
      split_ifs
      · rw [norm_zero]
        positivity
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h6 _) (norm_nonneg _))

/-! ### The commutator with an exponential -/

theorem hasDerivAt_exp_real_smul (X : 𝔅) (t : ℝ) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp (r • X)) (NormedSpace.exp (t • X) * X) t :=
  hasDerivAt_exp_smul_const (𝕂 := ℝ) X t

theorem hasDerivAt_exp_neg_smul (X : 𝔅) (t : ℝ) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp ((-r) • X))
      (-(NormedSpace.exp ((-t) • X) * X)) t := by
  have h3 := (hasDerivAt_exp_real_smul X (-t)).scomp t (hasDerivAt_neg t)
  rwa [neg_one_smul] at h3

theorem exp_mul_exp_neg (X : 𝔅) (t : ℝ) :
    NormedSpace.exp (t • X) * NormedSpace.exp ((-t) • X) = 1 := by
  rw [← exp_add_comm (((Commute.refl X).smul_left _).smul_right _), ← add_smul,
    add_neg_cancel, zero_smul, NormedSpace.exp_zero]

theorem exp_neg_mul_exp (X : 𝔅) (t : ℝ) :
    NormedSpace.exp ((-t) • X) * NormedSpace.exp (t • X) = 1 := by
  have := exp_mul_exp_neg X (-t)
  rwa [neg_neg] at this

theorem commutator_exp {X N : 𝔅} (h : Commute X (X * N - N * X)) (t : ℝ) :
    NormedSpace.exp (t • X) * N - N * NormedSpace.exp (t • X) =
      t • ((X * N - N * X) * NormedSpace.exp (t • X)) := by
  set Y := X * N - N * X with hY
  have hder : ∀ r : ℝ, HasDerivAt (fun r : ℝ => NormedSpace.exp (r • X) * N *
      NormedSpace.exp ((-r) • X) - r • Y) 0 r := by
    intro r
    have h1 := hasDerivAt_exp_real_smul X r
    have h2 : HasDerivAt (fun r : ℝ => NormedSpace.exp ((-r) • X))
        (-(NormedSpace.exp ((-r) • X) * X)) r := hasDerivAt_exp_neg_smul X r
    have h4 := ((h1.mul_const N).mul h2).sub ((hasDerivAt_id r).smul_const Y)
    refine h4.congr_deriv ?_
    have h5 : NormedSpace.exp ((-r) • X) * X = X * NormedSpace.exp ((-r) • X) :=
      (((Commute.refl X).smul_right (-r)).exp_right.eq).symm
    have h6 : NormedSpace.exp (r • X) * Y = Y * NormedSpace.exp (r • X) :=
      ((h.symm.smul_right r).exp_right.eq).symm
    rw [h5, one_smul]
    calc _ = NormedSpace.exp (r • X) * Y * NormedSpace.exp ((-r) • X) - Y := by
          rw [hY]
          noncomm_ring
      _ = 0 := by rw [h6, mul_assoc, exp_mul_exp_neg, mul_one, sub_self]
  have hconst := is_const_of_deriv_eq_zero (𝕜 := ℝ) (fun r => (hder r).differentiableAt)
    (fun r => (hder r).deriv) t 0
  simp only [zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one, sub_zero] at hconst
  have h7 : NormedSpace.exp (t • X) * N * NormedSpace.exp ((-t) • X) = N + t • Y :=
    sub_eq_iff_eq_add.1 hconst
  have h8 := congrArg (· * NormedSpace.exp (t • X)) h7
  simp only [mul_assoc, exp_neg_mul_exp, mul_one, add_mul, smul_mul_assoc] at h8
  rw [h8]
  abel

end Banach

/-! ### Windows -/

/-- What the later sections use about one window: a linear map `W` from an algebra of symbols, the
commuting symbols `Q x b` of the pairs and the counting elements `N x`. -/
structure WinAlg (𝔅 : Type*) [NormedRing 𝔅] [NormedAlgebra ℂ 𝔅] (𝔸 : Type*) [NormedRing 𝔸]
    [NormedAlgebra ℂ 𝔸] (X : Type*) (c : ℝ) (w : X → X → ℝ) where
  W : 𝔅 →ₗ[ℂ] 𝔸
  W_one : W 1 = 1
  norm_W : ∀ D, ‖W D‖ ≤ ‖D‖
  Q : X → Bool → 𝔅
  norm_Q : ∀ x b, ‖Q x b‖ ≤ c
  comm_Q : ∀ x b y b', Commute (Q x b) (Q y b')
  N : X → 𝔅
  comm_N : ∀ x y b, Q y b * N x - N x * Q y b = ((2 * w x y : ℝ) : ℂ) • Q y b
  exch : ∀ x b D, ‖W (D * Q x b) - W (Q x b) * W D‖ ≤ c * ‖D * N x - N x * D‖

namespace WinAlg

variable {𝔅 : Type*} [NormedRing 𝔅] [NormOneClass 𝔅] [NormedAlgebra ℂ 𝔅] [CompleteSpace 𝔅]
  {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  {X : Type*} [Fintype X] {c : ℝ} {w : X → X → ℝ} (𝒲 : WinAlg 𝔅 𝔸 X c w)

/-- The linear combination of the symbols with the coefficients `v`. -/
noncomputable def lin (v : X → Bool → ℂ) : 𝔅 := ∑ x, ∑ b, v x b • 𝒲.Q x b

/-- The size of the coefficients at one cell. -/
noncomputable def _root_.MeissnerFlux.Src.size (v : X → Bool → ℂ) (x : X) : ℝ := ∑ b, ‖v x b‖

omit [Fintype X] in
theorem _root_.MeissnerFlux.Src.size_nonneg (v : X → Bool → ℂ) (x : X) : 0 ≤ size v x :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

omit [NormOneClass 𝔅] [CompleteSpace 𝔅] [NormOneClass 𝔸] [CompleteSpace 𝔸] in
theorem norm_lin_le (v : X → Bool → ℂ) : ‖𝒲.lin v‖ ≤ c * ∑ x, size v x := by
  unfold lin size
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (𝒲.norm_Q x b) (norm_nonneg _)

omit [NormOneClass 𝔅] [CompleteSpace 𝔅] [NormOneClass 𝔸] [CompleteSpace 𝔸] in
theorem commute_lin (v v' : X → Bool → ℂ) : Commute (𝒲.lin v) (𝒲.lin v') := by
  unfold lin
  refine Commute.sum_left _ _ _ fun x _ => Commute.sum_left _ _ _ fun b _ =>
    Commute.sum_right _ _ _ fun y _ => Commute.sum_right _ _ _ fun b' _ => ?_
  exact ((𝒲.comm_Q x b y b').smul_left _).smul_right _

omit [NormOneClass 𝔅] [CompleteSpace 𝔅] [NormOneClass 𝔸] [CompleteSpace 𝔸] in
theorem lin_comm_N (v : X → Bool → ℂ) (x : X) :
    𝒲.lin v * 𝒲.N x - 𝒲.N x * 𝒲.lin v =
      𝒲.lin fun y b => ((2 * w x y : ℝ) : ℂ) * v y b := by
  unfold lin
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, 𝒲.comm_N, smul_smul, mul_comm]

omit [Fintype X] in
theorem _root_.MeissnerFlux.Src.size_smul (r : ℝ) (hr : 0 ≤ r) (v : X → Bool → ℂ) (y : X) :
    size (fun y b => ((r : ℝ) : ℂ) * v y b) y = r * size v y := by
  unfold size
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]

omit [NormOneClass 𝔅] [CompleteSpace 𝔅] [NormOneClass 𝔸] [CompleteSpace 𝔸] in
theorem norm_lin_comm_N_le (hw : ∀ x y, 0 ≤ w x y) (v : X → Bool → ℂ) (x : X) :
    ‖𝒲.lin v * 𝒲.N x - 𝒲.N x * 𝒲.lin v‖ ≤ 2 * c * ∑ y, w x y * size v y := by
  rw [lin_comm_N]
  refine (𝒲.norm_lin_le _).trans (le_of_eq ?_)
  have h1 : ∀ y, size (fun y b => ((2 * w x y : ℝ) : ℂ) * v y b) y = 2 * w x y * size v y := by
    intro y
    unfold size
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := hw x y; positivity)]
  rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

omit [NormOneClass 𝔅] [CompleteSpace 𝔅] [NormOneClass 𝔸] [CompleteSpace 𝔸] in
theorem exch_lin (v : X → Bool → ℂ) (D : 𝔅) :
    ‖𝒲.W (D * 𝒲.lin v) - 𝒲.W (𝒲.lin v) * 𝒲.W D‖ ≤
      c * ∑ x, size v x * ‖D * 𝒲.N x - 𝒲.N x * D‖ := by
  have h1 : 𝒲.W (D * 𝒲.lin v) - 𝒲.W (𝒲.lin v) * 𝒲.W D =
      ∑ x, ∑ b, v x b • (𝒲.W (D * 𝒲.Q x b) - 𝒲.W (𝒲.Q x b) * 𝒲.W D) := by
    unfold lin
    simp only [Finset.mul_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_smul_comm,
      map_smul, smul_mul_assoc, smul_sub]
  rw [h1, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  unfold size
  rw [Finset.sum_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_smul]
  calc _ ≤ ‖v x b‖ * (c * ‖D * 𝒲.N x - 𝒲.N x * D‖) :=
        mul_le_mul_of_nonneg_left (𝒲.exch x b D) (norm_nonneg _)
    _ = _ := by ring

/-- The sum that bounds all errors of the exchanges. -/
noncomputable def _root_.MeissnerFlux.Src.pairSum (w : X → X → ℝ) (v : X → Bool → ℂ) : ℝ :=
  ∑ x, size v x * ∑ y, w x y * size v y

theorem _root_.MeissnerFlux.Src.pairSum_nonneg (hw : ∀ x y, 0 ≤ w x y) (v : X → Bool → ℂ) :
    0 ≤ pairSum w v :=
  Finset.sum_nonneg fun x _ => mul_nonneg (size_nonneg v x)
    (Finset.sum_nonneg fun y _ => mul_nonneg (hw x y) (size_nonneg v y))

omit [NormOneClass 𝔅] [CompleteSpace 𝔅] [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- Two sources in the same window. -/
theorem norm_W_sq_sub_le (hc : 0 ≤ c) (hw : ∀ x y, 0 ≤ w x y) (v : X → Bool → ℂ) :
    ‖𝒲.W (𝒲.lin v * 𝒲.lin v) - 𝒲.W (𝒲.lin v) * 𝒲.W (𝒲.lin v)‖ ≤ 2 * c ^ 2 * pairSum w v := by
  refine (𝒲.exch_lin v (𝒲.lin v)).trans ?_
  unfold pairSum
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc _ ≤ c * (size v x * (2 * c * ∑ y, w x y * size v y)) := by
        refine mul_le_mul_of_nonneg_left ?_ hc
        exact mul_le_mul_of_nonneg_left (𝒲.norm_lin_comm_N_le hw v x) (size_nonneg v x)
    _ = _ := by ring

/-- The expansion of a window with sources in the strength `ε` of the sources. -/
theorem exists_coeff (hc : 0 ≤ c) (hw : ∀ x y, 0 ≤ w x y) {ι : Type*} (l : List ι)
    (v : ι → X → Bool → ℂ) (v' : X → Bool → ℂ)
    (hsum : (l.map fun b => 𝒲.lin (v b)).sum = 𝒲.lin v') :
    ∃ a : ℕ → 𝔸, a 0 = 1 ∧ a 1 = 𝒲.W (𝒲.lin v') ∧
      ‖(2 : ℂ) • a 2 - a 1 * a 1‖ ≤ 2 * c ^ 2 * pairSum w v' +
        (l.map fun b => ‖𝒲.lin (v b)‖ ^ 2).sum ∧
      (∀ k, ‖a k‖ ≤ (l.map fun b => 1 + ‖𝒲.lin (v b)‖).prod) ∧
      ∀ z : ℂ, 𝒲.W ((l.map fun b => 1 + z • 𝒲.lin (v b)).prod) =
        ∑ k ∈ Finset.range (l.length + 3), z ^ k • a k := by
  obtain ⟨q, h1, h2, h3, h4, h5, h6⟩ := exists_coeff_list_prod l (fun b => 𝒲.lin (v b))
    fun b b' => 𝒲.commute_lin _ _
  refine ⟨fun k => 𝒲.W (q k), ?_, ?_, ?_, fun k => (𝒲.norm_W _).trans (h6 k), fun z => ?_⟩
  · simp only [h2, 𝒲.W_one]
  · simp only [h3, hsum]
  · have h7 : (2 : ℂ) • 𝒲.W (q 2) - 𝒲.W (q 1) * 𝒲.W (q 1) =
        (𝒲.W (𝒲.lin v' * 𝒲.lin v') - 𝒲.W (𝒲.lin v') * 𝒲.W (𝒲.lin v')) -
          𝒲.W (l.map fun b => 𝒲.lin (v b) * 𝒲.lin (v b)).sum := by
      rw [← map_smul, h4, map_sub, h3, hsum]
      abel
    have h8 : ∀ l : List ι, ‖(l.map fun b => 𝒲.lin (v b) * 𝒲.lin (v b)).sum‖ ≤
        (l.map fun b => ‖𝒲.lin (v b)‖ ^ 2).sum := by
      intro l
      induction l with
      | nil => simp
      | cons b l ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        refine (norm_add_le _ _).trans (add_le_add ?_ ih)
        rw [sq]
        exact norm_mul_le _ _
    rw [h7]
    exact (norm_sub_le _ _).trans (add_le_add (𝒲.norm_W_sq_sub_le hc hw v')
      ((𝒲.norm_W _).trans (h8 l)))
  · rw [h1, map_sum]
    simp only [map_smul]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    rw [h5 k (by simpa using hk), map_zero, smul_zero]

/-- The window with the exponential of a source is close to the exponential of the operator. -/
theorem norm_W_exp_sub_le (hc : 0 ≤ c) (hw : ∀ x y, 0 ≤ w x y) (v : X → Bool → ℂ) :
    ‖𝒲.W (NormedSpace.exp (𝒲.lin v)) - NormedSpace.exp (𝒲.W (𝒲.lin v))‖ ≤
      Real.exp (3 * ‖𝒲.lin v‖) * (2 * c ^ 2 * pairSum w v) := by
  set Y := 𝒲.lin v with hY
  set A := 𝒲.W Y with hA
  have hAY : ‖A‖ ≤ ‖Y‖ := 𝒲.norm_W Y
  set WL : 𝔅 →L[ℂ] 𝔸 := 𝒲.W.mkContinuous 1 fun D => by rw [one_mul]; exact 𝒲.norm_W D with hWL
  have hf : ∀ t : ℝ, HasDerivAt (fun r : ℝ => 𝒲.W (NormedSpace.exp (r • Y)))
      (𝒲.W (NormedSpace.exp (t • Y) * Y)) t := fun t =>
    ((WL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_real_smul Y t))
  have hg : ∀ t : ℝ, HasDerivAt (fun r : ℝ => NormedSpace.exp ((-r) • A) *
      𝒲.W (NormedSpace.exp (r • Y))) (NormedSpace.exp ((-t) • A) *
        (𝒲.W (NormedSpace.exp (t • Y) * Y) - A * 𝒲.W (NormedSpace.exp (t • Y)))) t := by
    intro t
    have h2 : HasDerivAt (fun r : ℝ => NormedSpace.exp ((-r) • A))
        (-(NormedSpace.exp ((-t) • A) * A)) t := hasDerivAt_exp_neg_smul A t
    refine (h2.mul (hf t)).congr_deriv ?_
    rw [mul_sub, neg_mul, mul_assoc]
    abel
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖NormedSpace.exp ((-t) • A) *
        (𝒲.W (NormedSpace.exp (t • Y) * Y) - A * 𝒲.W (NormedSpace.exp (t • Y)))‖ ≤
      Real.exp (2 * ‖Y‖) * (2 * c ^ 2 * pairSum w v) := by
    intro t ht
    have ht1 : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩
    have h1 : ‖NormedSpace.exp ((-t) • A)‖ ≤ Real.exp ‖Y‖ := by
      refine (norm_exp_le' _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans hAY
    have h2 : ‖NormedSpace.exp (t • Y)‖ ≤ Real.exp ‖Y‖ := by
      refine (norm_exp_le' _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    have h3 : ‖𝒲.W (NormedSpace.exp (t • Y) * Y) - A * 𝒲.W (NormedSpace.exp (t • Y))‖ ≤
        Real.exp ‖Y‖ * (2 * c ^ 2 * pairSum w v) := by
      refine (𝒲.exch_lin v _).trans ?_
      unfold pairSum
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hcomm : Commute Y (Y * 𝒲.N x - 𝒲.N x * Y) := by
        rw [hY, lin_comm_N]
        exact 𝒲.commute_lin _ _
      have h4 : ‖NormedSpace.exp (t • Y) * 𝒲.N x - 𝒲.N x * NormedSpace.exp (t • Y)‖ ≤
          (2 * c * ∑ y, w x y * size v y) * Real.exp ‖Y‖ := by
        rw [commutator_exp hcomm t, norm_smul, Real.norm_eq_abs]
        refine (mul_le_of_le_one_left (norm_nonneg _) ht1).trans ((norm_mul_le _ _).trans ?_)
        have hnn : 0 ≤ ∑ y, w x y * size v y :=
          Finset.sum_nonneg fun y _ => mul_nonneg (hw x y) (size_nonneg v y)
        exact mul_le_mul (𝒲.norm_lin_comm_N_le hw v x) h2 (norm_nonneg _) (by positivity)
      calc _ ≤ c * (size v x * ((2 * c * ∑ y, w x y * size v y) * Real.exp ‖Y‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ hc
            exact mul_le_mul_of_nonneg_left h4 (size_nonneg v x)
        _ = _ := by ring
    have hnn := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg c)) (pairSum_nonneg hw v)
    calc _ ≤ Real.exp ‖Y‖ * (Real.exp ‖Y‖ * (2 * c ^ 2 * pairSum w v)) :=
          (norm_mul_le _ _).trans (mul_le_mul h1 h3 (norm_nonneg _) (Real.exp_pos _).le)
      _ = _ := by
          rw [← mul_assoc, ← Real.exp_add]
          ring_nf
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hg t).hasDerivWithinAt) hbound
  simp only [neg_zero, zero_smul, NormedSpace.exp_zero, one_smul, 𝒲.W_one, mul_one] at key
  have hfin : 𝒲.W (NormedSpace.exp Y) - NormedSpace.exp A =
      NormedSpace.exp A * (NormedSpace.exp ((-1 : ℝ) • A) * 𝒲.W (NormedSpace.exp Y) - 1) := by
    have := exp_mul_exp_neg A 1
    rw [one_smul] at this
    rw [mul_sub, ← mul_assoc, this, one_mul, mul_one]
  rw [hfin]
  have h5 : ‖NormedSpace.exp A‖ ≤ Real.exp ‖Y‖ :=
    (norm_exp_le' _).trans (Real.exp_le_exp.2 hAY)
  calc _ ≤ Real.exp ‖Y‖ * (Real.exp (2 * ‖Y‖) * (2 * c ^ 2 * pairSum w v)) :=
        (norm_mul_le _ _).trans (mul_le_mul h5 key (norm_nonneg _) (Real.exp_pos _).le)
    _ = _ := by
        rw [← mul_assoc, ← Real.exp_add]
        ring_nf

end WinAlg

end MeissnerFlux.Src
