-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.WindowChess

/-!
# Quasi-local operators (Lemma 3.4 (a) of the paper)

An operator is quasi-local at the cell `x` if it is a sum of operators `f X` of finite sets `X` of
cells, where a set `X` that reaches far away from `x` has many cells, and `f X` has a factor
`e^{-ρ |X|}`. The evolution in imaginary time makes `ρ` smaller, at a rate that does not depend
on the size of the torus.
-/

@[expose] public section

namespace MeissnerFlux.Src

open scoped Matrix Matrix.Norms.L2Operator Topology

/-! ### The distance on the torus -/

section Distance

variable {d L : ℕ}

/-- The distance of two cells. -/
def tdist (x y : Torus d L) : ℕ := ∑ j, (x j - y j).valMinAbs.natAbs

theorem tdist_self (x : Torus d L) : tdist x x = 0 := by simp [tdist]

theorem tdist_comm (x y : Torus d L) : tdist x y = tdist y x := by
  unfold tdist
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]

theorem tdist_triangle (x y z : Torus d L) : tdist x z ≤ tdist x y + tdist y z := by
  unfold tdist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := ZMod.natAbs_valMinAbs_add_le (x j - y j) (y j - z j)
  rw [sub_add_sub_cancel] at h1
  exact h1.trans (Int.natAbs_add_le _ _)

variable [NeZero L]

theorem tdist_add_unitVec [NeZero d] (x : Torus d L) (j : Fin d) : tdist x (x + unitVec j) ≤ 1 := by
  unfold tdist
  have hterm : ∀ l : Fin d, (x l - (x + unitVec j : Torus d L) l).valMinAbs.natAbs ≤ if l = j then 1 else 0 := by
    intro l
    by_cases hl : l = j
    · subst hl
      have hval : x l - (x + unitVec l : Torus d L) l = ((-1 : ℤ) : ZMod L) := by simp [unitVec]
      rw [ite_eq_left rfl, hval]
      have := ZMod.natAbs_min_of_le_div_two L ((((-1 : ℤ) : ZMod L)).valMinAbs) (-1)
        (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
      simpa using this
    · have hval : x l - (x + unitVec j : Torus d L) l = 0 := by simp [unitVec, hl]
      rw [ite_eq_right hl, hval]
      simp
  refine (Finset.sum_le_sum fun l _ => hterm l).trans ?_
  simp

theorem summable_exp_neg_natAbs : Summable fun k : ℤ => Real.exp (-(k.natAbs : ℝ)) := by
  have hnat : Summable fun k : ℕ => Real.exp (-(k : ℝ)) := Real.summable_exp_neg_nat
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using hnat
  · simpa using hnat

/-- The sums over the torus of the exponential weights are bounded uniformly in the size. -/
theorem exists_sum_exp_tdist (d : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (L : ℕ) [NeZero L] (x : Torus d L),
    ∑ y, Real.exp (-(tdist x y : ℝ)) ≤ K := by
  set B : ℝ := ∑' k : ℤ, Real.exp (-(k.natAbs : ℝ)) with hB
  have hB1 : 1 ≤ B := by
    have := summable_exp_neg_natAbs.sum_le_tsum {0} fun k _ => (Real.exp_pos _).le
    rw [Finset.sum_singleton] at this
    refine le_trans (le_of_eq ?_) this
    simp
  refine ⟨B ^ d, one_le_pow₀ hB1, fun L _ x => ?_⟩
  have hprod : ∀ y : Torus d L, Real.exp (-(tdist x y : ℝ)) =
      ∏ j, Real.exp (-((x j - y j).valMinAbs.natAbs : ℝ)) := by
    intro y
    rw [← Real.exp_sum, tdist]
    push_cast
    rw [Finset.sum_neg_distrib]
  have hone : ∀ u : ZMod L, ∑ v : ZMod L, Real.exp (-((u - v).valMinAbs.natAbs : ℝ)) ≤ B := by
    intro u
    have hshift : ∑ v : ZMod L, Real.exp (-((u - v).valMinAbs.natAbs : ℝ)) =
        ∑ v : ZMod L, Real.exp (-(v.valMinAbs.natAbs : ℝ)) :=
      Fintype.sum_equiv (Equiv.subLeft u) _ _ fun v => rfl
    rw [hshift]
    have himage : ∑ v : ZMod L, Real.exp (-(v.valMinAbs.natAbs : ℝ)) =
        ∑ k ∈ Finset.univ.image (ZMod.valMinAbs : ZMod L → ℤ), Real.exp (-(k.natAbs : ℝ)) :=
      (Finset.sum_image (f := fun k : ℤ => Real.exp (-(k.natAbs : ℝ)))
        (ZMod.injective_valMinAbs (n := L)).injOn).symm
    rw [himage]
    exact summable_exp_neg_natAbs.sum_le_tsum _ fun k _ => (Real.exp_pos _).le
  calc ∑ y, Real.exp (-(tdist x y : ℝ))
      = ∑ y : Torus d L, ∏ j, Real.exp (-((x j - y j).valMinAbs.natAbs : ℝ)) :=
        Finset.sum_congr rfl fun y _ => hprod y
    _ = ∏ j, ∑ v : ZMod L, Real.exp (-((x j - v).valMinAbs.natAbs : ℝ)) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ ∏ _j : Fin d, B := by
        gcongr with j _
        exact hone (x j)
    _ = B ^ d := by simp

end Distance

/-! ### Evolution in imaginary time -/

section Evolution

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `e^{tH} O e^{-tH}`. -/
noncomputable def evo (H : Matrix n n ℂ) (t : ℝ) (O : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp ((t : ℂ) • H) * O * NormedSpace.exp ((-t : ℂ) • H)

theorem exp_smul_mul_exp_smul (H : Matrix n n ℂ) (a b : ℂ) :
    NormedSpace.exp (a • H) * NormedSpace.exp (b • H) = NormedSpace.exp ((a + b) • H) := by
  rw [add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl H).smul_left a).smul_right b

theorem exp_smul_mul_exp_neg (H : Matrix n n ℂ) (a : ℂ) :
    NormedSpace.exp (a • H) * NormedSpace.exp (-a • H) = 1 := by
  rw [exp_smul_mul_exp_smul]
  simp

theorem exp_neg_mul_exp_smul (H : Matrix n n ℂ) (a : ℂ) :
    NormedSpace.exp (-a • H) * NormedSpace.exp (a • H) = 1 := by
  rw [exp_smul_mul_exp_smul]
  simp

theorem evo_zero (H O : Matrix n n ℂ) : evo H 0 O = O := by simp [evo]

theorem evo_mul (H : Matrix n n ℂ) (t : ℝ) (O O' : Matrix n n ℂ) :
    evo H t (O * O') = evo H t O * evo H t O' := by
  unfold evo
  calc _ = NormedSpace.exp ((t : ℂ) • H) * O *
        (NormedSpace.exp (-(t : ℂ) • H) * NormedSpace.exp ((t : ℂ) • H)) * O' *
          NormedSpace.exp (-(t : ℂ) • H) := by
        rw [exp_neg_mul_exp_smul]
        simp only [mul_assoc, mul_one, one_mul]
    _ = _ := by simp only [mul_assoc]

theorem evo_evo (H : Matrix n n ℂ) (t u : ℝ) (O : Matrix n n ℂ) :
    evo H t (evo H u O) = evo H (t + u) O := by
  unfold evo
  calc _ = NormedSpace.exp ((t : ℂ) • H) * NormedSpace.exp ((u : ℂ) • H) * O *
        (NormedSpace.exp ((-u : ℂ) • H) * NormedSpace.exp ((-t : ℂ) • H)) := by
        simp only [mul_assoc]
    _ = _ := by
        rw [exp_smul_mul_exp_smul, exp_smul_mul_exp_smul]
        push_cast
        rw [neg_add_rev]

theorem evo_add (H : Matrix n n ℂ) (t : ℝ) (O O' : Matrix n n ℂ) :
    evo H t (O + O') = evo H t O + evo H t O' := by simp [evo, mul_add, add_mul]

theorem evo_sub (H : Matrix n n ℂ) (t : ℝ) (O O' : Matrix n n ℂ) :
    evo H t (O - O') = evo H t O - evo H t O' := by simp [evo, mul_sub, sub_mul]

theorem evo_smul (H : Matrix n n ℂ) (t : ℝ) (z : ℂ) (O : Matrix n n ℂ) :
    evo H t (z • O) = z • evo H t O := by simp [evo]

theorem evo_neg_left (H : Matrix n n ℂ) (t : ℝ) (O : Matrix n n ℂ) :
    evo (-H) t O = evo H (-t) O := by
  unfold evo
  push_cast
  simp only [smul_neg, neg_smul, neg_neg]

theorem commute_exp_smul (H : Matrix n n ℂ) (a : ℂ) : Commute H (NormedSpace.exp (a • H)) :=
  ((Commute.refl H).smul_right a).exp_right

theorem hasDerivAt_exp_ofReal_smul (H : Matrix n n ℂ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp ((z * r) • H))
      (NormedSpace.exp ((z * t) • H) * (z • H)) t := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (z • H) t
  have h2 : (fun r : ℝ => NormedSpace.exp ((z * r) • H)) =
      fun r : ℝ => NormedSpace.exp (r • (z • H)) := by
    funext r
    congr 1
    rw [mul_comm, mul_smul]
    ext i k
    simp
  have h3 : (z * t) • H = t • (z • H) := by
    rw [mul_comm, mul_smul]
    ext i k
    simp
  rw [h2, h3]
  exact h1

theorem hasDerivAt_evo_comp (H : Matrix n n ℂ) {w : ℝ → Matrix n n ℂ} {w' : Matrix n n ℂ} {t : ℝ}
    (hw : HasDerivAt w w' t) :
    HasDerivAt (fun r : ℝ => evo H r (w r)) (evo H t (H * w t - w t * H + w')) t := by
  have h1 := hasDerivAt_exp_ofReal_smul H 1 t
  have h2 := hasDerivAt_exp_ofReal_smul H (-1) t
  have h3 := (h1.mul hw).mul h2
  have hfun : (fun r : ℝ => evo H r (w r)) = fun r : ℝ =>
      NormedSpace.exp ((1 * (r : ℂ)) • H) * w r * NormedSpace.exp ((-1 * (r : ℂ)) • H) := by
    funext r
    simp [evo]
  rw [hfun]
  refine h3.congr_deriv ?_
  have hc := (commute_exp_smul H (-(t : ℂ))).eq
  simp only [one_mul, neg_mul, one_smul, evo, mul_sub, sub_mul, neg_smul, mul_neg, mul_add,
    add_mul, Pi.mul_apply] at hc ⊢
  rw [← sub_eq_add_neg]
  simp only [mul_assoc]
  rw [hc]
  abel

theorem hasDerivAt_evo (H O : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => evo H r O) (evo H t (H * O - O * H)) t := by
  have h1 := hasDerivAt_exp_ofReal_smul H 1 t
  have h2 := hasDerivAt_exp_ofReal_smul H (-1) t
  have h3 := (h1.mul_const O).mul h2
  have hfun : (fun r : ℝ => evo H r O) = fun r : ℝ =>
      NormedSpace.exp ((1 * (r : ℂ)) • H) * O * NormedSpace.exp ((-1 * (r : ℂ)) • H) := by
    funext r
    simp [evo]
  rw [hfun]
  refine h3.congr_deriv ?_
  have hc := (commute_exp_smul H (-(t : ℂ))).eq
  simp only [one_mul, neg_mul, one_smul, evo, mul_sub, sub_mul, neg_smul, mul_neg] at hc ⊢
  rw [← sub_eq_add_neg]
  simp only [mul_assoc]
  rw [hc]

variable [Nonempty n]

theorem norm_exp_le (X : Matrix n n ℂ) : ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  rw [NormedSpace.exp_eq_tsum ℂ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X)).trans ?_
  refine Summable.tsum_le_tsum (fun k => ?_) (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X)
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖X‖)
  rw [norm_smul, smul_eq_mul]
  gcongr
  · simp
  · exact norm_pow_le X k

theorem norm_evo_le (H O : Matrix n n ℂ) (t : ℝ) :
    ‖evo H t O‖ ≤ Real.exp (2 * |t| * ‖H‖) * ‖O‖ := by
  have h1 : ‖NormedSpace.exp ((t : ℂ) • H)‖ ≤ Real.exp (|t| * ‖H‖) := by
    refine (norm_exp_le _).trans (le_of_eq ?_)
    rw [norm_smul]
    simp
  have h2 : ‖NormedSpace.exp ((-t : ℂ) • H)‖ ≤ Real.exp (|t| * ‖H‖) := by
    refine (norm_exp_le _).trans (le_of_eq ?_)
    rw [norm_smul]
    simp
  calc ‖evo H t O‖ ≤ ‖NormedSpace.exp ((t : ℂ) • H)‖ * ‖O‖ * ‖NormedSpace.exp ((-t : ℂ) • H)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ Real.exp (|t| * ‖H‖) * ‖O‖ * Real.exp (|t| * ‖H‖) := by gcongr
    _ = _ := by
        rw [mul_right_comm, ← Real.exp_add]
        ring_nf

/-- The step `O + δ [H, O]`. -/
noncomputable def eulerStep (H : Matrix n n ℂ) (δ : ℝ) (O : Matrix n n ℂ) : Matrix n n ℂ :=
  O + (δ : ℂ) • (H * O - O * H)

theorem norm_eulerStep_sub_le (H O O' : Matrix n n ℂ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖eulerStep H δ O - eulerStep H δ O'‖ ≤ (1 + 2 * δ * ‖H‖) * ‖O - O'‖ := by
  have h1 : eulerStep H δ O - eulerStep H δ O' =
      (O - O') + (δ : ℂ) • (H * (O - O') - (O - O') * H) := by
    unfold eulerStep
    rw [mul_sub, sub_mul]
    module
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ]
  have h2 : ‖H * (O - O') - (O - O') * H‖ ≤ 2 * ‖H‖ * ‖O - O'‖ := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_mul_le H (O - O')
    have := norm_mul_le (O - O') H
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hδ]

omit [Nonempty n] in
theorem eulerStep_evo (H O : Matrix n n ℂ) (t δ : ℝ) :
    eulerStep H δ (evo H t O) = evo H t (eulerStep H δ O) := by
  have h1 : H * evo H t O = evo H t (H * O) := by
    unfold evo
    simp only [← mul_assoc]
    rw [(commute_exp_smul H t).eq]
  have h2 : evo H t O * H = evo H t (O * H) := by
    unfold evo
    simp only [mul_assoc]
    rw [(commute_exp_smul H (-t)).eq]
  unfold eulerStep
  rw [h1, h2, evo_add, evo_smul, evo_sub]

theorem norm_iterate_sub_evo_le (H O : Matrix n n ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    ‖(eulerStep H δ)^[k] O - evo H (k * δ) O‖ ≤
      k * Real.exp (2 * (k * δ) * ‖H‖) * ‖evo H δ O - eulerStep H δ O‖ := by
  set D := ‖evo H δ O - eulerStep H δ O‖ with hD
  induction k with
  | zero => simp [evo_zero]
  | succ k ih =>
    have hr1 : 1 + 2 * δ * ‖H‖ ≤ Real.exp (2 * δ * ‖H‖) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    have hr2 : 1 ≤ Real.exp (2 * δ * ‖H‖) := Real.one_le_exp (by positivity)
    have hexp : Real.exp (2 * ((k + 1 : ℕ) * δ) * ‖H‖) =
        Real.exp (2 * (k * δ) * ‖H‖) * Real.exp (2 * δ * ‖H‖) := by
      rw [← Real.exp_add]
      push_cast
      ring_nf
    have hsplit : (eulerStep H δ)^[k + 1] O - evo H ((k + 1 : ℕ) * δ) O =
        (eulerStep H δ ((eulerStep H δ)^[k] O) - eulerStep H δ (evo H (k * δ) O)) -
          evo H (k * δ) (evo H δ O - eulerStep H δ O) := by
      rw [Function.iterate_succ_apply', evo_sub, eulerStep_evo, evo_evo]
      push_cast
      rw [add_mul, one_mul]
      abel
    have h1 := norm_eulerStep_sub_le H ((eulerStep H δ)^[k] O) (evo H (k * δ) O) hδ
    have h2 := norm_evo_le H (evo H δ O - eulerStep H δ O) (k * δ)
    rw [abs_of_nonneg (by positivity), ← hD] at h2
    rw [hsplit, hexp]
    set r := Real.exp (2 * δ * ‖H‖)
    set q := Real.exp (2 * (k * δ) * ‖H‖) with hq
    have hq0 : 0 < q := Real.exp_pos _
    have hD0 : 0 ≤ D := norm_nonneg _
    refine (norm_sub_le _ _).trans ?_
    calc _ ≤ r * (k * q * D) + q * D := by
          refine add_le_add (h1.trans ?_) h2
          exact mul_le_mul hr1 ih (norm_nonneg _) (by positivity)
      _ ≤ r * (k * q * D) + r * (q * D) := by
          have := mul_le_mul_of_nonneg_right hr2 (mul_nonneg hq0.le hD0)
          linarith
      _ = _ := by
          push_cast
          ring

theorem tendsto_iterate_eulerStep (H O : Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto (fun m : ℕ => (eulerStep H (t / m))^[m] O) Filter.atTop (𝓝 (evo H t O)) := by
  have hder := (hasDerivAt_iff_isLittleO.1 (hasDerivAt_evo H O 0))
  have hlim : Filter.Tendsto (fun m : ℕ => t / m) Filter.atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat t
  have h1 : (fun m : ℕ => evo H (t / m) O - eulerStep H (t / m) O) =o[Filter.atTop]
      fun m : ℕ => t / m := by
    refine (hder.comp_tendsto hlim).congr (fun m => ?_) fun m => ?_
    · simp only [Function.comp, evo_zero, sub_zero, eulerStep]
      rw [sub_sub]
      congr 2
    · simp
  have h2 : (fun m : ℕ => (m : ℝ) * ‖evo H (t / m) O - eulerStep H (t / m) O‖) =o[Filter.atTop]
      fun m : ℕ => (m : ℝ) * (t / m) :=
    (Asymptotics.isBigO_refl _ _).mul_isLittleO h1.norm_left
  have h3 : (fun m : ℕ => (m : ℝ) * (t / m)) =O[Filter.atTop] fun _ => (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound t (Filter.Eventually.of_forall fun m => ?_)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using ht
    · have : (m : ℝ) ≠ 0 := by positivity
      rw [mul_div_cancel₀ _ this]
      simp [abs_of_nonneg ht]
  have h4 := (Asymptotics.isLittleO_one_iff ℝ).1 (h2.trans_isBigO h3)
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero' (Filter.Eventually.of_forall fun m => norm_nonneg _) ?_
    (by simpa using h4.const_mul (Real.exp (2 * t * ‖H‖)))
  filter_upwards [Filter.eventually_gt_atTop 0] with m hm
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have h5 := norm_iterate_sub_evo_le H O (δ := t / m) (by positivity) m
  rw [mul_div_cancel₀ _ hm0] at h5
  refine h5.trans (le_of_eq ?_)
  ring

end Evolution

/-! ### Quasi-local operators -/

section Quasi

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- The sets of cells that contain `x` and are not smaller than their extension. -/
def Cluster (x : Torus d L) (X : Finset (Torus d L)) : Prop :=
  x ∈ X ∧ ∀ y ∈ X, tdist x y + 1 ≤ X.card

/-- `O` is a sum of operators of clusters at `x` with exponential weights, all of them with the
same behavior under the parity. -/
def QL (σ : ℂ) (x : Torus d L) (ρ K : ℝ) (O : Op (Mode d L C)) : Prop :=
  ∃ f : Finset (Torus d L) → Op (Mode d L C), O = ∑ X, f X ∧ (∀ X, f X ≠ 0 → Cluster x X) ∧
    (∀ X : Finset (Torus d L), f X ∈ modeAlg (cellModes C (X : Set (Torus d L)))) ∧
    (∀ X, parity _ * f X * parity _ = σ • f X) ∧ ∑ X, Real.exp (ρ * X.card) * ‖f X‖ ≤ K

omit [NeZero d] in
theorem QL.zero (σ : ℂ) (x : Torus d L) (ρ : ℝ) : QL (C := C) σ x ρ 0 0 :=
  ⟨0, by simp, by simp, fun X => zero_mem _, by simp, by simp⟩

omit [NeZero d] in
theorem QL.mono {σ : ℂ} {x : Torus d L} {ρ ρ' K K' : ℝ} {O : Op (Mode d L C)} (h : QL σ x ρ K O)
    (hρ : ρ' ≤ ρ) (hK : K ≤ K') : QL σ x ρ' K' O := by
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := h
  refine ⟨f, h1, h2, h3, h4, le_trans (Finset.sum_le_sum fun X _ => ?_) (h5.trans hK)⟩
  gcongr

omit [NeZero d] in
theorem QL.add {σ : ℂ} {x : Torus d L} {ρ K K' : ℝ} {O O' : Op (Mode d L C)} (h : QL σ x ρ K O)
    (h' : QL σ x ρ K' O') : QL σ x ρ (K + K') (O + O') := by
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f', h1', h2', h3', h4', h5'⟩ := h'
  refine ⟨f + f', ?_, fun X hX => ?_, fun X => add_mem (h3 X) (h3' X), fun X => ?_, ?_⟩
  · rw [h1, h1', ← Finset.sum_add_distrib]
    rfl
  · by_cases hf : f X = 0
    · refine h2' X fun hf' => hX ?_
      rw [Pi.add_apply, hf, hf', add_zero]
    · exact h2 X hf
  · rw [Pi.add_apply, Matrix.mul_add, Matrix.add_mul, h4, h4', smul_add]
  · refine le_trans ?_ (add_le_add h5 h5')
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun X _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le

omit [NeZero d] in
theorem QL.sum {σ : ℂ} {x : Torus d L} {ρ : ℝ} {ι : Type*} (s : Finset ι) (K : ι → ℝ)
    (O : ι → Op (Mode d L C)) (h : ∀ i ∈ s, QL σ x ρ (K i) (O i)) :
    QL σ x ρ (∑ i ∈ s, K i) (∑ i ∈ s, O i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using QL.zero σ x ρ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [NeZero d] in
theorem QL.single {σ : ℂ} {x : Torus d L} (ρ : ℝ) {X : Finset (Torus d L)} (hX : Cluster x X)
    {O : Op (Mode d L C)} (hO : O ∈ modeAlg (cellModes C (X : Set (Torus d L))))
    (hσ : parity _ * O * parity _ = σ • O) :
    QL σ x ρ (Real.exp (ρ * X.card) * ‖O‖) O := by
  classical
  refine ⟨fun Y => if Y = X then O else 0, by simp, fun Y hY => ?_, fun Y => ?_, fun Y => ?_, ?_⟩
  · by_cases h : Y = X
    · exact h ▸ hX
    · simp [h] at hY
  · by_cases h : Y = X
    · subst h
      simpa using hO
    · simp [h]
  · by_cases h : Y = X
    · simp [h, hσ]
    · simp [h]
  · refine le_of_eq ?_
    rw [Finset.sum_eq_single X]
    · simp
    · intro Y _ hY
      simp [hY]
    · simp

omit [NeZero d] in
theorem QL.norm_le {σ : ℂ} {x : Torus d L} {ρ K : ℝ} (hρ : 0 ≤ ρ) {O : Op (Mode d L C)}
    (h : QL σ x ρ K O) : ‖O‖ ≤ K := by
  obtain ⟨f, h1, _, _, _, h5⟩ := h
  rw [h1]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun X _ => ?_) h5)
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))

omit [NeZero d] in
theorem QL.isClosed (σ : ℂ) (x : Torus d L) {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℝ) :
    IsClosed {O : Op (Mode d L C) | QL σ x ρ K O} := by
  have hprop : ProperSpace (Op (Mode d L C)) := FiniteDimensional.proper ℂ _
  set F : Set (Finset (Torus d L) → Op (Mode d L C)) :=
    {f | (∀ X, ¬Cluster x X → f X = 0) ∧
      (∀ X : Finset (Torus d L), f X ∈ modeAlg (cellModes C (X : Set (Torus d L)))) ∧
      (∀ X, parity _ * f X * parity _ = σ • f X) ∧ ∑ X, Real.exp (ρ * X.card) * ‖f X‖ ≤ K}
    with hF
  have hclosed : IsClosed F := by
    have happ : ∀ X : Finset (Torus d L),
        Continuous fun f : Finset (Torus d L) → Op (Mode d L C) => f X := fun X => continuous_apply X
    have h1 : IsClosed {f : Finset (Torus d L) → Op (Mode d L C) |
        ∀ X, ¬Cluster x X → f X = 0} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun X => isClosed_iInter fun _ => isClosed_eq (happ X) continuous_const
    have h2 : IsClosed {f : Finset (Torus d L) → Op (Mode d L C) |
        ∀ X : Finset (Torus d L), f X ∈ modeAlg (cellModes C (X : Set (Torus d L)))} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun X => ((Subalgebra.toSubmodule (modeAlg (cellModes C
        (X : Set (Torus d L))))).isClosed_of_finiteDimensional).preimage (happ X)
    have h3 : IsClosed {f : Finset (Torus d L) → Op (Mode d L C) |
        ∀ X, parity _ * f X * parity _ = σ • f X} := by
      simp only [Set.setOf_forall]
      refine isClosed_iInter fun X => isClosed_eq ?_ ((happ X).const_smul σ)
      exact (continuous_const.mul (happ X)).mul continuous_const
    have h4 : IsClosed {f : Finset (Torus d L) → Op (Mode d L C) |
        ∑ X, Real.exp (ρ * X.card) * ‖f X‖ ≤ K} :=
      isClosed_le (continuous_finsetSum _ fun X _ => continuous_const.mul (happ X).norm)
        continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hbdd : Bornology.IsBounded F := by
    refine (Metric.isBounded_closedBall (x := 0) (r := max K 0)).subset fun f hf => ?_
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun X => ?_
    refine le_trans ?_ (hf.2.2.2.trans (le_max_left _ _))
    refine le_trans ?_ (Finset.single_le_sum (f := fun X : Finset (Torus d L) =>
      Real.exp (ρ * X.card) * ‖f X‖) (fun Y _ => by positivity) (Finset.mem_univ X))
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
  have hcomp : IsCompact F := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have himage : {O : Op (Mode d L C) | QL σ x ρ K O} = (fun f : Finset (Torus d L) → Op (Mode d L C) => ∑ X, f X) '' F := by
    ext O
    constructor
    · rintro ⟨f, h1, h2, h3, h4, h5⟩
      exact ⟨f, ⟨fun X hX => by_contra fun h => hX (h2 X h), h3, h4, h5⟩, h1.symm⟩
    · rintro ⟨f, ⟨h2, h3, h4, h5⟩, h1⟩
      exact ⟨f, h1.symm, fun X hX => by_contra fun h => hX (h2 X h), h3, h4, h5⟩
  rw [himage]
  exact (hcomp.image (continuous_finsetSum _ fun X _ => continuous_apply X)).isClosed

/-! ### Hamiltonians with local terms -/

/-- The cells of a term of the Hamiltonian. -/
def zsupp : Torus d L ⊕ Bond d L → Finset (Torus d L)
  | Sum.inl x => {x}
  | Sum.inr b => {b.1, bondEnd b}

/-- A family of even operators of the cells and of the bonds with norms at most `C₀`. -/
structure IsLocal (C₀ : ℝ) (g : Torus d L ⊕ Bond d L → Op (Mode d L C)) : Prop where
  even : ∀ i, IsEvenOp (g i)
  mem : ∀ i, g i ∈ modeAlg (cellModes C (zsupp i : Set (Torus d L)))
  norm_le : ∀ i, ‖g i‖ ≤ C₀

theorem card_touch (X : Finset (Torus d L)) :
    (Finset.univ.filter fun i : Torus d L ⊕ Bond d L => ¬Disjoint (zsupp i) X).card ≤
      (2 * d + 1) * X.card := by
  classical
  have hsub : (Finset.univ.filter fun i : Torus d L ⊕ Bond d L => ¬Disjoint (zsupp i) X) ⊆
      X.biUnion fun y => {Sum.inl y} ∪ ((Finset.univ.image fun j : Fin d => Sum.inr (y, j)) ∪
        Finset.univ.image fun j : Fin d => Sum.inr (y - unitVec j, j)) := by
    intro i hi
    obtain ⟨z, hz, hzX⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 hi).2
    refine Finset.mem_biUnion.2 ⟨z, hzX, ?_⟩
    rcases i with x | ⟨x, j⟩
    · have : z = x := by simpa [zsupp] using hz
      simp [this]
    · have : z = x ∨ z = x + unitVec j := by simpa [zsupp, bondEnd] using hz
      rcases this with rfl | rfl
      · simp
      · simp
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (2 * d + 1) fun y _ => ?_).trans (by simp [mul_comm])
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : (Finset.univ.image fun j : Fin d => (Sum.inr (y, j) : Torus d L ⊕ Bond d L)).card ≤ d :=
    Finset.card_image_le.trans (by simp)
  have h2 : (Finset.univ.image fun j : Fin d =>
      (Sum.inr (y - unitVec j, j) : Torus d L ⊕ Bond d L)).card ≤ d :=
    Finset.card_image_le.trans (by simp)
  have h3 := Finset.card_union_le
    (Finset.univ.image fun j : Fin d => (Sum.inr (y, j) : Torus d L ⊕ Bond d L))
    (Finset.univ.image fun j : Fin d => (Sum.inr (y - unitVec j, j) : Torus d L ⊕ Bond d L))
  rw [Finset.card_singleton]
  omega

theorem tdist_zsupp {i : Torus d L ⊕ Bond d L} {y z : Torus d L} (hy : y ∈ zsupp i)
    (hz : z ∈ zsupp i) : tdist y z ≤ 1 := by
  rcases i with x | b
  · have h1 : y = x := by simpa [zsupp] using hy
    have h2 : z = x := by simpa [zsupp] using hz
    simp [h1, h2, tdist_self]
  · have h1 : y = b.1 ∨ y = b.1 + unitVec b.2 := by simpa [zsupp, bondEnd] using hy
    have h2 : z = b.1 ∨ z = b.1 + unitVec b.2 := by simpa [zsupp, bondEnd] using hz
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · simp [tdist_self]
    · exact tdist_add_unitVec _ _
    · rw [tdist_comm]
      exact tdist_add_unitVec _ _
    · simp [tdist_self]

theorem Cluster.union {x : Torus d L} {X : Finset (Torus d L)} (hX : Cluster x X)
    {i : Torus d L ⊕ Bond d L} (hi : ¬Disjoint (zsupp i) X) :
    Cluster x (X ∪ zsupp i) ∧ (X ∪ zsupp i).card ≤ X.card + 1 := by
  obtain ⟨y, hyi, hyX⟩ := Finset.not_disjoint_iff.1 hi
  have hcard : (X ∪ zsupp i).card ≤ X.card + 1 := by
    have hsub : X ∪ zsupp i ⊆ X ∪ (zsupp i).erase y := by
      intro z hz
      rcases Finset.mem_union.1 hz with h | h
      · exact Finset.mem_union_left _ h
      · by_cases hzy : z = y
        · exact Finset.mem_union_left _ (hzy ▸ hyX)
        · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hzy, h⟩)
    have h2 : (zsupp i).card ≤ 2 := by
      rcases i with x | b
      · simp [zsupp]
      · exact Finset.card_le_two
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_erase_of_mem hyi]
    omega
  refine ⟨⟨Finset.mem_union_left _ hX.1, fun z hz => ?_⟩, hcard⟩
  by_cases hzX : z ∈ X
  · exact (hX.2 z hzX).trans (Finset.card_le_card Finset.subset_union_left)
  · have hzi : z ∈ zsupp i := (Finset.mem_union.1 hz).resolve_left hzX
    have h1 := hX.2 y hyX
    have h2 := tdist_triangle x y z
    have h3 := tdist_zsupp hyi hzi
    have h4 : X.card + 1 ≤ (X ∪ zsupp i).card := by
      rw [← Finset.card_insert_of_notMem hzX]
      refine Finset.card_le_card (Finset.insert_subset hz Finset.subset_union_left)
    omega

omit [NeZero d] in
theorem cellModes_mono {X Y : Finset (Torus d L)} (h : X ⊆ Y) :
    modeAlg (cellModes C (X : Set (Torus d L))) ≤ modeAlg (cellModes C (Y : Set (Torus d L))) := by
  refine modeAlg_mono ?_
  intro m hm
  exact h hm

omit [NeZero d] in
theorem parity_comm {σ : ℂ} {g f : Op (Mode d L C)} (hg : IsEvenOp g)
    (hf : parity _ * f * parity _ = σ • f) :
    parity _ * (g * f - f * g) * parity _ = σ • (g * f - f * g) := by
  have hg' : parity _ * g * parity _ = g := hg
  rw [Matrix.mul_sub, Matrix.sub_mul, parity_conj_mul, parity_conj_mul, hg', hf, Matrix.mul_smul,
    Matrix.smul_mul, smul_sub]

/-- The commutator of a local Hamiltonian with an operator of one cluster. -/
theorem QL.commutator {σ : ℂ} {x : Torus d L} {ρ C₀ : ℝ} (hρ : 0 ≤ ρ) (hC₀ : 0 ≤ C₀)
    {g : Torus d L ⊕ Bond d L → Op (Mode d L C)} (hg : IsLocal C₀ g)
    {X : Finset (Torus d L)} (hX : Cluster x X) {f : Op (Mode d L C)}
    (hf : f ∈ modeAlg (cellModes C (X : Set (Torus d L))))
    (hσ : parity _ * f * parity _ = σ • f) :
    QL σ x ρ ((2 * d + 1) * X.card * (2 * C₀ * Real.exp (ρ * (X.card + 1)) * ‖f‖))
      ((∑ i, g i) * f - f * ∑ i, g i) := by
  classical
  set T := Finset.univ.filter fun i : Torus d L ⊕ Bond d L => ¬Disjoint (zsupp i) X with hT
  have hsum : (∑ i, g i) * f - f * ∑ i, g i = ∑ i ∈ T, (g i * f - f * g i) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_).symm
    have hdisj : Disjoint (zsupp i) X := by
      by_contra h
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
    have hsub : cellModes C (X : Set (Torus d L)) ⊆
        (cellModes C (zsupp i : Set (Torus d L)))ᶜ := fun m (hm : m.cell ∈ X)
          (hm' : m.cell ∈ zsupp i) => Finset.disjoint_left.1 hdisj hm' hm
    exact sub_eq_zero.2 (commute_of_even (hg.mem i) (modeAlg_mono hsub hf) (hg.even i))
  rw [hsum]
  have hterm : ∀ i ∈ T, QL σ x ρ (2 * C₀ * Real.exp (ρ * (X.card + 1)) * ‖f‖)
      (g i * f - f * g i) := by
    intro i hi
    obtain ⟨hcl, hcard⟩ := hX.union (Finset.mem_filter.1 hi).2
    have hmem1 := cellModes_mono (C := C) (Finset.subset_union_right (s₁ := X) (s₂ := zsupp i))
      (hg.mem i)
    have hmem2 := cellModes_mono (C := C) (Finset.subset_union_left (s₁ := X) (s₂ := zsupp i)) hf
    refine (QL.single ρ hcl (sub_mem (mul_mem hmem1 hmem2) (mul_mem hmem2 hmem1))
      (parity_comm (hg.even i) hσ)).mono le_rfl ?_
    have hn : ‖g i * f - f * g i‖ ≤ 2 * C₀ * ‖f‖ := by
      refine (norm_sub_le _ _).trans ?_
      have h1 := norm_mul_le (g i) f
      have h2 := norm_mul_le f (g i)
      have h3 := mul_le_mul_of_nonneg_right (hg.norm_le i) (norm_nonneg f)
      linarith
    have he : Real.exp (ρ * (X ∪ zsupp i).card) ≤ Real.exp (ρ * (X.card + 1)) := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hρ)
      exact_mod_cast hcard
    calc _ ≤ Real.exp (ρ * (X.card + 1)) * (2 * C₀ * ‖f‖) :=
          mul_le_mul he hn (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  refine (QL.sum T _ _ hterm).mono le_rfl ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have := card_touch X
  rw [← hT] at this
  exact_mod_cast this

/-- The rate at which the weights get worse. -/
noncomputable def rate (d : ℕ) (C₀ : ℝ) : ℝ := (2 * d + 1) * (2 * C₀) * Real.exp 2

theorem QL.smul {σ : ℂ} {x : Torus d L} {ρ K : ℝ} (z : ℂ) {O : Op (Mode d L C)}
    (h : QL σ x ρ K O) : QL σ x ρ (‖z‖ * K) (z • O) := by
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := h
  refine ⟨z • f, ?_, fun X hX => h2 X fun h => hX ?_, fun X => Subalgebra.smul_mem _ (h3 X) z,
    fun X => ?_, ?_⟩
  · rw [h1, Finset.smul_sum]
    rfl
  · rw [Pi.smul_apply, h, smul_zero]
  · rw [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, h4, smul_comm]
  · calc _ = ‖z‖ * ∑ X, Real.exp (ρ * X.card) * ‖f X‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [Pi.smul_apply, norm_smul]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (norm_nonneg z)

theorem QL.step {σ : ℂ} {x : Torus d L} {ρ K C₀ δ : ℝ} (hC₀ : 0 ≤ C₀) (hδ : 0 ≤ δ) (hρ : ρ ≤ 2)
    (hρ' : 0 ≤ ρ - rate d C₀ * δ) {g : Torus d L ⊕ Bond d L → Op (Mode d L C)}
    (hg : IsLocal C₀ g) {O : Op (Mode d L C)} (h : QL σ x ρ K O) :
    QL σ x (ρ - rate d C₀ * δ) K (eulerStep (∑ i, g i) δ O) := by
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := h
  set ρ' := ρ - rate d C₀ * δ with hρ'def
  have hrate : 0 ≤ rate d C₀ := by unfold rate; positivity
  have hsum : eulerStep (∑ i, g i) δ O = ∑ X, eulerStep (∑ i, g i) δ (f X) := by
    unfold eulerStep
    rw [h1, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.sum_mul]
  rw [hsum]
  refine (QL.sum Finset.univ (fun X => Real.exp (ρ * X.card) * ‖f X‖) _ fun X _ => ?_).mono
    le_rfl h5
  by_cases hf : f X = 0
  · have : eulerStep (∑ i, g i) δ (f X) = 0 := by simp [eulerStep, hf]
    rw [this, hf, norm_zero, mul_zero]
    exact QL.zero σ x ρ'
  have hX := h2 X hf
  have ha := QL.single ρ' hX (h3 X) (h4 X)
  have hb := (QL.commutator hρ' hC₀ hg hX (h3 X) (h4 X)).smul (δ : ℂ)
  refine (ha.add hb).mono le_rfl ?_
  rw [Complex.norm_real, Real.norm_of_nonneg hδ]
  set N : ℝ := (X.card : ℝ)
  set F := ‖f X‖
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hF : 0 ≤ F := norm_nonneg _
  have he1 : Real.exp (ρ' * (N + 1)) ≤ Real.exp (ρ' * N) * Real.exp 2 := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : ρ' ≤ 2 := by
      have := mul_nonneg hrate hδ
      linarith
    linarith
  have he2 : Real.exp (ρ * N) = Real.exp (ρ' * N) * Real.exp (rate d C₀ * δ * N) := by
    rw [← Real.exp_add]
    congr 1
    rw [hρ'def]
    ring
  have he3 : 1 + rate d C₀ * δ * N ≤ Real.exp (rate d C₀ * δ * N) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  calc _ ≤ Real.exp (ρ' * N) * F +
        δ * ((2 * d + 1) * N * (2 * C₀ * (Real.exp (ρ' * N) * Real.exp 2) * F)) := by gcongr
    _ = Real.exp (ρ' * N) * (1 + rate d C₀ * δ * N) * F := by
        unfold rate
        ring
    _ ≤ Real.exp (ρ' * N) * Real.exp (rate d C₀ * δ * N) * F := by gcongr
    _ = _ := by rw [he2]

theorem QL.iterate {σ : ℂ} {x : Torus d L} {ρ K C₀ δ : ℝ} (hC₀ : 0 ≤ C₀) (hδ : 0 ≤ δ) (hρ : ρ ≤ 2)
    {g : Torus d L ⊕ Bond d L → Op (Mode d L C)} (hg : IsLocal C₀ g) {O : Op (Mode d L C)}
    (h : QL σ x ρ K O) (k : ℕ) (hρ' : 0 ≤ ρ - rate d C₀ * (k * δ)) :
    QL σ x (ρ - rate d C₀ * (k * δ)) K ((eulerStep (∑ i, g i) δ)^[k] O) := by
  have hrate : 0 ≤ rate d C₀ := by unfold rate; positivity
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hle : rate d C₀ * (k * δ) ≤ rate d C₀ * ((k + 1 : ℕ) * δ) := by
      push_cast
      gcongr
      linarith
    have h1 := ih (by linarith)
    have hstep : ρ - rate d C₀ * ((k + 1 : ℕ) * δ) =
        ρ - rate d C₀ * (k * δ) - rate d C₀ * δ := by
      push_cast
      ring
    rw [Function.iterate_succ_apply', hstep]
    refine QL.step hC₀ hδ ?_ (by rw [← hstep]; exact hρ') hg h1
    have : 0 ≤ rate d C₀ * (k * δ) := by positivity
    linarith

theorem QL.evo_nonneg {σ : ℂ} {x : Torus d L} {ρ K C₀ t : ℝ} (hC₀ : 0 ≤ C₀) (ht : 0 ≤ t)
    (hρ : ρ ≤ 2) (hρ' : 0 ≤ ρ - rate d C₀ * t) {g : Torus d L ⊕ Bond d L → Op (Mode d L C)}
    (hg : IsLocal C₀ g) {O : Op (Mode d L C)} (h : QL σ x ρ K O) :
    QL σ x (ρ - rate d C₀ * t) K (evo (∑ i, g i) t O) := by
  refine (QL.isClosed σ x hρ' K).mem_of_tendsto (tendsto_iterate_eulerStep (∑ i, g i) O ht) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with m hm
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hmt : (m : ℝ) * (t / m) = t := mul_div_cancel₀ _ hm0
  have := QL.iterate hC₀ (δ := t / m) (by positivity) hρ hg h m (by rw [hmt]; exact hρ')
  rwa [hmt] at this

/-- **Lemma 3.4 (a).** The evolution in imaginary time keeps operators quasi-local. -/
theorem QL.evo {σ : ℂ} {x : Torus d L} {ρ K C₀ t : ℝ} (hC₀ : 0 ≤ C₀) (hρ : ρ ≤ 2)
    (hρ' : 0 ≤ ρ - rate d C₀ * |t|) {g : Torus d L ⊕ Bond d L → Op (Mode d L C)}
    (hg : IsLocal C₀ g) {O : Op (Mode d L C)} (h : QL σ x ρ K O) :
    QL σ x (ρ - rate d C₀ * |t|) K (evo (∑ i, g i) t O) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hρ' ⊢
    exact QL.evo_nonneg hC₀ ht hρ hρ' hg h
  · rw [abs_of_nonpos ht] at hρ' ⊢
    have hneg : IsLocal C₀ fun i => -g i := by
      refine ⟨fun i => ?_, fun i => neg_mem (hg.mem i), fun i => ?_⟩
      · have := (hg.even i).smul (-1)
        rwa [neg_one_smul] at this
      · rw [norm_neg]
        exact hg.norm_le i
    have := QL.evo_nonneg hC₀ (neg_nonneg.2 ht) hρ hρ' hneg h
    rwa [Finset.sum_neg_distrib, evo_neg_left, neg_neg] at this

omit [NeZero d] in
/-- Odd quasi-local operators at two cells nearly anticommute. -/
theorem QL.norm_anticomm_le {x x' : Torus d L} {K K' : ℝ} {O O' : Op (Mode d L C)}
    (h : QL (-1) x 1 K O) (h' : QL (-1) x' 1 K' O') :
    ‖O * O' + O' * O‖ ≤ 2 * (K * K') * Real.exp (-(tdist x x' : ℝ)) := by
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f', h1', h2', h3', h4', h5'⟩ := h'
  have hsum : O * O' + O' * O = ∑ X, ∑ Y, (f X * f' Y + f' Y * f X) := by
    rw [h1, h1', Finset.sum_mul_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm (f := fun X Y => f' X * f Y), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [← Finset.sum_add_distrib]
  have hK' : 0 ≤ K' := le_trans (Finset.sum_nonneg fun Y _ => by positivity) h5'
  have hterm : ∀ X Y : Finset (Torus d L), ‖f X * f' Y + f' Y * f X‖ ≤
      2 * Real.exp (-(tdist x x' : ℝ)) * ((Real.exp (1 * X.card) * ‖f X‖) *
        (Real.exp (1 * Y.card) * ‖f' Y‖)) := by
    intro X Y
    by_cases hX0 : f X = 0
    · simp [hX0]
    by_cases hY0 : f' Y = 0
    · simp [hY0]
    by_cases hdisj : Disjoint X Y
    · have hsub : cellModes C (Y : Set (Torus d L)) ⊆ (cellModes C (X : Set (Torus d L)))ᶜ :=
        fun m (hm : m.cell ∈ Y) (hm' : m.cell ∈ X) => Finset.disjoint_left.1 hdisj hm' hm
      have ho1 : IsOddOp (f X) := by simpa [IsOddOp] using h4 X
      have ho2 : IsOddOp (f' Y) := by simpa [IsOddOp] using h4' Y
      rw [anticommute_of_odd (h3 X) (modeAlg_mono hsub (h3' Y)) ho1 ho2]
      simp only [neg_add_cancel, norm_zero]
      positivity
    · obtain ⟨z, hzX, hzY⟩ := Finset.not_disjoint_iff.1 hdisj
      have hd1 := (h2 X hX0).2 z hzX
      have hd2 := (h2' Y hY0).2 z hzY
      have hd3 := tdist_triangle x z x'
      rw [tdist_comm z x'] at hd3
      have hd : (tdist x x' : ℝ) ≤ X.card + Y.card := by exact_mod_cast (by omega)
      have he : 1 ≤ Real.exp (-(tdist x x' : ℝ)) * (Real.exp (1 * X.card) *
          Real.exp (1 * Y.card)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      calc ‖f X * f' Y + f' Y * f X‖ ≤ 2 * (‖f X‖ * ‖f' Y‖) := by
            refine (norm_add_le _ _).trans ?_
            have := norm_mul_le (f X) (f' Y)
            have := norm_mul_le (f' Y) (f X)
            linarith
        _ ≤ 2 * (Real.exp (-(tdist x x' : ℝ)) * (Real.exp (1 * X.card) *
          Real.exp (1 * Y.card)) * (‖f X‖ * ‖f' Y‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact le_mul_of_one_le_left (by positivity) he
        _ = _ := by ring
  rw [hsum]
  calc _ ≤ ∑ X, ∑ Y, 2 * Real.exp (-(tdist x x' : ℝ)) * ((Real.exp (1 * X.card) * ‖f X‖) *
        (Real.exp (1 * Y.card) * ‖f' Y‖)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun X _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun Y _ => hterm X Y))
    _ = 2 * Real.exp (-(tdist x x' : ℝ)) * ((∑ X, Real.exp (1 * X.card) * ‖f X‖) *
        ∑ Y, Real.exp (1 * Y.card) * ‖f' Y‖) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [Finset.mul_sum]
    _ ≤ 2 * Real.exp (-(tdist x x' : ℝ)) * (K * K') := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul h5 h5' (Finset.sum_nonneg fun Y _ => by positivity)
          (le_trans (Finset.sum_nonneg fun X _ => by positivity) h5)
    _ = _ := by ring

end Quasi

end MeissnerFlux.Src
