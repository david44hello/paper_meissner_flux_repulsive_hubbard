-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.CellExistsState
public import MeissnerFlux.Proofs.CellExistsTwoPoint

/-!
# The couplings for a weak hopping between the rings (Lemma 7.3)

If the Hamiltonians and the projections onto the two states converge, and if the Hamiltonians are
bounded below on the states with an odd number of electrons, then the couplings converge. The limits
are computed from the matrix elements of one ring.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
open MeasureTheory Filter

namespace CellRing

section Trace

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem trace_mul_proj1 (A : Matrix n n ℂ) (x : n → ℂ) :
    (A * proj1 x).trace = star x ⬝ᵥ (A *ᵥ x) := by
  rw [proj1, mul_vecMulVec', Matrix.trace_vecMulVec, dotProduct_comm]

theorem normSq_eq_trace (A : Matrix n n ℂ) (x y : n → ℂ) :
    ‖star y ⬝ᵥ (A *ᵥ x)‖ ^ 2 = ((A * proj1 x * Aᴴ) * proj1 y).trace.re := by
  have h1 : A * proj1 x * Aᴴ = proj1 (A *ᵥ x) := conj_proj1 A x
  rw [trace_mul_proj1, h1, dot_proj1, star_dot_comm (A *ᵥ x) y, norm_star]

theorem tendsto_diag {x : ℕ → n → ℂ} {x₀ : n → ℂ}
    (hx : Tendsto (fun k => proj1 (x k)) atTop (𝓝 (proj1 x₀))) {A : ℕ → Matrix n n ℂ}
    {A₀ : Matrix n n ℂ} (hA : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun k => star (x k) ⬝ᵥ (A k *ᵥ x k)) atTop (𝓝 (star x₀ ⬝ᵥ (A₀ *ᵥ x₀))) := by
  simp only [← trace_mul_proj1]
  exact ((continuous_id.matrix_trace).tendsto _).comp (hA.mul hx)

theorem tendsto_normSq {x y : ℕ → n → ℂ} {x₀ y₀ : n → ℂ}
    (hx : Tendsto (fun k => proj1 (x k)) atTop (𝓝 (proj1 x₀)))
    (hy : Tendsto (fun k => proj1 (y k)) atTop (𝓝 (proj1 y₀))) {A : ℕ → Matrix n n ℂ}
    {A₀ : Matrix n n ℂ} (hA : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun k => ‖star (y k) ⬝ᵥ (A k *ᵥ x k)‖ ^ 2) atTop
      (𝓝 (‖star y₀ ⬝ᵥ (A₀ *ᵥ x₀)‖ ^ 2)) := by
  simp only [normSq_eq_trace]
  have h1 : Tendsto (fun k => (A k)ᴴ) atTop (𝓝 A₀ᴴ) := hA.star
  exact (Complex.continuous_re.tendsto _).comp
    (((continuous_id.matrix_trace).tendsto _).comp (((hA.mul hx).mul h1).mul hy))

theorem tendsto_ht {h : ℕ → Matrix n n ℂ} {h₀ : Matrix n n ℂ} (hh : Tendsto h atTop (𝓝 h₀))
    (τ : ℝ) : Tendsto (fun k => ht (h k) τ) atTop (𝓝 (ht h₀ τ)) := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold ht
  exact (NormedSpace.exp_continuous.tendsto _).comp (hh.const_smul _)

end Trace

section Limits

variable {C : Type} [Fintype C]

/-- A sequence of Hamiltonians that converges and has a gap on the odd states. -/
structure OpSeq (h₀ : CellOp C) (h : ℕ → CellOp C) (c : ℝ) : Prop where
  pos : 0 < c
  herm : ∀ k, (h k).IsHermitian
  real : ∀ k, (h k).map (starRingEnd ℂ) = h k
  par : ∀ k, parity (Mode 0 1 C) * h k = h k * parity (Mode 0 1 C)
  gap : ∀ k, c • po (Mode 0 1 C) ≤ h k * po (Mode 0 1 C)
  lim : Tendsto h atTop (𝓝 h₀)

/-- A sequence of real even unit vectors whose projections converge. -/
structure VecSeq (x₀ : Finset (Mode 0 1 C) → ℂ) (v : ℕ → Finset (Mode 0 1 C) → ℝ) : Prop where
  unit : ∀ k, star (cv (v k)) ⬝ᵥ cv (v k) = 1
  even : ∀ k, parity (Mode 0 1 C) *ᵥ cv (v k) = cv (v k)
  lim : Tendsto (fun k => proj1 (cv (v k))) atTop (𝓝 (proj1 x₀))

variable {h₀ : CellOp C} {h : ℕ → CellOp C} {c : ℝ} (H : OpSeq h₀ h c)
include H

theorem OpSeq.elt_le {r s : ℕ → Finset (Mode 0 1 C) → ℝ} {r₀ s₀ : Finset (Mode 0 1 C) → ℂ}
    (hr : VecSeq r₀ r) (hs : VecSeq s₀ s) (X : CellOp C) {Y : CellOp C} (hY : IsOddOp Y) (k : ℕ)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    |(matElt (r k) (X * heat (h k) τ * Y) (s k)).re| ≤ ‖X‖ * ‖Y‖ * Real.exp (-(c * τ)) := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [matElt_eq]
  exact norm_odd_elt_le (H.herm k) (H.par k) (H.gap k) hY (hr.unit k) (hs.unit k) (hs.even k) hτ

theorem OpSeq.elt_continuous (r s : Finset (Mode 0 1 C) → ℝ) (X Y : CellOp C) (k : ℕ) :
    Continuous fun τ => (matElt r (X * heat (h k) τ * Y) s).re := by
  have h1 : Continuous fun τ => X * ht (h k) τ * Y :=
    (continuous_const.mul (continuous_ht _)).mul continuous_const
  have h2 := Complex.continuous_re.comp ((dotL (cv r) (cv s)).continuous.comp h1)
  refine h2.congr fun τ => ?_
  rw [matElt_eq]
  rfl

theorem OpSeq.prod_le {x y A B e : ℝ} (hx : |x| ≤ A * e) (hy : |y| ≤ B * e) (he : 0 ≤ e)
    (he1 : e ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) : |x * y| ≤ A * B * e := by
  rw [abs_mul]
  calc |x| * |y| ≤ (A * e) * (B * e) := mul_le_mul hx hy (abs_nonneg _) (by positivity)
    _ ≤ (A * e) * (B * 1) := by gcongr
    _ = A * B * e := by ring

theorem OpSeq.bound_integrable (K : ℝ) :
    Integrable (fun τ : ℝ => K * Real.exp (-(c * τ))) (volume.restrict (Set.Ioi 0)) := by
  refine integrableOn_of_exp_bound (K := |K|) (by fun_prop) H.pos fun τ _ => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

theorem OpSeq.exp_le_one {τ : ℝ} (hτ : 0 ≤ τ) : Real.exp (-(c * τ)) ≤ 1 := by
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg H.pos.le hτ

theorem OpSeq.tendsto_mid (X Y : CellOp C) (τ : ℝ) :
    Tendsto (fun k => X * ht (h k) τ * Y) atTop (𝓝 (X * ht h₀ τ * Y)) :=
  ((tendsto_ht H.lim τ).const_mul X).mul_const Y

/-- The coupling `u` converges. -/
theorem OpSeq.coupU_tendsto {o p : ℕ → Finset (Mode 0 1 C) → ℝ}
    {o₀ p₀ : Finset (Mode 0 1 C) → ℂ} (ho : VecSeq o₀ o) (hp : VecSeq p₀ p) :
    Tendsto (fun k => coupU (h k) (o k) (p k)) atTop
      (𝓝 (∫ τ in Set.Ioi (0 : ℝ), ∑ a : Mode 0 1 C, ∑ a' : Mode 0 1 C,
        ‖star p₀ ⬝ᵥ ((ann a' * ht h₀ τ * ann a) *ᵥ o₀)‖ ^ 2)) := by
  unfold coupU
  refine tendsto_integral_of_dominated_convergence
    (fun τ => (∑ a : Mode 0 1 C, ∑ a' : Mode 0 1 C,
      ‖(ann a' : CellOp C)‖ * ‖(ann a : CellOp C)‖ * (‖(ann a' : CellOp C)‖ *
        ‖(ann a : CellOp C)‖)) * Real.exp (-(c * τ))) ?_ (H.bound_integrable _) ?_ ?_
  · intro k
    refine Continuous.aestronglyMeasurable ?_
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun a' _ =>
      (H.elt_continuous _ _ _ _ k).pow 2
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ' : (0 : ℝ) ≤ τ := le_of_lt hτ
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun a _ => ?_
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun a' _ => ?_
    have h1 := H.elt_le hp ho (ann a') (isOddOp_ann a) k hτ'
    rw [Real.norm_eq_abs, pow_two]
    exact H.prod_le h1 h1 (Real.exp_nonneg _) (H.exp_le_one hτ') (by positivity) (by positivity)
  · refine ae_of_all _ fun τ => ?_
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun a' _ => ?_
    have h1 := tendsto_normSq ho.lim hp.lim (H.tendsto_mid (ann a') (ann a) τ)
    refine h1.congr fun k => ?_
    have hreal : (ann a' * ht (h k) τ * ann a).map (starRingEnd ℂ) =
        ann a' * ht (h k) τ * ann a :=
      real_mul (real_mul (ann_map_conj a') (ht_map_conj (H.real k) τ)) (ann_map_conj a)
    have h2 := dot_real hreal (star_cv (p k)) (star_cv (o k))
    rw [matElt_eq, heat_eq_ht, h2, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re]

/-- The couplings `K_{rs}` converge. -/
theorem OpSeq.coupK_tendsto {r s : ℕ → Finset (Mode 0 1 C) → ℝ}
    {r₀ s₀ : Finset (Mode 0 1 C) → ℂ} (hr : VecSeq r₀ r) (hs : VecSeq s₀ s) :
    Tendsto (fun k => coupK (h k) (r k) (s k)) atTop
      (𝓝 (∫ τ in Set.Ioi (0 : ℝ), ∑ a : Mode 0 1 C, ∑ a' : Mode 0 1 C,
        ((star r₀ ⬝ᵥ ((cre a' * ht h₀ τ * ann a) *ᵥ r₀)).re *
            (star s₀ ⬝ᵥ ((cre a' * ht h₀ τ * ann a) *ᵥ s₀)).re +
          (star r₀ ⬝ᵥ ((ann a' * ht h₀ τ * cre a) *ᵥ r₀)).re *
            (star s₀ ⬝ᵥ ((ann a' * ht h₀ τ * cre a) *ᵥ s₀)).re))) := by
  unfold coupK
  refine tendsto_integral_of_dominated_convergence
    (fun τ => (∑ a : Mode 0 1 C, ∑ a' : Mode 0 1 C,
      (‖(cre a' : CellOp C)‖ * ‖(ann a : CellOp C)‖ * (‖(cre a' : CellOp C)‖ *
        ‖(ann a : CellOp C)‖) + ‖(ann a' : CellOp C)‖ * ‖(cre a : CellOp C)‖ *
          (‖(ann a' : CellOp C)‖ * ‖(cre a : CellOp C)‖))) * Real.exp (-(c * τ))) ?_
    (H.bound_integrable _) ?_ ?_
  · intro k
    refine Continuous.aestronglyMeasurable ?_
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun a' _ =>
      ((H.elt_continuous _ _ _ _ k).mul (H.elt_continuous _ _ _ _ k)).add
        ((H.elt_continuous _ _ _ _ k).mul (H.elt_continuous _ _ _ _ k))
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ' : (0 : ℝ) ≤ τ := le_of_lt hτ
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun a _ => ?_
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun a' _ => ?_
    have h1 := H.elt_le hr hr (cre a') (isOddOp_ann a) k hτ'
    have h2 := H.elt_le hs hs (cre a') (isOddOp_ann a) k hτ'
    have h3 := H.elt_le hr hr (ann a') (isOddOp_cre a) k hτ'
    have h4 := H.elt_le hs hs (ann a') (isOddOp_cre a) k hτ'
    rw [add_mul]
    refine norm_add_le_of_le ?_ ?_
    · exact H.prod_le h1 h2 (Real.exp_nonneg _) (H.exp_le_one hτ') (by positivity) (by positivity)
    · exact H.prod_le h3 h4 (Real.exp_nonneg _) (H.exp_le_one hτ') (by positivity) (by positivity)
  · refine ae_of_all _ fun τ => ?_
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun a' _ => ?_
    simp only [matElt_eq, heat_eq_ht]
    have hre : ∀ {x : ℕ → Finset (Mode 0 1 C) → ℝ} {x₀ : Finset (Mode 0 1 C) → ℂ},
        VecSeq x₀ x → ∀ X Y : CellOp C, Tendsto
          (fun k => (star (cv (x k)) ⬝ᵥ ((X * ht (h k) τ * Y) *ᵥ cv (x k))).re) atTop
          (𝓝 (star x₀ ⬝ᵥ ((X * ht h₀ τ * Y) *ᵥ x₀)).re) := fun hx X Y =>
      (Complex.continuous_re.tendsto _).comp (tendsto_diag hx.lim (H.tendsto_mid X Y τ))
    exact ((hre hr _ _).mul (hre hs _ _)).add ((hre hr _ _).mul (hre hs _ _))

end Limits

section Values

variable {m : ℕ} [NeZero m] {ν : ℝ} (R : RingData ν)

/-- The mode `j` of the ring `a`. -/
def mk (a : ZMod m) (j : RMode) : Mode 0 1 (HSite m) := ⟨0, (j.site.1, a), j.spin⟩

theorem sum_mode' {S : Type*} [AddCommMonoid S] (g : Mode 0 1 (HSite m) → S) :
    ∑ M, g M = ∑ a : ZMod m, ∑ j : RMode, g (mk a j) := by
  rw [sum_mode]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_rmode]
  rfl

/-- The integrand of `coupK` for one ring. -/
noncomputable def kI (r s : Bool) (τ : ℝ) : ℝ := ∑ k : RMode, ∑ j : RMode,
  ((mx R τ j k true false r r).re * (mx R τ j k true false s s).re +
    (mx R τ j k false true r r).re * (mx R τ j k false true s s).re)

theorem integrableOn_kI (r s : Bool) : IntegrableOn (kI R r s) (Set.Ioi 0) := by
  unfold kI
  refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => ?_
  exact (integrableOn_mx_mul R _ _ _ _ _ _ _ _ _ _ _ _).add
    (integrableOn_mx_mul R _ _ _ _ _ _ _ _ _ _ _ _)

theorem kI_comm (r s : Bool) (τ : ℝ) : kI R r s τ = kI R s r τ := by
  unfold kI
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

variable {V : Matrix (KIdx m) (Finset (Mode 0 1 (HSite m))) ℂ} (hV : IsUni V)
  (hVa : ∀ M, conjHom V hV (cellAnn M) = ann M)
include hVa

theorem conjHom_lx (a : ZMod m) (j : RMode) (b : Bool) :
    conjHom V hV (Bf a (lx j b)) = if b then cre (mk a j) else ann (mk a j) := by
  have hj := rmode_eq j
  cases b
  · have h := conjHom_ann hV hVa a j.site.1 j.spin
    rw [← hj] at h
    exact h
  · have h := conjHom_cre hV hVa a j.site.1 j.spin
    rw [← hj] at h
    exact h

omit hVa in
theorem conjHom_ht (X : Matrix (KIdx m) (KIdx m) ℂ) (τ : ℝ) :
    ht (conjHom V hV X) τ = conjHom V hV (ht X τ) := by
  let _ : NormedAlgebra ℚ (Matrix (KIdx m) (KIdx m) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (CellOp (HSite m)) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h := NormedSpace.map_exp (conjHom V hV)
    ((conjHom V hV).toAlgHom.toLinearMap.continuous_of_finiteDimensional) ((-τ : ℂ) • X)
  rw [map_smul] at h
  exact h.symm

/-- The matrix elements at the limit, on the product of the Fock spaces of the rings. -/
theorem limit_elt (τ : ℝ) (a' a : ZMod m) (j' j : RMode) (b' b : Bool) (x y : KIdx m → ℂ) :
    star (Vᴴ *ᵥ x) ⬝ᵥ (((if b' then cre (mk a' j') else ann (mk a' j')) *
      ht (conjHom V hV (HK m R)) τ * (if b then cre (mk a j) else ann (mk a j))) *ᵥ (Vᴴ *ᵥ y)) =
      star x ⬝ᵥ (tp R τ a' a j' j b' b *ᵥ y) := by
  rw [← conjHom_lx hV hVa, ← conjHom_lx hV hVa, conjHom_ht hV, ← map_mul, ← map_mul,
    conjHom_mulVec, tr_dot V hV]

/-- The limit of the coupling `u` is the coupling of one ring. -/
theorem limit_u (τ : ℝ) : ∑ M : Mode 0 1 (HSite m), ∑ M' : Mode 0 1 (HSite m),
    ‖star (Vᴴ *ᵥ fp R m) ⬝ᵥ ((ann M' * ht (conjHom V hV (HK m R)) τ * ann M) *ᵥ
      (Vᴴ *ᵥ fo R m))‖ ^ 2 = uI R τ := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hs : (‖((√m)⁻¹ : ℂ)‖) ^ 2 = (m : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg m)]
  have h1 : ∀ (a a' : ZMod m) (j j' : RMode),
      ‖star (Vᴴ *ᵥ fp R m) ⬝ᵥ ((ann (mk a' j') * ht (conjHom V hV (HK m R)) τ * ann (mk a j)) *ᵥ
        (Vᴴ *ᵥ fo R m))‖ ^ 2 =
        if a' = a then (m : ℝ)⁻¹ * (mx R τ j' j false false true false).re ^ 2 else 0 := by
    intro a a' j j'
    have h2 := limit_elt R hV hVa τ a' a j' j false false (fp R m) (fo R m)
    simp only [Bool.false_eq_true, ite_false] at h2
    rw [h2, tp_po, norm_mul, mul_pow, hs]
    split_ifs
    · rw [mx_real, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re]
    · simp
  rw [sum_mode']
  simp only [sum_mode' (m := m) (fun M' => _), h1]
  have h3 : ∀ (a : ZMod m) (j : RMode), ∑ a' : ZMod m, ∑ j' : RMode,
      (if a' = a then (m : ℝ)⁻¹ * (mx R τ j' j false false true false).re ^ 2 else 0) =
      (m : ℝ)⁻¹ * ∑ j' : RMode, (mx R τ j' j false false true false).re ^ 2 := by
    intro a j
    rw [Finset.sum_eq_single a]
    · simp only [ite_true, Finset.mul_sum]
    · intro a' _ ha
      simp [ha]
    · exact fun h => absurd (Finset.mem_univ a) h
  simp only [h3]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc,
    mul_inv_cancel₀ hm, one_mul]
  rfl

/-- The limits of the couplings `K_{rs}`, for two states whose matrix elements are combinations of
those of one ring. -/
theorem limit_k (τ : ℝ) {x y : KIdx m → ℂ} {αx βx αy βy : ℝ}
    (hx : ∀ (a' a : ZMod m) (j' j : RMode) (b' b : Bool),
      star x ⬝ᵥ (tp R τ a' a j' j b' b *ᵥ x) = if a' = a then
        (αx : ℂ) * mx R τ j' j b' b true true + (βx : ℂ) * mx R τ j' j b' b false false else 0)
    (hy : ∀ (a' a : ZMod m) (j' j : RMode) (b' b : Bool),
      star y ⬝ᵥ (tp R τ a' a j' j b' b *ᵥ y) = if a' = a then
        (αy : ℂ) * mx R τ j' j b' b true true + (βy : ℂ) * mx R τ j' j b' b false false else 0) :
    ∑ M : Mode 0 1 (HSite m), ∑ M' : Mode 0 1 (HSite m),
      ((star (Vᴴ *ᵥ x) ⬝ᵥ ((cre M' * ht (conjHom V hV (HK m R)) τ * ann M) *ᵥ (Vᴴ *ᵥ x))).re *
        (star (Vᴴ *ᵥ y) ⬝ᵥ ((cre M' * ht (conjHom V hV (HK m R)) τ * ann M) *ᵥ (Vᴴ *ᵥ y))).re +
      (star (Vᴴ *ᵥ x) ⬝ᵥ ((ann M' * ht (conjHom V hV (HK m R)) τ * cre M) *ᵥ (Vᴴ *ᵥ x))).re *
        (star (Vᴴ *ᵥ y) ⬝ᵥ ((ann M' * ht (conjHom V hV (HK m R)) τ * cre M) *ᵥ
          (Vᴴ *ᵥ y))).re) =
      m * (αx * αy * kI R true true τ + (αx * βy + βx * αy) * kI R true false τ +
        βx * βy * kI R false false τ) := by
  set F : RMode → RMode → ℝ := fun j j' =>
    (αx * (mx R τ j' j true false true true).re + βx * (mx R τ j' j true false false false).re) *
      (αy * (mx R τ j' j true false true true).re + βy * (mx R τ j' j true false false false).re) +
    (αx * (mx R τ j' j false true true true).re + βx * (mx R τ j' j false true false false).re) *
      (αy * (mx R τ j' j false true true true).re + βy * (mx R τ j' j false true false false).re)
    with hF
  have h1 : ∀ (a a' : ZMod m) (j j' : RMode),
      ((star (Vᴴ *ᵥ x) ⬝ᵥ ((cre (mk a' j') * ht (conjHom V hV (HK m R)) τ * ann (mk a j)) *ᵥ
          (Vᴴ *ᵥ x))).re *
        (star (Vᴴ *ᵥ y) ⬝ᵥ ((cre (mk a' j') * ht (conjHom V hV (HK m R)) τ * ann (mk a j)) *ᵥ
          (Vᴴ *ᵥ y))).re +
      (star (Vᴴ *ᵥ x) ⬝ᵥ ((ann (mk a' j') * ht (conjHom V hV (HK m R)) τ * cre (mk a j)) *ᵥ
          (Vᴴ *ᵥ x))).re *
        (star (Vᴴ *ᵥ y) ⬝ᵥ ((ann (mk a' j') * ht (conjHom V hV (HK m R)) τ * cre (mk a j)) *ᵥ
          (Vᴴ *ᵥ y))).re) = if a' = a then F j j' else 0 := by
    intro a a' j j'
    have h2 := fun z => limit_elt R hV hVa τ a' a j' j true false z z
    have h3 := fun z => limit_elt R hV hVa τ a' a j' j false true z z
    simp only [Bool.false_eq_true, ite_false, ite_true] at h2 h3
    rw [h2, h2, h3, h3, hx, hx, hy, hy]
    split_ifs
    · simp only [Complex.add_re, Complex.re_ofReal_mul, hF]
    · simp
  rw [sum_mode']
  simp only [sum_mode' (m := m) (fun M' => _), h1]
  have h3 : ∀ (a : ZMod m) (j : RMode), ∑ a' : ZMod m, ∑ j' : RMode,
      (if a' = a then F j j' else 0) = ∑ j' : RMode, F j j' := by
    intro a j
    rw [Finset.sum_eq_single a]
    · simp only [ite_true]
    · intro a' _ ha
      simp [ha]
    · exact fun h => absurd (Finset.mem_univ a) h
  simp only [h3]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  congr 1
  unfold kI
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [hF]
  ring

end Values

end CellRing

end MeissnerFlux
