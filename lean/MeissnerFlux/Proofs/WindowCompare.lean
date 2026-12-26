-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.WindowRP

/-!
# Comparison of the window with the adapted slices

For fine slices the operator of a window is close to the one with the slices that are adapted to
the two halves of the lattice.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux.Win

open scoped Matrix Matrix.Norms.L2Operator
open Filter Topology

/-! ### A bound for the lifted vector -/

theorem exists_mirror_bound {N : Type*} [Fintype N] [LinearOrder N] (W : Op N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : Op N, ‖mirror W X‖ ≤ K * ‖X‖ := by
  let T : Op N →ₗ[ℝ] Op N :=
    { toFun := mirror W
      map_add' := fun X Y => Mir.add X Y
      map_smul' := fun r X => Mir.real_smul r X }
  let T' : Op N →L[ℝ] Op N := LinearMap.toContinuousLinearMap T
  exact ⟨‖T'‖, norm_nonneg _, fun X => T'.le_opNorm X⟩

theorem Halves.norm_lift_le {N Λ : Type*} [Fintype N] [LinearOrder N] [Fintype Λ] [LinearOrder Λ]
    (H : Halves N Λ) (hz : ∀ l, ‖H.z l‖ = 1) {M : ℕ} (g : Λ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hg : ∀ l, ‖g l‖ ≤ r / M) (v u : Finset (Event M Λ) → Op N) {Kv Ku Km : ℝ} (hKv : 0 ≤ Kv)
    (hKu : 0 ≤ Ku) (hKm : 0 ≤ Km) (hv : ∀ ω, ‖v ω‖ ≤ Kv) (hu : ∀ ω, ‖u ω‖ ≤ Ku)
    (hm : ∀ X, ‖mirror H.W X‖ ≤ Km * ‖X‖) (ω : Finset (Event M Λ)) :
    ‖H.lift g 1 v u ω‖ ≤ Real.exp (Fintype.card Λ * r) * (Kv * (Km * Ku)) := by
  have h1 : ∑ h : Finset (Event M Λ), ∏ m ∈ h, ‖g (evLetter m)‖ ≤
      Real.exp (Fintype.card Λ * r) := by
    have e1 : ∑ h : Finset (Event M Λ), ∏ m ∈ h, ‖g (evLetter m)‖ =
        ∏ m : Event M Λ, (1 + ‖g (evLetter m)‖) := by
      rw [Finset.prod_one_add, Finset.powerset_univ]
    rw [e1]
    refine (Real.prod_one_add_le_exp_sum _ fun _ => norm_nonneg _).trans (Real.exp_le_exp.2 ?_)
    refine (Finset.sum_le_sum fun m _ => hg (evLetter m)).trans ?_
    have hc : Fintype.card (Event M Λ) = M * Fintype.card Λ := by
      rw [show Fintype.card (Event M Λ) = Fintype.card (Fin M × Λ) from
        Fintype.card_congr ofLex, Fintype.card_prod, Fintype.card_fin]
    rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
    push_cast
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
      positivity
    · have : (M : ℝ) ≠ 0 := by positivity
      apply le_of_eq
      field_simp
  unfold Halves.lift
  rw [norm_smul, norm_mul, norm_mul, norm_crossSign, one_pow, norm_one, mul_one, mul_one,
    norm_prod, Finset.prod_congr rfl fun m _ => hz (evLetter m), Finset.prod_const_one, one_mul]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun h _ => ?_
  have h2 : ‖(-1 : ℂ) ^ (H.rightEv ω).card * 1‖ = 1 := by simp
  rw [norm_smul, norm_mul, norm_mul, norm_chi, mul_one, norm_pow, h2, one_pow, one_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  refine (norm_mul_le _ _).trans (mul_le_mul (norm_shift_le _ _ _ hKv hv) ((hm _).trans
    (mul_le_mul_of_nonneg_left (norm_shift_le _ _ _ hKu hu) hKm)) (norm_nonneg _) hKv)

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]
variable {S : CellData C} {j : Fin d} {a : ZMod L} {τ : Torus d L → ℤˣ} {W : Op (Mode d L C)}

/-! ### The adapted slices -/

open scoped Classical in
/-- The sum over the hops in a slice is the hopping through the planes. -/
theorem hopSum_eq (hW : IsMirrorMap S j a τ W) (hL : Even L) (hL4 : 4 ≤ L) {t' s : ℝ}
    (ht' : 0 < t') (hs : 0 < s) (M : ℕ) (A : Bond d L → ℝ) :
    (halvesOf hW hL).hopSum (hopG j a t' s M A) =
      (M : ℂ)⁻¹ • cutTerm W (s * t') (cutOp (C := C) j a) (cutPhase j a A) := by
  unfold Halves.hopSum cutTerm
  rw [Finset.smul_sum]
  symm
  refine Fintype.sum_of_injective (fun r : CutIndex C j a =>
    (toLex ((⟨leftEnd j a r.1.1, r.2.1, r.2.2.1⟩ : Mode d L C), r.2.2.2) : PLetter d L C))
    ?_ _ _ ?_ ?_
  · rintro ⟨⟨b, hb⟩, i, σ, c⟩ ⟨⟨b', hb'⟩, i', σ', c'⟩ h
    have h1 := congrArg (fun l : PLetter d L C => (ofLex l).1.cell) h
    have h2 := congrArg (fun l : PLetter d L C => (ofLex l).1.site) h
    have h3 := congrArg (fun l : PLetter d L C => (ofLex l).1.spin) h
    have h4 := congrArg (fun l : PLetter d L C => (ofLex l).2) h
    simp only at h1 h2 h3 h4
    have h5 := leftEnd_inj hL hL4 hb hb' h1
    subst h5
    subst h2
    subst h3
    subst h4
    rfl
  · intro l hl
    have h0 : hopMu j a t' s M l = 0 := by
      unfold hopMu
      rw [ite_eq_right]
      rintro ⟨b, hb, e⟩
      refine hl ⟨(⟨b, hb⟩, (ofLex l).1.site, (ofLex l).1.spin, (ofLex l).2), ?_⟩
      apply ofLex.injective
      refine Prod.ext ?_ rfl
      change (⟨leftEnd j a b, _, _⟩ : Mode d L C) = (ofLex l).1
      rw [e]
    simp [hopG, h0]
  · rintro ⟨⟨b, hb⟩, i, σ, c⟩
    have hx : leftEnd j a b ∈ leftHalf j a := leftEnd_mem hL hL4 hb
    have e1 : (halvesOf hW hL).cL (toLex ((⟨leftEnd j a b, i, σ⟩ : Mode d L C), c)) =
        cutOp j a (⟨b, hb⟩, i, σ, c) := by
      change (if leftEnd j a b ∈ leftHalf j a then letterOp _ else 0) = _
      rw [ite_eq_left hx]
      rfl
    have e2 : hopG j a t' s M A (toLex ((⟨leftEnd j a b, i, σ⟩ : Mode d L C), c)) =
        (M : ℂ)⁻¹ * ((s * t' : ℝ) : ℂ) *
          Complex.exp (Complex.I * cutPhase (C := C) j a A (⟨b, hb⟩, i, σ, c)) := by
      have hmu : hopMu j a t' s M (toLex ((⟨leftEnd j a b, i, σ⟩ : Mode d L C), c)) =
          √(s * t' / M) := by
        unfold hopMu
        rw [ite_eq_left ⟨b, hb, rfl⟩]
      unfold hopG
      rw [hmu, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      unfold hopNu
      rw [← Complex.exp_nat_mul]
      change _ * Complex.exp (((2 : ℕ) : ℂ) * (Complex.I * (((if c = true then 1 else -1) *
        (cutPot j a A (leftEnd j a b) / 2) : ℝ) : ℂ))) = _
      rw [cutPot_leftEnd hL hL4 A hb]
      unfold cutPhase
      have e3 : ((s * t' / M : ℝ) : ℂ) = (M : ℂ)⁻¹ * ((s * t' : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e3]
      congr 2
      push_cast
      ring
    rw [e1, e2, smul_smul]
    change _ = _ • (_ * mirror W _)
    congr 1
    ring

theorem halfSlice_eq (X : Op (Mode d L C)) (s : ℝ) (M : ℕ) :
    halfSlice X s M = NormedSpace.exp ((M : ℂ)⁻¹ • (((-(s / 2) : ℝ) : ℂ) • X)) := by
  unfold halfSlice
  rw [smul_smul]
  congr 2
  push_cast
  ring

theorem mirror_halfE (hW : IsMirrorMap S j a τ W) (hτ : IsMirrorSigns j a τ) (hL : Even L)
    (hL4 : 4 ≤ L) (t' h s : ℝ) (M : ℕ) (A : Bond d L → ℝ) :
    mirror W (halfE S t' h s j a M (foldR j a A)) =
      NormedSpace.exp ((M : ℂ)⁻¹ • (((-(s / 2) : ℝ) : ℂ) • halfHam S t' h (leftHalf j a)ᶜ A)) := by
  unfold halfE
  rw [mirror_exp hW.unitary, Mir.smul, Mir.smul, Complex.conj_ofReal,
    hW.halfHam_eq hτ hL hL4 t' h (foldR j a A) A fun b h1 h2 => ?_]
  · simp
  · unfold foldR
    rw [ite_eq_right (fun h4 => h4.1 h1), ite_eq_left ⟨h1, h2⟩, bondFlip_sq]

/-- The vector of a window of the model. -/
noncomputable def winV (S : CellData C) (t' h s : ℝ) (A : Bond d L → ℝ) (M : ℕ) :
    Finset (Event M (PLetter d L C)) → Op (Mode d L C) :=
  windowVec (halfSlice (hamGen S t' h A) s M) 1 letterOp M

theorem winV_eq (S : CellData C) (t' h s : ℝ) (A : Bond d L → ℝ) (M : ℕ)
    (ω : Finset (Event M (PLetter d L C))) :
    winV S t' h s A M ω = splitVec (((-(s / 2) : ℝ) : ℂ) • hamGen S t' h A) 0 0 letterOp M ω := by
  unfold winV splitVec
  rw [halfSlice_eq, smul_zero, NormedSpace.exp_zero, mul_one, add_zero]

theorem bdd_winV (S : CellData C) (t' h s : ℝ) (A : Bond d L → ℝ) :
    Bdd (fun M => winV S t' h s A M) := by
  refine ⟨Real.exp (2 * (‖((-(s / 2) : ℝ) : ℂ) • hamGen S t' h A‖ + ‖(0 : Op (Mode d L C))‖) +
    ‖(0 : Op (Mode d L C))‖), (Real.exp_pos _).le, fun M ω => ?_⟩
  beta_reduce
  rw [winV_eq]
  exact norm_splitVec_le _ _ _ norm_letterOp_le M ω

theorem norm_cL_le (hW : IsMirrorMap S j a τ W) (hL : Even L) (l : PLetter d L C) :
    ‖(halvesOf hW hL).cL l‖ ≤ 1 := by
  classical
  change ‖(if (ofLex l).1.cell ∈ leftHalf j a then letterOp l else 0 : Op (Mode d L C))‖ ≤ 1
  split_ifs
  · exact norm_letterOp_le l
  · simp

theorem freeL_eq (hW : IsMirrorMap S j a τ W) (hL : Even L) (t' h s : ℝ) (M : ℕ)
    (A : Bond d L → ℝ) (ω : Finset (Event M (PLetter d L C))) :
    freeL hW hL t' h s M A ω =
      splitVec (((-(s / 2) : ℝ) : ℂ) • halfHam S t' h (leftHalf j a) A) 0 0
        (halvesOf hW hL).cL M ω := by
  unfold freeL splitVec halfE
  rw [smul_zero, NormedSpace.exp_zero, mul_one, add_zero]

theorem bdd_freeL (hW : IsMirrorMap S j a τ W) (hL : Even L) (t' h s : ℝ) (A : Bond d L → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M ω, ‖freeL hW hL t' h s M A ω‖ ≤ K := by
  refine ⟨Real.exp (2 * (‖((-(s / 2) : ℝ) : ℂ) • halfHam S t' h (leftHalf j a) A‖ +
    ‖(0 : Op (Mode d L C))‖) + ‖(0 : Op (Mode d L C))‖), (Real.exp_pos _).le, fun M ω => ?_⟩
  rw [freeL_eq]
  exact norm_splitVec_le _ _ _ (norm_cL_le hW hL) M ω

theorem norm_hopG_le {t' s : ℝ} (ht' : 0 < t') (hs : 0 < s) (M : ℕ) (A : Bond d L → ℝ)
    (l : PLetter d L C) : ‖hopG j a t' s M A l‖ ≤ s * t' / M := by
  unfold hopG
  rw [norm_mul, norm_pow, norm_pow, norm_hopNu, one_pow, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  unfold hopMu
  split_ifs
  · rw [Real.sq_sqrt (by positivity)]
  · rw [zero_pow two_ne_zero]
    positivity

theorem bdd_liftV (hW : IsMirrorMap S j a τ W) (hL : Even L) (t' h : ℝ) {s : ℝ} (ht' : 0 < t')
    (hs : 0 < s) (A : Bond d L → ℝ) : Bdd (fun M => liftV hW hL t' h s M A) := by
  obtain ⟨Km, hKm, hm⟩ := exists_mirror_bound W
  obtain ⟨Kv, hKv, hv⟩ := bdd_freeL hW hL t' h s A
  obtain ⟨Ku, hKu, hu⟩ := bdd_freeL hW hL t' h s (foldR j a A)
  exact ⟨Real.exp (Fintype.card (PLetter d L C) * (s * t')) * (Kv * (Km * Ku)), by positivity,
    fun M ω => (halvesOf hW hL).norm_lift_le (norm_halvesOf_z hW hL)
      (hopG j a t' s M A) (r := s * t') (by positivity) (norm_hopG_le ht' hs M A)
      (freeL hW hL t' h s M A) (freeL hW hL t' h s M (foldR j a A)) hKv hKu hKm (hv M) (hu M) hm ω⟩

open scoped Classical in
/-- On sets without two events in one slice, the lifted vector is a product of adapted slices. -/
theorem liftV_eq (hW : IsMirrorMap S j a τ W) (hτ : IsMirrorSigns j a τ) (hL : Even L)
    (hL4 : 4 ≤ L) (t' h : ℝ) {s : ℝ} (ht' : 0 < t') (hs : 0 < s) (A : Bond d L → ℝ) (M : ℕ)
    {ω : Finset (Event M (PLetter d L C))} (hω : Sep ω) :
    liftV hW hL t' h s M A ω =
      splitVec (((-(s / 2) : ℝ) : ℂ) • halfHam S t' h (leftHalf j a) A)
        (((-(s / 2) : ℝ) : ℂ) • halfHam S t' h (leftHalf j a)ᶜ A)
        (cutTerm W (s * t') (cutOp (C := C) j a) (cutPhase j a A)) letterOp M ω := by
  have h1 := (halvesOf hW hL).lift_windowVec (hopG j a t' s M A) (halfE_mem S t' h s j a M A)
    (halfE_even S t' h s j a M A) (halfE_mem S t' h s j a M (foldR j a A))
    (halfE_even S t' h s j a M (foldR j a A)) hω
  rw [halvesOf_letter, hopSum_eq hW hL hL4 ht' hs] at h1
  refine h1.trans ?_
  change windowVec (halfE S t' h s j a M A * mirror W (halfE S t' h s j a M (foldR j a A))) _ _ _ _
    = _
  rw [mirror_halfE hW hτ hL hL4]
  rfl

theorem small_sub (hW : IsMirrorMap S j a τ W) (hτ : IsMirrorSigns j a τ) (hL : Even L)
    (hL4 : 4 ≤ L) (t' h : ℝ) {s : ℝ} (ht' : 0 < t') (hs : 0 < s) (A : Bond d L → ℝ) (k : ℕ) :
    Small k (fun M => winV S t' h s A M - liftV hW hL t' h s M A) := by
  classical
  obtain ⟨K, hK, h1⟩ := bdd_winV S t' h s A
  obtain ⟨K', hK', h2⟩ := bdd_liftV hW hL t' h ht' hs A
  have hsplit : ((-(s / 2) : ℝ) : ℂ) • hamGen S t' h A + ((-(s / 2) : ℝ) : ℂ) • hamGen S t' h A +
      (0 + 0) + 0 = ((-(s / 2) : ℝ) : ℂ) • halfHam S t' h (leftHalf j a) A +
        ((-(s / 2) : ℝ) : ℂ) • halfHam S t' h (leftHalf j a) A +
      (((-(s / 2) : ℝ) : ℂ) • halfHam S t' h (leftHalf j a)ᶜ A +
        ((-(s / 2) : ℝ) : ℂ) • halfHam S t' h (leftHalf j a)ᶜ A) +
      cutTerm W (s * t') (cutOp (C := C) j a) (cutPhase j a A) := by
    rw [← hW.cut_sum hτ hL hL4 s t' A, hamGen_eq_halves S t' h j a A]
    push_cast
    module
  obtain ⟨ε, e1, e2, e3⟩ := exists_splitVec_sub_le _ _ _ _ _ _ hsplit
    (norm_letterOp_le (d := d) (L := L) (C := C)) k
  refine ⟨ε, K + K', e1, e2, by positivity, fun M ω hω => ⟨?_, fun hsep => ?_⟩⟩
  · refine (norm_sub_le _ _).trans ((add_le_add (h1 M ω) (h2 M ω)).trans ?_)
    linarith [e2 M]
  · beta_reduce
    rw [Pi.sub_apply, winV_eq, liftV_eq hW hτ hL hL4 t' h ht' hs A M hsep]
    exact e3 M ω hω

/-- The operator of a window of the model. -/
noncomputable def winO (S : CellData C) (t' h s γ : ℝ) (A φ : Bond d L → ℝ) (M : ℕ) :
    Op (Mode d L C) :=
  windowOp (halfSlice (hamGen S t' h A) s M) 1 letterOp M (srcProd S t' s γ M A φ)

theorem winO_eq (S : CellData C) (t' h s γ : ℝ) (A φ : Bond d L → ℝ) (M : ℕ) :
    winO S t' h s γ A φ M = act (srcProd S t' s γ M A φ) (winV S t' h s A M) ∅ := rfl

theorem bdd_winO (S : CellData C) (t' h s γ : ℝ) (A φ : Bond d L → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M, ‖winO S t' h s γ A φ M‖ ≤ K := by
  obtain ⟨K, h1, h2⟩ := (bdd_winV S t' h s A).srcList S t' s γ A φ
    (Finset.univ : Finset (Bond d L)).toList
  exact ⟨K, h1, fun M => h2 M ∅⟩

theorem bdd_winT (hW : IsMirrorMap S j a τ W) (hL : Even L) (t' h γ : ℝ) {s : ℝ} (ht' : 0 < t')
    (hs : 0 < s) (A φ : Bond d L → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M, ‖winT hW hL t' h s γ M A φ‖ ≤ K := by
  obtain ⟨K, h1, h2⟩ := (bdd_liftV hW hL t' h ht' hs A).srcList S t' s γ A φ
    (Finset.univ : Finset (Bond d L)).toList
  exact ⟨K, h1, fun M => h2 M ∅⟩

/-- For fine slices the two operators of a window agree. -/
theorem tendsto_winO_sub (hW : IsMirrorMap S j a τ W) (hτ : IsMirrorSigns j a τ) (hL : Even L)
    (hL4 : 4 ≤ L) (t' h γ : ℝ) {s : ℝ} (ht' : 0 < t') (hs : 0 < s) (A φ : Bond d L → ℝ) :
    Tendsto (fun M => ‖winO S t' h s γ A φ M - winT hW hL t' h s γ M A φ‖) atTop (𝓝 0) := by
  obtain ⟨ε, K, h1, -, -, h4⟩ := (small_sub hW hτ hL hL4 t' h ht' hs A
    (0 + 2 * (Finset.univ : Finset (Bond d L)).toList.length)).srcList S t' s γ A φ
    (Finset.univ : Finset (Bond d L)).toList 0
  refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) h1
  have h5 := (h4 M ∅ (by simp)).2 sep_empty
  beta_reduce at h5
  rw [act_sub_right] at h5
  exact h5

/-! ### Traces of products of windows -/

theorem norm_trace_le {N : Type*} [Fintype N] [LinearOrder N] (X : Op N) :
    ‖X.trace‖ ≤ Fintype.card (Finset N) * ‖X‖ := by
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    Matrix.norm_apply_le_l2_opNorm X i i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem exists_common_bound {N : Type*} [Fintype N] [LinearOrder N] {n : ℕ}
    (T : Fin n → ℕ → Op N) (h : ∀ w, ∃ K : ℝ, 0 ≤ K ∧ ∀ M, ‖T w M‖ ≤ K) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ w M, ‖T w M‖ ≤ K := by
  choose K h1 h2 using h
  refine ⟨1 + ∑ w, K w, le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => h1 w),
    fun w M => (h2 w M).trans ?_⟩
  have := Finset.single_le_sum (fun w _ => h1 w) (Finset.mem_univ w)
  linarith

theorem exists_trace_bound {N : Type*} [Fintype N] [LinearOrder N] {n : ℕ}
    (T : Fin n → ℕ → Op N) (h : ∀ w, ∃ K : ℝ, 0 ≤ K ∧ ∀ M, ‖T w M‖ ≤ K) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M, ‖(List.ofFn fun w => T w M).prod.trace‖ ≤ K := by
  obtain ⟨K, h1, h2⟩ := exists_common_bound T h
  refine ⟨Fintype.card (Finset N) * K ^ n, by positivity, fun M => (norm_trace_le _).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (norm_ofFn_prod_le _ fun w => h2 w M) (by positivity)

theorem tendsto_trace_sub {N : Type*} [Fintype N] [LinearOrder N] {n : ℕ}
    (T T' : Fin n → ℕ → Op N) (h : ∀ w, ∃ K : ℝ, 0 ≤ K ∧ ∀ M, ‖T w M‖ ≤ K)
    (h' : ∀ w, ∃ K : ℝ, 0 ≤ K ∧ ∀ M, ‖T' w M‖ ≤ K)
    (hT : ∀ w, Tendsto (fun M => ‖T w M - T' w M‖) atTop (𝓝 0)) :
    Tendsto (fun M => |‖(List.ofFn fun w => T w M).prod.trace‖ -
      ‖(List.ofFn fun w => T' w M).prod.trace‖|) atTop (𝓝 0) := by
  obtain ⟨K, h1, h2⟩ := exists_common_bound T h
  obtain ⟨K', h1', h2'⟩ := exists_common_bound T' h'
  have hsum : Tendsto (fun M => (Fintype.card (Finset N) : ℝ) *
      ((K + K') ^ n * ∑ w, ‖T w M - T' w M‖)) atTop (𝓝 0) := by
    simpa using ((tendsto_finsetSum (Finset.univ : Finset (Fin n))
      fun w _ => hT w).const_mul ((K + K') ^ n)).const_mul (Fintype.card (Finset N) : ℝ)
  refine squeeze_zero (fun _ => abs_nonneg _) (fun M => ?_) hsum
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← Matrix.trace_sub]
  refine (norm_trace_le _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact norm_ofFn_prod_sub_le _ _ (by linarith) (fun w => (h2 w M).trans (by linarith))
    fun w => (h2' w M).trans (by linarith)

/-! ### The upper limits -/

theorem limsup_sq_le {f f₁ f₂ e : ℕ → ℝ} {K : ℝ} (h0 : ∀ M, 0 ≤ f M)
    (h1 : ∀ M, 0 ≤ f₁ M) (h2 : ∀ M, 0 ≤ f₂ M) (h1' : ∀ M, f₁ M ≤ K) (h2' : ∀ M, f₂ M ≤ K)
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ M in atTop, f M ^ 2 ≤ f₁ M * f₂ M + e M) :
    limsup f atTop ^ 2 ≤ limsup f₁ atTop * limsup f₂ atTop := by
  have hb1 : IsBoundedUnder (· ≤ ·) atTop f₁ := isBoundedUnder_of ⟨K, h1'⟩
  have hb2 : IsBoundedUnder (· ≤ ·) atTop f₂ := isBoundedUnder_of ⟨K, h2'⟩
  have hF1 : 0 ≤ limsup f₁ atTop :=
    le_limsup_of_frequently_le (Eventually.of_forall h1).frequently hb1
  have hF2 : 0 ≤ limsup f₂ atTop :=
    le_limsup_of_frequently_le (Eventually.of_forall h2).frequently hb2
  have hstep : ∀ ε : ℝ, 0 < ε → limsup f atTop ^ 2 ≤
      (limsup f₁ atTop + ε) * (limsup f₂ atTop + ε) + ε := by
    intro ε hε
    have e1 := eventually_lt_of_limsup_lt (lt_add_of_pos_right (limsup f₁ atTop) hε) hb1
    have e2 := eventually_lt_of_limsup_lt (lt_add_of_pos_right (limsup f₂ atTop) hε) hb2
    have e3 := he.eventually (gt_mem_nhds hε)
    set Q := (limsup f₁ atTop + ε) * (limsup f₂ atTop + ε) + ε with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have hev : ∀ᶠ M in atTop, f M ≤ √Q := by
      filter_upwards [e1, e2, e3, h] with M g1 g2 g3 g4
      refine Real.le_sqrt_of_sq_le (g4.trans ?_)
      have := mul_le_mul g1.le g2.le (h2 M) (by positivity)
      linarith
    have hco : IsCoboundedUnder (· ≤ ·) atTop f :=
      (isBoundedUnder_of ⟨0, h0⟩ : IsBoundedUnder (· ≥ ·) atTop f).isCoboundedUnder_le
    have hle : limsup f atTop ≤ √Q := limsup_le_of_le hco hev
    have hF : 0 ≤ limsup f atTop := le_limsup_of_frequently_le
      (Eventually.of_forall h0).frequently ⟨√Q, by simpa using hev⟩
    calc limsup f atTop ^ 2 ≤ √Q ^ 2 := pow_le_pow_left₀ hF hle 2
      _ = Q := Real.sq_sqrt hQ0
  have hlim : Tendsto (fun ε : ℝ => (limsup f₁ atTop + ε) * (limsup f₂ atTop + ε) + ε)
      (𝓝[>] 0) (𝓝 (limsup f₁ atTop * limsup f₂ atTop)) := by
    have hc : Continuous fun ε : ℝ => (limsup f₁ atTop + ε) * (limsup f₂ atTop + ε) + ε := by
      fun_prop
    have := hc.tendsto 0
    simp only [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hstep ε hε)

end MeissnerFlux.Win
