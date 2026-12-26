-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.WindowPairs

/-!
# The two halves of the lattice, and the sources on both of them
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux.Win

open scoped Matrix Matrix.Norms.L2Operator

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]
variable {S : CellData C} {j : Fin d} {a : ZMod L} {τ : Torus d L → ℤˣ} {W : Op (Mode d L C)}

theorem isOddOp_letterOp (l : PLetter d L C) : IsOddOp (letterOp l) := by
  unfold letterOp
  split_ifs
  · exact isOddOp_cre _
  · exact isOddOp_ann _

theorem norm_letterOp_le (l : PLetter d L C) : ‖(letterOp l : Op (Mode d L C))‖ ≤ 1 := by
  unfold letterOp
  split_ifs
  · exact norm_cre_le _
  · exact norm_ann_le _

/-- The mirror image of a letter. The map `Θ` exchanges annihilation and creation operators. -/
def mirLetter (j : Fin d) (a : ZMod L) (l : PLetter d L C) : PLetter d L C :=
  toLex (reflMode j a (ofLex l).1, !(ofLex l).2)

theorem mirLetter_mirLetter (j : Fin d) (a : ZMod L) (l : PLetter d L C) :
    mirLetter j a (mirLetter j a l) = l := by
  apply ofLex.injective
  refine Prod.ext ?_ ?_
  · exact reflMode_reflMode j a _
  · exact Bool.not_not _

open scoped Classical in
/-- The two halves of the lattice. -/
noncomputable def halvesOf (hW : IsMirrorMap S j a τ W) (hL : Even L) :
    Halves (Mode d L C) (PLetter d L C) where
  S := cellModes C (leftHalf j a)
  W := W
  isL l := (ofLex l).1.cell ∈ leftHalf j a
  θ := mirLetter j a
  z l := if (ofLex l).2 then -mirrorCoeff S τ (reflMode j a (ofLex l).1)
    else mirrorCoeff S τ (reflMode j a (ofLex l).1)
  cL l := if (ofLex l).1.cell ∈ leftHalf j a then letterOp l else 0
  unitary := hW.unitary
  map_mem := fun _ hA => hW.mirror_mem hL hA
  map_parity := hW.mirror_parity
  θ_inj := fun l l' h => by
    rw [← mirLetter_mirLetter j a l, h, mirLetter_mirLetter]
  cL_mem := fun l => by
    split_ifs with h
    · unfold letterOp
      split_ifs
      · exact cre_mem_modeAlg h
      · exact ann_mem_modeAlg h
    · exact zero_mem _
  cL_odd := fun l => by
    split_ifs with h
    · exact isOddOp_letterOp l
    · simp [IsOddOp]

open scoped Classical in
theorem halvesOf_letter (hW : IsMirrorMap S j a τ W) (hL : Even L) :
    (halvesOf hW hL).letter = letterOp := by
  funext l
  obtain ⟨m, b⟩ := l
  unfold Halves.letter
  by_cases hm : m.cell ∈ leftHalf j a
  · simp only [halvesOf]
    change (if m.cell ∈ leftHalf j a then (if m.cell ∈ leftHalf j a then _ else _) else _) = _
    rw [ite_eq_left hm, ite_eq_left hm]
  · have hm' : (reflMode j a m).cell ∈ leftHalf j a := by
      by_contra h
      exact hm (by
        have := (refl_mem_leftHalf_iff hL j a m.cell)
        exact not_not.1 fun h' => h (this.2 h'))
    simp only [halvesOf]
    change (if m.cell ∈ leftHalf j a then _ else (if b = true then -mirrorCoeff S τ (reflMode j a m)
      else mirrorCoeff S τ (reflMode j a m)) • mirror W
        (if (reflMode j a m).cell ∈ leftHalf j a then
          (letterOp (toLex (reflMode j a m, !b)) : Op (Mode d L C)) else 0)) = _
    rw [ite_eq_right hm, ite_eq_left hm']
    have hc := mirrorCoeff_sq (S := S) (τ := τ) (reflMode j a m)
    cases b
    · change mirrorCoeff S τ (reflMode j a m) • mirror W (cre (reflMode j a m)) = ann m
      rw [hW.cre_eq, reflMode_reflMode, smul_smul, mul_neg, hc, neg_neg, one_smul]
    · change (-mirrorCoeff S τ (reflMode j a m)) • mirror W (ann (reflMode j a m)) = cre m
      rw [hW.ann_eq, reflMode_reflMode, smul_smul, neg_mul, hc, neg_neg, one_smul]

theorem norm_halvesOf_z (hW : IsMirrorMap S j a τ W) (hL : Even L) (l : PLetter d L C) :
    ‖(halvesOf hW hL).z l‖ = 1 := by
  have h : ∀ m : Mode d L C, ‖mirrorCoeff S τ m‖ = 1 := by
    intro m
    have h1 := mirrorCoeff_mul_conj S τ m
    rw [Complex.mul_conj'] at h1
    have h2 : ‖mirrorCoeff S τ m‖ ^ 2 = 1 := by exact_mod_cast h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  simp only [halvesOf]
  split_ifs
  · rw [norm_neg, h]
  · exact h _

/-! ### The pair fields of the two halves -/

section Lift

variable {M : ℕ}

theorem lift_pairSource_left (hW : IsMirrorMap S j a τ W) (hL : Even L) (g : PLetter d L C → ℂ)
    (s : ℝ) {x : Torus d L} (hx : x ∈ leftHalf j a) (b : Bool)
    (v u : Finset (Event M (PLetter d L C)) → Op (Mode d L C)) :
    act (pairSource S s M x b) ((halvesOf hW hL).lift g 1 v u) =
      (halvesOf hW hL).lift g 1 (act (pairSource S s M x b) v) u := by
  rw [act_pairSource, act_pairSource, Halves.lift_smul_left]
  congr 1
  simp only [Halves.lift_sum_left, Halves.lift_smul_left, act_pairEvent]
  refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Halves.lift_ann_left (halvesOf hW hL) g (m := pairUp x i b τ₁) hx,
    Halves.lift_ann_left (halvesOf hW hL) g (m := pairDown x k b τ₂) hx]

theorem lift_pairSourceAt_left (hW : IsMirrorMap S j a τ W) (hL : Even L)
    (g : PLetter d L C → ℂ) (s γ : ℝ) {x : Torus d L} (hx : x ∈ leftHalf j a)
    (v u : Finset (Event M (PLetter d L C)) → Op (Mode d L C)) :
    act (pairSourceAt S s M γ x) ((halvesOf hW hL).lift g 1 v u) =
      (halvesOf hW hL).lift g 1 (act (pairSourceAt S s M γ x) v) u := by
  rw [act_pairSourceAt, act_pairSourceAt, Halves.lift_add_left, Halves.lift_smul_left,
    Halves.lift_smul_left, lift_pairSource_left hW hL g s hx, lift_pairSource_left hW hL g s hx]

theorem lift_pairSource_right (hW : IsMirrorMap S j a τ W) (hL : Even L) (g : PLetter d L C → ℂ)
    (s : ℝ) {x : Torus d L} (hx : x ∈ leftHalf j a) (b : Bool)
    (v : Finset (Event M (PLetter d L C)) → Op (Mode d L C))
    {u : Finset (Event M (PLetter d L C)) → Op (Mode d L C)} (hu : SepSupp u) :
    act (pairSource S s M (refl j a x) b) ((halvesOf hW hL).lift g 1 v u) =
      (halvesOf hW hL).lift g 1 v (act (pairSource S s M x (!b)) u) := by
  have hx' : refl j a x ∉ leftHalf j a := fun h => (refl_mem_leftHalf_iff hL j a x).1 h hx
  rw [act_pairSource, act_pairSource, Halves.lift_smul_right, Complex.conj_ofReal, eps_refl hL]
  have hcoef : ((s / M) ^ 2 * ((-eps x : ℤˣ) : ℤ) * (if b then -1 else 1) : ℝ) =
      (s / M) ^ 2 * (eps x : ℤ) * (if (!b) = true then -1 else 1) := by
    cases b <;> simp
  rw [hcoef]
  congr 1
  simp only [Halves.lift_sum_right, Halves.lift_smul_right, act_pairEvent, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hik : S.kappa i = S.kappa k
  · rw [S.f_eq_zero i k hik]
    simp
  congr 1
  rw [Halves.lift_pair_right (halvesOf hW hL) g (m := pairDown (refl j a x) k b τ₂)
    (m' := pairUp (refl j a x) i b τ₁) hx' hx' v hu]
  have e1 : (halvesOf hW hL).evMap (pairDown (refl j a x) k b τ₂) = pairDown x k (!b) τ₂ := by
    change (toLex (τ₂, toLex ((⟨refl j a (refl j a x), k, Spin.down⟩ : Mode d L C), !b)) :
      Event M (PLetter d L C)) = _
    rw [refl_refl]
    rfl
  have e2 : (halvesOf hW hL).evMap (pairUp (refl j a x) i b τ₁) = pairUp x i (!b) τ₁ := by
    change (toLex (τ₁, toLex ((⟨refl j a (refl j a x), i, Spin.up⟩ : Mode d L C), !b)) :
      Event M (PLetter d L C)) = _
    rw [refl_refl]
    rfl
  have e3 : (halvesOf hW hL).z (evLetter (pairDown (refl j a x) k b τ₂)) *
      (halvesOf hW hL).z (evLetter (pairUp (refl j a x) i b τ₁)) = 1 := by
    have hone : mirrorCoeff S τ ⟨refl j a (refl j a x), k, Spin.down⟩ *
        mirrorCoeff S τ ⟨refl j a (refl j a x), i, Spin.up⟩ = 1 := by
      unfold mirrorCoeff
      linear_combination (Complex.I ^ 2 * (((τ (refl j a (refl j a x)) : ℤˣ) : ℤ) : ℂ) *
        (((τ (refl j a (refl j a x)) : ℤˣ) : ℤ) : ℂ)) * kappa_mul_of_ne hik -
        (((τ (refl j a (refl j a x)) : ℤˣ) : ℤ) : ℂ) *
        (((τ (refl j a (refl j a x)) : ℤˣ) : ℤ) : ℂ) * Complex.I_sq +
        unit_sq (τ (refl j a (refl j a x)))
    change (if b = true then -mirrorCoeff S τ ⟨refl j a (refl j a x), k, Spin.down⟩
        else mirrorCoeff S τ ⟨refl j a (refl j a x), k, Spin.down⟩) *
      (if b = true then -mirrorCoeff S τ ⟨refl j a (refl j a x), i, Spin.up⟩
        else mirrorCoeff S τ ⟨refl j a (refl j a x), i, Spin.up⟩) = 1
    cases b
    · simpa using hone
    · simpa using hone
  rw [e1, e2, e3, one_smul]

theorem lift_pairSourceAt_right (hW : IsMirrorMap S j a τ W) (hL : Even L)
    (g : PLetter d L C → ℂ) (s γ : ℝ) {x : Torus d L} (hx : x ∈ leftHalf j a)
    (v : Finset (Event M (PLetter d L C)) → Op (Mode d L C))
    {u : Finset (Event M (PLetter d L C)) → Op (Mode d L C)} (hu : SepSupp u) :
    act (pairSourceAt S s M γ (refl j a x)) ((halvesOf hW hL).lift g 1 v u) =
      (halvesOf hW hL).lift g 1 v (act (pairSourceAt S s M γ x) u) := by
  rw [act_pairSourceAt, act_pairSourceAt, Halves.lift_add_right, Halves.lift_smul_right,
    Halves.lift_smul_right, lift_pairSource_right hW hL g s hx _ v hu,
    lift_pairSource_right hW hL g s hx _ v hu, conj_exp_I, conj_exp_neg_I, add_comm]
  rfl

theorem SepSupp.pairSourceAt {u : Finset (Event M (PLetter d L C)) → Op (Mode d L C)}
    (hu : SepSupp u) (S : CellData C) (s γ : ℝ) (x : Torus d L) :
    SepSupp (act (pairSourceAt S s M γ x) u) := by
  have h : ∀ b, SepSupp (act (pairSource S s M x b) u) := fun b => by
    rw [act_pairSource]
    refine SepSupp.smul _ (SepSupp.sum _ _ fun τ₁ _ => SepSupp.sum _ _ fun τ₂ _ =>
      SepSupp.sum _ _ fun i _ => SepSupp.sum _ _ fun k _ => SepSupp.smul _ ?_)
    rw [act_pairEvent]
    exact (hu.ann _).ann _
  rw [act_pairSourceAt]
  exact ((h _).smul _).add ((h _).smul _)

theorem SepSupp.srcFactor {u : Finset (Event M (PLetter d L C)) → Op (Mode d L C)}
    (hu : SepSupp u) (S : CellData C) (t' s γ : ℝ) (A φ : Bond d L → ℝ) (b : Bond d L) :
    SepSupp (act (MeissnerFlux.srcFactor S t' s γ M A φ b) u) := by
  rw [act_srcFactor]
  exact (hu.smul _).add (((hu.pairSourceAt S s _ _).add ((hu.pairSourceAt S s _ _).smul _)).smul _)

theorem SepSupp.srcList {u : Finset (Event M (PLetter d L C)) → Op (Mode d L C)}
    (hu : SepSupp u) (S : CellData C) (t' s γ : ℝ) (A φ : Bond d L → ℝ) (l : List (Bond d L)) :
    SepSupp (act (l.map (MeissnerFlux.srcFactor S t' s γ M A φ)).prod u) := by
  induction l with
  | nil => simpa [act_one] using hu
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, act_mul]
    exact ih.srcFactor S t' s γ A φ b

/-! ### The sources on the bonds inside of the halves -/

theorem lift_srcList_left (hW : IsMirrorMap S j a τ W) (hL : Even L) (g : PLetter d L C → ℂ)
    (t' s γ : ℝ) (A φ : Bond d L → ℝ) (l : List (Bond d L))
    (hl : ∀ b ∈ l, b.1 ∈ leftHalf j a ∧ bondEnd b ∈ leftHalf j a)
    (v u : Finset (Event M (PLetter d L C)) → Op (Mode d L C)) :
    act (l.map (srcFactor S t' s γ M A φ)).prod ((halvesOf hW hL).lift g 1 v u) =
      (halvesOf hW hL).lift g 1 (act (l.map (srcFactor S t' s γ M A φ)).prod v) u := by
  induction l with
  | nil => simp [act_one]
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := hl b (by simp)
    rw [List.map_cons, List.prod_cons, act_mul, ih fun b' hb' => hl b' (by simp [hb']), act_mul,
      act_srcFactor, act_srcFactor, lift_pairSourceAt_left hW hL g s _ h1,
      lift_pairSourceAt_left hW hL g s _ h2]
    simp only [Halves.lift_add_left, Halves.lift_smul_left]

theorem lift_srcFactor_right (hW : IsMirrorMap S j a τ W) (hL : Even L) (g : PLetter d L C → ℂ)
    (t' s γ : ℝ) (A φ A' φ' : Bond d L → ℝ) {b : Bond d L} (h1 : b.1 ∈ leftHalf j a)
    (h2 : bondEnd b ∈ leftHalf j a) (hA : A' b = bondFlip j b.2 * A (reflBond j a b))
    (hφ : φ' b = bondFlip j b.2 * φ (reflBond j a b))
    (v : Finset (Event M (PLetter d L C)) → Op (Mode d L C))
    {u : Finset (Event M (PLetter d L C)) → Op (Mode d L C)} (hu : SepSupp u) :
    act (srcFactor S t' s γ M A φ (reflBond j a b)) ((halvesOf hW hL).lift g 1 v u) =
      (halvesOf hW hL).lift g 1 v (act (srcFactor S t' s γ M A' φ' b) u) := by
  obtain ⟨x, l⟩ := b
  simp only at h1 h2 hA hφ
  rw [act_srcFactor, act_srcFactor]
  simp only [Halves.lift_add_right, Halves.lift_smul_right, Complex.conj_ofReal, map_neg, map_one]
  by_cases hl : l = j
  · subst hl
    have e1 : (reflBond l a (x, l)).1 = refl l a (bondEnd (x, l)) := by simp [reflBond, bondEnd]
    have e2 : bondEnd (reflBond l a (x, l)) = refl l a x := by
      simp only [reflBond, bondEnd, ite_true, reflBond_end]
    have hf : bondFlip l l = -1 := by simp [bondFlip]
    rw [hf] at hA hφ
    have hA' : A (reflBond l a (x, l)) = -A' (x, l) := by linarith
    have hφ' : φ (reflBond l a (x, l)) = -φ' (x, l) := by linarith
    rw [e1, e2, lift_pairSourceAt_right hW hL g s _ h2 v hu,
      lift_pairSourceAt_right hW hL g s _ h1 v hu, hA', hφ', Real.cos_neg, Real.sin_neg,
      sub_neg_eq_add, ← sub_eq_add_neg]
    congr 1
    push_cast
    simp only [smul_add, smul_smul]
    module
  · have e1 : (reflBond j a (x, l)).1 = refl j a x := by simp [reflBond, hl]
    have e2 : bondEnd (reflBond j a (x, l)) = refl j a (bondEnd (x, l)) := by
      simp only [reflBond, bondEnd, hl, ite_false, refl_add_unitVec_of_ne hl]
    have hf : bondFlip j l = 1 := by simp [bondFlip, hl]
    rw [hf, one_mul] at hA hφ
    rw [e1, e2, lift_pairSourceAt_right hW hL g s _ h2 v hu,
      lift_pairSourceAt_right hW hL g s _ h1 v hu, ← hA, ← hφ]

theorem lift_srcList_right (hW : IsMirrorMap S j a τ W) (hL : Even L) (g : PLetter d L C → ℂ)
    (t' s γ : ℝ) (A φ A' φ' : Bond d L → ℝ) (l : List (Bond d L))
    (hl : ∀ b ∈ l, b.1 ∈ leftHalf j a ∧ bondEnd b ∈ leftHalf j a)
    (hA : ∀ b ∈ l, A' b = bondFlip j b.2 * A (reflBond j a b))
    (hφ : ∀ b ∈ l, φ' b = bondFlip j b.2 * φ (reflBond j a b))
    (v : Finset (Event M (PLetter d L C)) → Op (Mode d L C))
    {u : Finset (Event M (PLetter d L C)) → Op (Mode d L C)} (hu : SepSupp u) :
    act ((l.map (reflBond j a)).map (srcFactor S t' s γ M A φ)).prod
        ((halvesOf hW hL).lift g 1 v u) =
      (halvesOf hW hL).lift g 1 v (act (l.map (srcFactor S t' s γ M A' φ')).prod u) := by
  induction l with
  | nil => simp [act_one]
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := hl b (by simp)
    rw [List.map_cons, List.map_cons, List.prod_cons, act_mul, ih (fun b' hb' => hl b' (by simp [hb']))
      (fun b' hb' => hA b' (by simp [hb'])) (fun b' hb' => hφ b' (by simp [hb'])),
      lift_srcFactor_right hW hL g t' s γ A φ A' φ' h1 h2 (hA b (by simp)) (hφ b (by simp)) v
        (hu.srcList S t' s γ A' φ' l), List.map_cons, List.prod_cons, act_mul]

/-! ### The sources on the cut bonds -/

theorem cut_ends (hL : Even L) (hL4 : 4 ≤ L) {b : Bond d L} (hb : IsCut j a b) :
    leftEnd j a b ∈ leftHalf j a ∧
      ((cutOrient j a b = 1 ∧ b.1 = leftEnd j a b ∧ bondEnd b = refl j a (leftEnd j a b)) ∨
        (cutOrient j a b = -1 ∧ bondEnd b = leftEnd j a b ∧ b.1 = refl j a (leftEnd j a b))) := by
  refine ⟨leftEnd_mem hL hL4 hb, ?_⟩
  obtain ⟨h1, h2⟩ := isCut_cases hL hL4 hb
  have h3 : refl j a b.1 = bondEnd b := by
    rw [refl_eq_add_unitVec hL j a b.1 (h2.imp And.right And.right), bondEnd, h1]
  rcases h2 with ⟨h4, -⟩ | ⟨h4, -⟩
  · left
    unfold cutOrient leftEnd
    rw [ite_eq_left h4, ite_eq_left h4]
    exact ⟨rfl, rfl, h3.symm⟩
  · right
    unfold cutOrient leftEnd
    rw [ite_eq_right h4, ite_eq_right h4]
    exact ⟨rfl, rfl, by rw [← h3, refl_refl]⟩

theorem leftEnd_inj (hL : Even L) (hL4 : 4 ≤ L) {b b' : Bond d L} (hb : IsCut j a b)
    (hb' : IsCut j a b') (h : leftEnd j a b = leftEnd j a b') : b = b' := by
  obtain ⟨h1, h2⟩ := isCut_cases hL hL4 hb
  obtain ⟨h1', h2'⟩ := isCut_cases hL hL4 hb'
  have hne : (a : ZMod L) ≠ a + (L / 2 : ℕ) + 1 := by
    intro e
    have e1 : ((L / 2 + 1 : ℕ) : ZMod L) = 0 := by
      push_cast
      linear_combination -e
    rw [ZMod.natCast_eq_zero_iff] at e1
    have := Nat.le_of_dvd (by omega) e1
    omega
  have hj : ∀ x : Torus d L, (x + unitVec j : Torus d L) j = x j + 1 := fun x => by simp [unitVec]
  unfold leftEnd bondEnd at h
  rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases h2' with ⟨h3', h4'⟩ | ⟨h3', h4'⟩
  · rw [ite_eq_left h3, ite_eq_left h3'] at h
    exact Prod.ext h (h1.trans h1'.symm)
  · rw [ite_eq_left h3, ite_eq_right h3', h1'] at h
    exact absurd (h4.symm.trans ((congrFun h j).trans ((hj _).trans (by rw [h4'])))) hne
  · rw [ite_eq_right h3, ite_eq_left h3', h1] at h
    exact absurd (h4'.symm.trans ((congrFun h j).symm.trans ((hj _).trans (by rw [h4])))) hne
  · rw [ite_eq_right h3, ite_eq_right h3', h1, h1'] at h
    exact Prod.ext (add_right_cancel h) (h1.trans h1'.symm)

theorem lift_srcFactor_cut (hW : IsMirrorMap S j a τ W) (hL : Even L) (hL4 : 4 ≤ L)
    (g : PLetter d L C → ℂ) (t' s γ : ℝ) (A φ : Bond d L → ℝ) {b : Bond d L} (hb : IsCut j a b)
    (v : Finset (Event M (PLetter d L C)) → Op (Mode d L C))
    {u : Finset (Event M (PLetter d L C)) → Op (Mode d L C)} (hu : SepSupp u) :
    act (srcFactor S t' s γ M A φ b) ((halvesOf hW hL).lift g 1 v u) =
      (Real.cos (φ b) : ℂ) • (halvesOf hW hL).lift g 1 v u +
        ((cutOrient j a b * Real.sin (φ b) / srcB S t' s : ℝ) : ℂ) •
          ((halvesOf hW hL).lift g 1
              (act (pairSourceAt S s M (γ - cutOrient j a b * A b) (leftEnd j a b)) v) u +
            (-1 : ℂ) • (halvesOf hW hL).lift g 1 v
              (act (pairSourceAt S s M (γ + cutOrient j a b * A b) (leftEnd j a b)) u)) := by
  obtain ⟨hx, h | h⟩ := cut_ends hL hL4 hb
  · obtain ⟨h1, h2, h3⟩ := h
    rw [act_srcFactor, h1]
    nth_rewrite 1 [h2]
    rw [h3, lift_pairSourceAt_left hW hL g s _ hx, lift_pairSourceAt_right hW hL g s _ hx v hu]
    simp only [one_mul]
  · obtain ⟨h1, h2, h3⟩ := h
    rw [act_srcFactor, h1]
    nth_rewrite 1 [h3]
    rw [h2, lift_pairSourceAt_left hW hL g s _ hx, lift_pairSourceAt_right hW hL g s _ hx v hu]
    simp only [neg_mul, one_mul, sub_neg_eq_add, ← sub_eq_add_neg]
    congr 1
    push_cast
    simp only [smul_add, smul_smul]
    module

end Lift

end MeissnerFlux.Win
