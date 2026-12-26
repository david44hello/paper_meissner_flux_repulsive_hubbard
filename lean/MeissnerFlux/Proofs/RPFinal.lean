-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.HamRP
public import MeissnerFlux.Proofs.CellHerm

/-!
# The inequality `Z(A)² ≤ Z(A^L) Z(A^R)`
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]
variable {S : CellData C} {j : Fin d} {a : ZMod L} {τ : Torus d L → ℤˣ} {W : Op (Mode d L C)}

theorem exists_mirror_data (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) (j : Fin d)
    (a : ZMod L) : ∃ (τ : Torus d L → ℤˣ) (W : Op (Mode d L C)),
      IsMirrorSigns j a τ ∧ IsMirrorMap S j a τ W := by
  obtain ⟨τ, h1, h2, h3⟩ := exists_mirror_signs hL hL4 j a
  obtain ⟨W, hW, hWa⟩ := exists_mirror S j a τ
  exact ⟨τ, W, ⟨h1, h2, h3⟩, ⟨hW, hWa⟩⟩

/-- The modes in a set of cells. -/
def cellModes (C : Type) (P : Set (Torus d L)) : Set (Mode d L C) := {m | m.cell ∈ P}

theorem IsMirrorMap.mirror_mem (hW : IsMirrorMap S j a τ W) (hL : Even L) {A : Op (Mode d L C)}
    (hA : A ∈ modeAlg (cellModes C (leftHalf j a))) :
    mirror W A ∈ modeAlg (cellModes C (leftHalf j a))ᶜ := by
  have hmem : ∀ m : Mode d L C, m ∈ cellModes C (leftHalf j a) →
      reflMode j a m ∈ (cellModes C (leftHalf j a))ᶜ := by
    intro m hm h
    exact (refl_mem_leftHalf_iff hL j a m.cell).1 h hm
  unfold modeAlg at hA
  induction hA using Algebra.adjoin_induction with
  | mem Y hY =>
    obtain ⟨m, hm, rfl | rfl⟩ := hY
    · rw [hW.ann_eq]
      exact Subalgebra.smul_mem _ (cre_mem_modeAlg (hmem m hm)) _
    · rw [hW.cre_eq]
      exact Subalgebra.smul_mem _ (ann_mem_modeAlg (hmem m hm)) _
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, Mir.smul, Mir.one hW.unitary]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _
  | add X Y _ _ hX hY =>
    rw [Mir.add]
    exact Subalgebra.add_mem _ hX hY
  | mul X Y _ _ hX hY =>
    rw [Mir.mul hW.unitary]
    exact Subalgebra.mul_mem _ hX hY

theorem list_prod_diagonal {M : Type*} [Fintype M] [LinearOrder M] {α : Type*}
    (g : α → Finset M → ℂ) (l : List α) :
    (l.map fun m => (Matrix.diagonal (g m) : Op M)).prod =
      Matrix.diagonal fun s => (l.map fun m => g m s).prod := by
  induction l with
  | nil => simp
  | cons b l ih => rw [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]; simp

theorem parity_eq_prod (M : Type*) [Fintype M] [LinearOrder M] :
    parity M = ((Finset.univ : Finset M).toList.map
      fun m => (1 : Op M) - (2 : ℂ) • (cre m * ann m)).prod := by
  simp only [number_eq_diagonal]
  rw [list_prod_diagonal]
  unfold parity
  congr 1
  funext s
  rw [Finset.prod_map_toList, Finset.prod_ite]
  simp

theorem even_card_mode : Even (Fintype.card (Mode d L C)) := by
  rw [Fintype.card_congr (Mode.equivProd d L C), Fintype.card_prod, Fintype.card_prod]
  have : Fintype.card Spin = 2 := rfl
  rw [this]
  exact ((even_two).mul_left _).mul_left _

theorem IsMirrorMap.mirror_parity (hW : IsMirrorMap S j a τ W) :
    mirror W (parity (Mode d L C)) = parity (Mode d L C) := by
  have hone : ∀ m : Mode d L C, mirror W ((1 : Op (Mode d L C)) - (2 : ℂ) • (cre m * ann m)) =
      Matrix.diagonal fun s => -(if reflMode j a m ∈ s then (-1 : ℂ) else 1) := by
    intro m
    have h1 : mirror W (cre m * ann m) = ann (reflMode j a m) * cre (reflMode j a m) := by
      rw [Mir.mul hW.unitary, hW.cre_eq, hW.ann_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [neg_mul, mirrorCoeff_sq, neg_neg, one_smul]
    have h2 := (isCar_ann (M := Mode d L C)).mixed (reflMode j a m) (reflMode j a m)
    rw [ite_eq_left rfl] at h2
    have h3 := number_eq_diagonal (reflMode j a m)
    have h4 : (Matrix.diagonal fun s : Finset (Mode d L C) =>
        -(if reflMode j a m ∈ s then (-1 : ℂ) else 1)) =
        -(Matrix.diagonal fun s : Finset (Mode d L C) =>
          (if reflMode j a m ∈ s then (-1 : ℂ) else 1)) := by
      rw [Matrix.diagonal_neg]
    rw [h4, ← h3, sub_eq_add_neg, ← neg_smul, Mir.add, Mir.one hW.unitary, Mir.smul, h1]
    have h5 : ann (reflMode j a m) * cre (reflMode j a m) =
        1 - cre (reflMode j a m) * ann (reflMode j a m) := eq_sub_of_add_eq h2
    rw [h5]
    have h6 : starRingEnd ℂ (-2 : ℂ) = -2 := by
      rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
    rw [h6]
    module
  rw [parity_eq_prod, Mir.list_prod hW.unitary, List.map_map]
  have hfun : (mirror W ∘ fun m : Mode d L C => (1 : Op (Mode d L C)) - (2 : ℂ) •
      (cre m * ann m)) = fun m => Matrix.diagonal fun s =>
        -(if reflMode j a m ∈ s then (-1 : ℂ) else 1) := funext hone
  rw [hfun]
  simp only [number_eq_diagonal]
  rw [list_prod_diagonal, list_prod_diagonal]
  congr 1
  funext s
  rw [Finset.prod_map_toList, Finset.prod_map_toList, Finset.prod_neg]
  have hc : (-1 : ℂ) ^ (Finset.univ : Finset (Mode d L C)).card = 1 := by
    rw [Finset.card_univ]
    exact Even.neg_one_pow even_card_mode
  rw [hc, one_mul]
  exact Fintype.prod_equiv ⟨reflMode j a, reflMode j a, reflMode_reflMode j a,
    reflMode_reflMode j a⟩ _ _ fun m => rfl

/-! ### The two halves are even operators of their cells -/

theorem isOddOp_cellLetter (S : CellData C) (x : Torus d L) (l : Letter C) :
    IsOddOp (cellLetter S x l) := by
  unfold cellLetter
  split_ifs
  · exact isOddOp_cre _
  · exact isOddOp_ann _
  · exact (isOddOp_ann _).smul _
  · exact (isOddOp_cre _).smul _

theorem isEvenOp_cellHam (S : CellData C) (x : Torus d L) : IsEvenOp (cellHam S x) := by
  unfold cellHam CellPoly.eval
  refine IsEvenOp.sum _ _ fun w hw => IsEvenOp.real_smul _ ?_
  unfold IsEvenOp
  rw [parity_conj_list _ fun X hX => ?_]
  · have hb := S.ham_balanced w hw
    have hlen : w.length = 2 * w.countP fun l => l.2.2 := by
      have := List.length_eq_countP_add_countP (fun l : Letter C => l.2.2) (l := w)
      simp only [Bool.not_eq_true, Bool.decide_eq_false] at this
      omega
    rw [List.length_map, hlen, pow_mul]
    simp
  · obtain ⟨l, _, rfl⟩ := List.mem_map.1 hX
    exact isOddOp_cellLetter S x l

theorem isEvenOp_pairField (S : CellData C) (x : Torus d L) : IsEvenOp (pairField S x) := by
  unfold pairField
  refine IsEvenOp.smul _ (IsEvenOp.sum _ _ fun i _ => IsEvenOp.sum _ _ fun k _ =>
    IsEvenOp.smul _ ?_)
  have h : IsEvenOp (c x i Spin.up * c x k Spin.down : Op (Mode d L C)) :=
    (isOddOp_ann _).mul (isOddOp_ann _)
  exact h.add h.adjoint

theorem isEvenOp_hop (S : CellData C) (x : Torus d L) (l : Fin d) (A : ℝ) :
    IsEvenOp (hop S x l A) := by
  unfold hop
  refine IsEvenOp.smul _ (IsEvenOp.sum _ _ fun i _ => IsEvenOp.smul _
    (IsEvenOp.sum _ _ fun σ _ => IsEvenOp.add ?_ ?_))
  · exact ((isOddOp_cre _).mul (isOddOp_ann _)).smul _
  · exact ((isOddOp_cre _).mul (isOddOp_ann _)).smul _

theorem isEvenOp_halfHam (S : CellData C) (t' h : ℝ) (P : Set (Torus d L)) (A : Bond d L → ℝ) :
    IsEvenOp (halfHam S t' h P A) := by
  unfold halfHam siteTerm
  refine IsEvenOp.add (IsEvenOp.sum _ _ fun x _ => ?_)
    (IsEvenOp.smul _ (IsEvenOp.sum _ _ fun b _ => isEvenOp_hop S _ _ _))
  rw [sub_eq_add_neg, ← neg_smul]
  exact (isEvenOp_cellHam S x).add ((isEvenOp_pairField S x).smul _)

theorem cellLetter_mem (S : CellData C) {P : Set (Torus d L)} {x : Torus d L} (hx : x ∈ P)
    (l : Letter C) : cellLetter S x l ∈ modeAlg (cellModes C P) := by
  have h : ∀ i σ, (⟨x, i, σ⟩ : Mode d L C) ∈ cellModes C P := fun _ _ => hx
  unfold cellLetter
  split_ifs
  · exact cre_mem_modeAlg (h _ _)
  · exact ann_mem_modeAlg (h _ _)
  · exact Subalgebra.smul_mem _ (ann_mem_modeAlg (h _ _)) _
  · exact Subalgebra.smul_mem _ (cre_mem_modeAlg (h _ _)) _

theorem halfHam_mem (S : CellData C) (t' h : ℝ) (P : Set (Torus d L)) (A : Bond d L → ℝ) :
    halfHam S t' h P A ∈ modeAlg (cellModes C P) := by
  classical
  unfold halfHam siteTerm
  refine Subalgebra.add_mem _ (Subalgebra.sum_mem _ fun x hx => ?_)
    (Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun b hb => ?_) _)
  · have hxP : x ∈ P := (Finset.mem_filter.1 hx).2
    have hm : ∀ i σ, (⟨x, i, σ⟩ : Mode d L C) ∈ cellModes C P := fun _ _ => hxP
    refine Subalgebra.sub_mem _ ?_ (Subalgebra.smul_mem _ ?_ _)
    · unfold cellHam CellPoly.eval
      refine Subalgebra.sum_mem _ fun w _ => ?_
      dsimp only
      rw [real_smul_op]
      refine Subalgebra.smul_mem _ (Subalgebra.list_prod_mem _ fun X hX => ?_) _
      obtain ⟨l, _, rfl⟩ := List.mem_map.1 hX
      exact cellLetter_mem S hxP l
    · unfold pairField
      refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _
        fun k _ => Subalgebra.smul_mem _ (Subalgebra.add_mem _ ?_ ?_) _) _
      · exact Subalgebra.mul_mem _ (ann_mem_modeAlg (hm _ _)) (ann_mem_modeAlg (hm _ _))
      · rw [Matrix.conjTranspose_mul]
        exact Subalgebra.mul_mem _ (cre_mem_modeAlg (hm _ _)) (cre_mem_modeAlg (hm _ _))
  · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hb).2
    have hm1 : ∀ i σ, (⟨b.1, i, σ⟩ : Mode d L C) ∈ cellModes C P := fun _ _ => h1
    have hm2 : ∀ i σ, (⟨b.1 + unitVec b.2, i, σ⟩ : Mode d L C) ∈ cellModes C P := fun _ _ => h2
    unfold hop
    refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _
      (Subalgebra.sum_mem _ fun σ _ => Subalgebra.add_mem _ (Subalgebra.smul_mem _ ?_ _)
        (Subalgebra.smul_mem _ ?_ _)) _) _
    · exact Subalgebra.mul_mem _ (cre_mem_modeAlg (hm1 _ _)) (ann_mem_modeAlg (hm2 _ _))
    · exact Subalgebra.mul_mem _ (cre_mem_modeAlg (hm2 _ _)) (ann_mem_modeAlg (hm1 _ _))

/-! ### The inequality -/

/-- The partition function for a vector potential on all bonds. -/
noncomputable def partitionGen (S : CellData C) (β t' h : ℝ) (A : Bond d L → ℝ) : ℝ :=
  (NormedSpace.exp ((-β : ℂ) • hamGen S t' h A)).trace.re

theorem halfHam_congr (S : CellData C) (t' h : ℝ) (P : Set (Torus d L)) {A A' : Bond d L → ℝ}
    (hA : ∀ b : Bond d L, b.1 ∈ P → bondEnd b ∈ P → A b = A' b) :
    halfHam S t' h P A = halfHam S t' h P A' := by
  classical
  unfold halfHam
  congr 2
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hb).2
  rw [hA b h1 h2]

theorem foldL_left (j : Fin d) (a : ZMod L) (A : Bond d L → ℝ) {b : Bond d L}
    (h1 : b.1 ∈ leftHalf j a) (h2 : bondEnd b ∈ leftHalf j a) : foldL j a A b = A b := by
  simp [foldL, h1, h2]

theorem foldR_right (j : Fin d) (a : ZMod L) (A : Bond d L → ℝ) {b : Bond d L}
    (h1 : b.1 ∉ leftHalf j a) (h2 : bondEnd b ∉ leftHalf j a) : foldR j a A b = A b := by
  simp [foldR, h1, h2]

theorem foldL_cut (j : Fin d) (a : ZMod L) (A : Bond d L → ℝ) {b : Bond d L}
    (h : IsCut j a b) : foldL j a A b = 0 := by
  unfold foldL
  rw [ite_eq_right h.1, ite_eq_right h.2]

theorem foldR_cut (j : Fin d) (a : ZMod L) (A : Bond d L → ℝ) {b : Bond d L}
    (h : IsCut j a b) : foldR j a A b = 0 := by
  unfold foldR
  rw [ite_eq_right h.2, ite_eq_right h.1]

/-- The inequality (CS) of the paper without sources: the potential may be replaced by its
reflections at the planes perpendicular to `e_j` at `x_j = a`. -/
theorem partitionGen_sq_le (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) (β t' h : ℝ)
    (j : Fin d) (a : ZMod L) (A : Bond d L → ℝ) :
    partitionGen S β t' h A ^ 2 ≤
      partitionGen S β t' h (foldL j a A) * partitionGen S β t' h (foldR j a A) := by
  classical
  obtain ⟨τ, W, hτ, hW⟩ := exists_mirror_data S hL hL4 j a
  set P := leftHalf j a with hP
  have hcompl : (cellModes C P)ᶜ = cellModes C Pᶜ := rfl
  have key := reflection_bound (S := cellModes C P) hW.unitary (fun A hA => hW.mirror_mem hL hA)
    hW.mirror_parity (X := (-β : ℂ) • halfHam S t' h P A)
    (Y := (-β : ℂ) • halfHam S t' h P (foldR j a A))
    (Subalgebra.smul_mem _ (halfHam_mem S t' h P A) _) ((isEvenOp_halfHam S t' h P A).smul _)
    (Subalgebra.smul_mem _ (halfHam_mem S t' h P _) _) ((isEvenOp_halfHam S t' h P _).smul _)
    (β * t') (cutOp (C := C) j a)
    (fun r => by
      have hm : (⟨leftEnd j a r.1.1, r.2.1, r.2.2.1⟩ : Mode d L C) ∈ cellModes C P :=
        leftEnd_mem hL hL4 r.1.2
      unfold cutOp
      split_ifs
      · exact cre_mem_modeAlg hm
      · exact ann_mem_modeAlg hm)
    (fun r => by
      unfold cutOp
      split_ifs
      · exact isOddOp_cre _
      · exact isOddOp_ann _)
    (cutPhase j a A)
  have hreal : starRingEnd ℂ (-β : ℂ) = -β := by simp
  have hmX : mirror W ((-β : ℂ) • halfHam S t' h P A) =
      (-β : ℂ) • halfHam S t' h Pᶜ (foldL j a A) := by
    rw [Mir.smul, hreal, hW.halfHam_eq hτ hL hL4 t' h A (foldL j a A) fun b h1 h2 => ?_]
    have h3 := (reflBond_notMem_iff hL j a b).2 ⟨h1, h2⟩
    unfold foldL
    rw [ite_eq_right (fun h4 => h3.1 h4.1), ite_eq_left h3, reflBond_reflBond, reflBond_snd]
  have hmY : mirror W ((-β : ℂ) • halfHam S t' h P (foldR j a A)) =
      (-β : ℂ) • halfHam S t' h Pᶜ A := by
    rw [Mir.smul, hreal, hW.halfHam_eq hτ hL hL4 t' h (foldR j a A) A fun b h1 h2 => ?_]
    unfold foldR
    rw [ite_eq_right (fun h4 => h4.1 h1), ite_eq_left ⟨h1, h2⟩, bondFlip_sq]
  have hcut : ∀ A' : Bond d L → ℝ, (∀ b, IsCut j a b → A' b = 0) →
      cutTerm W (β * t') (cutOp (C := C) j a) 0 =
        (-β : ℂ) • ((t' : ℂ) • ∑ b ∈ Finset.univ.filter (IsCut j a), hop S b.1 b.2 (A' b)) := by
    intro A' hA'
    rw [hW.cut_sum hτ hL hL4 β t' A']
    congr 1
    funext r
    simp [cutPhase, hA' r.1.1 r.1.2]
  have e0 : (-β : ℂ) • halfHam S t' h P A + mirror W ((-β : ℂ) • halfHam S t' h P (foldR j a A)) +
      cutTerm W (β * t') (cutOp (C := C) j a) (cutPhase j a A) = (-β : ℂ) • hamGen S t' h A := by
    rw [hmY, ← hW.cut_sum hτ hL hL4, hamGen_eq_halves S t' h j a A, smul_add, smul_add]
  have e1 : (-β : ℂ) • halfHam S t' h P A + mirror W ((-β : ℂ) • halfHam S t' h P A) +
      cutTerm W (β * t') (cutOp (C := C) j a) 0 = (-β : ℂ) • hamGen S t' h (foldL j a A) := by
    rw [hmX, hcut (foldL j a A) fun b hb => foldL_cut j a A hb,
      hamGen_eq_halves S t' h j a (foldL j a A), smul_add, smul_add,
      halfHam_congr S t' h (leftHalf j a) (A := foldL j a A) (A' := A)
        fun b h1 h2 => foldL_left j a A h1 h2]
  have e2 : (-β : ℂ) • halfHam S t' h P (foldR j a A) +
      mirror W ((-β : ℂ) • halfHam S t' h P (foldR j a A)) +
      cutTerm W (β * t') (cutOp (C := C) j a) 0 = (-β : ℂ) • hamGen S t' h (foldR j a A) := by
    rw [hmY, hcut (foldR j a A) fun b hb => foldR_cut j a A hb,
      hamGen_eq_halves S t' h j a (foldR j a A), smul_add, smul_add,
      halfHam_congr S t' h (leftHalf j a)ᶜ (A := foldR j a A) (A' := A)
        fun b h1 h2 => foldR_right j a A h1 h2]
  rw [e0, e1, e2] at key
  unfold partitionGen
  refine le_trans ?_ key
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

/-! ### Positivity -/

theorem trace_exp_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {X : Matrix n n ℂ}
    (hX : X.IsHermitian) : 0 < (NormedSpace.exp X).trace.re := by
  have h2 : NormedSpace.exp X =
      (NormedSpace.exp ((1 / 2 : ℝ) • X))ᴴ * NormedSpace.exp ((1 / 2 : ℝ) • X) := by
    have hh : ((1 / 2 : ℝ) • X).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, hX.eq]
      simp
    rw [hh.exp.eq, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num
  set B := NormedSpace.exp ((1 / 2 : ℝ) • X) with hB
  have hne : B ≠ 0 := (Matrix.isUnit_exp _).ne_zero
  have hsum : (Bᴴ * B).trace.re = ∑ i, ∑ k, ‖B k i‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h2, hsum]
  obtain ⟨k, i, hki⟩ : ∃ k i, B k i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (Matrix.ext hcon)
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨k, Finset.mem_univ k, ?_⟩⟩
  exact pow_pos (norm_pos_iff.2 hki) 2

theorem hop_isHermitian (S : CellData C) (x : Torus d L) (l : Fin d) (A : ℝ) :
    (hop S x l A).IsHermitian := by
  have hreal : ∀ u : ℤˣ, star ((u : ℤ) : ℂ) = ((u : ℤ) : ℂ) := fun u => conj_unit u
  have e1 : star (Complex.exp (Complex.I * A)) = Complex.exp (-(Complex.I * A)) := conj_exp_I A
  have e2 : star (Complex.exp (-(Complex.I * A))) = Complex.exp (Complex.I * A) :=
    conj_exp_neg_I A
  have hcc : ∀ m : Mode d L C, (cre m)ᴴ = ann m := fun m => Matrix.conjTranspose_conjTranspose _
  have hca : ∀ m : Mode d L C, (ann m)ᴴ = cre m := fun m => rfl
  unfold Matrix.IsHermitian hop
  rw [Matrix.conjTranspose_smul, hreal, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_smul, hreal, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, e1, e2,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hcc, hcc, hca, hca, add_comm]

theorem pairField_isHermitian (S : CellData C) (x : Torus d L) :
    (pairField S x).IsHermitian := by
  have hreal : ∀ u : ℤˣ, star ((u : ℤ) : ℂ) = ((u : ℤ) : ℂ) := fun u => conj_unit u
  have hreal' : ∀ r : ℝ, star (r : ℂ) = r := fun r => Complex.conj_ofReal r
  unfold Matrix.IsHermitian pairField
  rw [Matrix.conjTranspose_smul, hreal, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_smul, hreal', Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm]

theorem IsHermitian.real_smul_complex {n : Type*} {X : Matrix n n ℂ} (hX : X.IsHermitian)
    (r : ℝ) : ((r : ℂ) • X).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hX.eq]
  congr 1
  exact Complex.conj_ofReal r

theorem isHermitian_finset_sum {n ι : Type*} (s : Finset ι) (g : ι → Matrix n n ℂ)
    (h : ∀ i ∈ s, (g i).IsHermitian) : (∑ i ∈ s, g i).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi

theorem hamGen_isHermitian (S : CellData C) (t' h : ℝ) (A : Bond d L → ℝ) :
    (hamGen S t' h A).IsHermitian := by
  unfold hamGen siteTerm
  refine Matrix.IsHermitian.add (isHermitian_finset_sum _ _ fun x _ => ?_)
    (IsHermitian.real_smul_complex (isHermitian_finset_sum _ _ fun b _ =>
      hop_isHermitian S _ _ _) t')
  exact (cellHam_isHermitian S x).sub (IsHermitian.real_smul_complex (pairField_isHermitian S x) h)

theorem partitionGen_pos (S : CellData C) (β t' h : ℝ) (A : Bond d L → ℝ) :
    0 < partitionGen S β t' h A := by
  unfold partitionGen
  apply trace_exp_pos
  have := IsHermitian.real_smul_complex (hamGen_isHermitian S t' h A) (-β)
  simpa using this

end MeissnerFlux
