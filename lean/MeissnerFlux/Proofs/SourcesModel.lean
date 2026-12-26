-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SourcesQuasi

/-!
# The evolution of one electron operator, with constants that do not depend on the torus
-/

@[expose] public section

namespace MeissnerFlux.Src

open scoped Matrix Matrix.Norms.L2Operator Topology

/-! ### Norms of the terms of the Hamiltonian -/

section Norms

variable {M : Type*} [Fintype M] [LinearOrder M]

theorem norm_cre_mul_ann_le (m : M) : ‖(cre m * ann m : Op M)‖ ≤ 1 := by
  have key := number_eq_diagonal m
  have h1 : (cre m * ann m : Op M) = (1 / 2 : ℂ) • ((1 : Op M) -
      Matrix.diagonal fun s => if m ∈ s then (-1 : ℂ) else 1) := by
    rw [← key]
    module
  have h2 : ‖(Matrix.diagonal fun s : Finset M => if m ∈ s then (-1 : ℂ) else 1)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => ?_
    split_ifs <;> simp
  rw [h1, norm_smul]
  have h3 := norm_sub_le (1 : Op M) (Matrix.diagonal fun s => if m ∈ s then (-1 : ℂ) else 1)
  rw [norm_one] at h3
  have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h4]
  linarith

theorem norm_ann_le (m : M) : ‖(ann m : Op M)‖ ≤ 1 := by
  have h := norm_cre_mul_ann_le m
  have h2 : ‖(cre m * ann m : Op M)‖ = ‖(ann m : Op M)‖ * ‖(ann m : Op M)‖ :=
    Matrix.l2_opNorm_conjTranspose_mul_self _
  rw [h2] at h
  nlinarith [norm_nonneg (ann m : Op M)]

theorem norm_cre_le (m : M) : ‖(cre m : Op M)‖ ≤ 1 := by
  rw [cre, Matrix.l2_opNorm_conjTranspose]
  exact norm_ann_le m

theorem norm_mul_le_one {X Y : Op M} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) : ‖X * Y‖ ≤ 1 :=
  (norm_mul_le X Y).trans (mul_le_one₀ hX (norm_nonneg _) hY)

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

omit [NeZero d] in
theorem norm_letterOp_le (l : PLetter d L C) : ‖letterOp l‖ ≤ 1 := by
  unfold letterOp
  split_ifs
  · exact norm_cre_le _
  · exact norm_ann_le _

theorem fSum_nonneg (S : CellData C) : 0 ≤ fSum S :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [NeZero d] in
theorem norm_unit_smul (u : ℤˣ) (X : Op M) : ‖((u : ℤ) : ℂ) • X‖ = ‖X‖ := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

omit [NeZero d] in
theorem norm_pairField_le (S : CellData C) (x : Torus d L) : ‖pairField S x‖ ≤ 2 * fSum S := by
  unfold pairField fSum
  rw [norm_unit_smul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 : ‖(c x i Spin.up * c x k Spin.down : Op (Mode d L C))‖ ≤ 1 :=
    norm_mul_le_one (norm_ann_le _) (norm_ann_le _)
  refine (norm_add_le _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  linarith

theorem norm_hop_le (S : CellData C) (x : Torus d L) (j : Fin d) (A : ℝ) :
    ‖hop S x j A‖ ≤ 4 * Fintype.card C := by
  unfold hop
  rw [norm_unit_smul]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i : C, ‖((S.kappa i : ℤ) : ℂ) • ∑ σ : Spin,
      (Complex.exp (Complex.I * A) • (cd x i σ * c (x + unitVec j) i σ) +
        Complex.exp (-(Complex.I * A)) • (cd (x + unitVec j) i σ * c x i σ))‖ ≤ 4 := by
    intro i
    rw [norm_unit_smul, spin_sum]
    have h1 : ‖Complex.exp (Complex.I * A)‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I A
    have h2 : ‖Complex.exp (-(Complex.I * A))‖ = 1 := by
      have := Complex.norm_exp_ofReal_mul_I (-A)
      rw [← this]
      congr 2
      push_cast
      ring
    have h3 : ∀ σ : Spin, ‖Complex.exp (Complex.I * A) • (cd x i σ * c (x + unitVec j) i σ) +
        Complex.exp (-(Complex.I * A)) • (cd (x + unitVec j) i σ * c x i σ)‖ ≤ 2 := by
      intro σ
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, h1, h2]
      have h4 : ‖(cd x i σ * c (x + unitVec j) i σ : Op (Mode d L C))‖ ≤ 1 :=
        norm_mul_le_one (norm_cre_le _) (norm_ann_le _)
      have h5 : ‖(cd (x + unitVec j) i σ * c x i σ : Op (Mode d L C))‖ ≤ 1 :=
        norm_mul_le_one (norm_cre_le _) (norm_ann_le _)
      linarith
    refine (norm_add_le _ _).trans ?_
    linarith [h3 Spin.up, h3 Spin.down]
  refine (Finset.sum_le_card_nsmul _ _ 4 fun i _ => hterm i).trans ?_
  simp [mul_comm]

theorem norm_cellNum_le : ‖cellNum C‖ ≤ 2 * Fintype.card C := by
  unfold cellNum
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun m _ =>
    norm_cre_mul_ann_le m).trans ?_)
  have h : Fintype.card (Mode 0 1 C) = Fintype.card C * 2 := by
    rw [Fintype.card_congr (Mode.equivProd 0 1 C)]
    simp only [Fintype.card_prod, Fintype.card_unique, one_mul]
    rfl
  rw [Finset.card_univ, h]
  simp [mul_comm]

theorem cellMatrix_shift (S : CellData C) (μ : ℝ) :
    cellMatrix (S.shift μ) = cellMatrix S + (-μ : ℂ) • (cellNum C - (Fintype.card C : ℂ) • 1) := by
  unfold cellMatrix CellData.shift
  rw [cellPoly_eval_add, shiftPoly_eval]

theorem norm_shift_term_le (μ : ℝ) :
    ‖(-μ : ℂ) • (cellNum C - (Fintype.card C : ℂ) • (1 : CellOp C))‖ ≤
      |μ| * (3 * Fintype.card C) := by
  rw [norm_smul]
  have h1 : ‖(-μ : ℂ)‖ = |μ| := by simp
  have h2 : ‖(Fintype.card C : ℂ) • (1 : CellOp C)‖ = Fintype.card C := by
    rw [norm_smul, norm_one]
    simp
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [h2]
  linarith [norm_cellNum_le (C := C)]

/-! ### The terms of the Hamiltonian -/

/-- The terms of the Hamiltonian. -/
noncomputable def hterm (S : CellData C) (t' h : ℝ) (A : Bond d L → ℝ) :
    Torus d L ⊕ Bond d L → Op (Mode d L C)
  | Sum.inl x => siteTerm S h x
  | Sum.inr b => (t' : ℂ) • hop S b.1 b.2 (A b)

theorem hamGen_eq_sum (S : CellData C) (t' h : ℝ) (A : Bond d L → ℝ) :
    hamGen S t' h A = ∑ i, hterm S t' h A i := by
  rw [Fintype.sum_sum_type, hamGen, Finset.smul_sum]
  rfl

/-- The terms of the Hamiltonian without the Hamiltonians of the cells at `μ = 0`. -/
noncomputable def vterm (S : CellData C) (t' h μ : ℝ) (A : Bond d L → ℝ) :
    Torus d L ⊕ Bond d L → Op (Mode d L C)
  | Sum.inl x => siteTerm (S.shift μ) h x - cellHam S x
  | Sum.inr b => (t' : ℂ) • hop (S.shift μ) b.1 b.2 (A b)

theorem sum_vterm (S : CellData C) (t' h μ : ℝ) (A : Bond d L → ℝ) :
    ∑ i, vterm S t' h μ A i = hamGen (S.shift μ) t' h A - ∑ x, cellHam S x := by
  rw [Fintype.sum_sum_type, hamGen, Finset.smul_sum]
  simp only [vterm, Finset.sum_sub_distrib]
  abel

theorem singleton_coe (x : Torus d L) :
    ((zsupp (Sum.inl x : Torus d L ⊕ Bond d L) : Finset (Torus d L)) : Set (Torus d L)) = {x} := by
  simp [zsupp]

theorem cellHam_mem (S : CellData C) (x : Torus d L) :
    cellHam S x ∈ modeAlg (cellModes C {x}) := by
  rw [cellHam_eq_cellMap]
  exact cellMap_mem S x _

theorem siteTerm_mem (S : CellData C) (h : ℝ) (x : Torus d L) :
    siteTerm S h x ∈ modeAlg (cellModes C {x}) := by
  unfold siteTerm
  refine sub_mem (cellHam_mem S x) (Subalgebra.smul_mem _ ?_ _)
  rw [pairField_eq_cellMap]
  exact Subalgebra.smul_mem _ (cellMap_mem S x _) _

theorem hop_mem (S : CellData C) (b : Bond d L) (A : ℝ) :
    hop S b.1 b.2 A ∈ modeAlg (cellModes C
      ((zsupp (Sum.inr b : Torus d L ⊕ Bond d L) : Finset (Torus d L)) : Set (Torus d L))) := by
  have hm1 : ∀ i σ, (⟨b.1, i, σ⟩ : Mode d L C) ∈ cellModes C
      ((zsupp (Sum.inr b : Torus d L ⊕ Bond d L) : Finset (Torus d L)) : Set (Torus d L)) := by
    intro i σ
    simp [cellModes, zsupp]
  have hm2 : ∀ i σ, (⟨b.1 + unitVec b.2, i, σ⟩ : Mode d L C) ∈ cellModes C
      ((zsupp (Sum.inr b : Torus d L ⊕ Bond d L) : Finset (Torus d L)) : Set (Torus d L)) := by
    intro i σ
    simp [cellModes, zsupp, bondEnd]
  unfold hop
  refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _
    (Subalgebra.sum_mem _ fun σ _ => Subalgebra.add_mem _ (Subalgebra.smul_mem _ ?_ _)
      (Subalgebra.smul_mem _ ?_ _)) _) _
  · exact Subalgebra.mul_mem _ (cre_mem_modeAlg (hm1 _ _)) (ann_mem_modeAlg (hm2 _ _))
  · exact Subalgebra.mul_mem _ (cre_mem_modeAlg (hm2 _ _)) (ann_mem_modeAlg (hm1 _ _))

theorem isEvenOp_siteTerm (S : CellData C) (h : ℝ) (x : Torus d L) :
    IsEvenOp (siteTerm S h x) := by
  unfold siteTerm
  rw [sub_eq_add_neg, ← neg_smul]
  exact (isEvenOp_cellHam S x).add ((isEvenOp_pairField S x).smul _)

theorem norm_siteTerm_sub_le (S : CellData C) {h : ℝ} (hh : 0 ≤ h) (μ : ℝ) (x : Torus d L) :
    ‖siteTerm (S.shift μ) h x - cellHam S x‖ ≤ |μ| * (3 * Fintype.card C) + h * (2 * fSum S) := by
  have h1 : siteTerm (S.shift μ) h x - cellHam S x =
      cellMap S x ((-μ : ℂ) • (cellNum C - (Fintype.card C : ℂ) • 1)) -
        (h : ℂ) • pairField (S.shift μ) x := by
    unfold siteTerm
    rw [cellHam_eq_cellMap, cellHam_eq_cellMap, cellMatrix_shift,
      cellMap_congr (S := S.shift μ) (S' := S) rfl x, map_add]
    abel
  rw [h1]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_cellMap]
    exact norm_shift_term_le μ
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left (norm_pairField_le _ x) hh

theorem isLocal_vterm (S : CellData C) {t' h μ : ℝ} (ht' : 0 ≤ t') (hh : 0 ≤ h)
    (A : Bond d L → ℝ) :
    IsLocal ((4 * Fintype.card C + 3 * Fintype.card C + 2 * fSum S) * (t' + |μ| + h))
      (vterm S t' h μ A) := by
  have hF := fSum_nonneg S
  have hc : (0 : ℝ) ≤ Fintype.card C := Nat.cast_nonneg _
  have hμ := abs_nonneg μ
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rcases i with x | b
    · have := (isEvenOp_siteTerm (S.shift μ) h x).add ((isEvenOp_cellHam S x).smul (-1))
      rwa [neg_one_smul, ← sub_eq_add_neg] at this
    · exact (isEvenOp_hop _ _ _ _).smul _
  · rcases i with x | b
    · rw [singleton_coe]
      exact sub_mem (siteTerm_mem _ h x) (cellHam_mem S x)
    · exact Subalgebra.smul_mem _ (hop_mem _ b _) _
  · rcases i with x | b
    · refine (norm_siteTerm_sub_le S hh μ x).trans ?_
      nlinarith [mul_nonneg hc ht', mul_nonneg hc hμ, mul_nonneg hc hh, mul_nonneg hF ht',
        mul_nonneg hF hμ, mul_nonneg hF hh]
    · change ‖(t' : ℂ) • hop (S.shift μ) b.1 b.2 (A b)‖ ≤ _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht']
      have h1 := mul_le_mul_of_nonneg_left (norm_hop_le (S.shift μ) b.1 b.2 (A b)) ht'
      nlinarith [mul_nonneg hc ht', mul_nonneg hc hμ, mul_nonneg hc hh, mul_nonneg hF ht',
        mul_nonneg hF hμ, mul_nonneg hF hh]

theorem norm_cellHam (S : CellData C) (x : Torus d L) : ‖cellHam S x‖ = cellNorm S := by
  rw [cellHam_eq_cellMap, norm_cellMap]
  rfl

theorem isLocal_hterm (S : CellData C) {t' h μ R₀ : ℝ} (hR : cellNorm S ≤ R₀) (ht' : 0 ≤ t')
    (ht1 : t' ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hμ : |μ| ≤ 1) (A : Bond d L → ℝ) :
    IsLocal (R₀ + (4 * Fintype.card C + 3 * Fintype.card C + 2 * fSum S) * 3)
      (hterm (S.shift μ) t' h A) := by
  have hF := fSum_nonneg S
  have hc : (0 : ℝ) ≤ Fintype.card C := Nat.cast_nonneg _
  have hR0 : 0 ≤ R₀ := (norm_nonneg _).trans hR
  have hV := isLocal_vterm (μ := μ) S ht' hh A
  have hle : (4 * Fintype.card C + 3 * Fintype.card C + 2 * fSum S) * (t' + |μ| + h) ≤
      (4 * Fintype.card C + 3 * Fintype.card C + 2 * fSum S) * 3 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rcases i with x | b
    · exact isEvenOp_siteTerm _ _ _
    · exact hV.even (Sum.inr b)
  · rcases i with x | b
    · rw [singleton_coe]
      exact siteTerm_mem _ h x
    · exact hV.mem (Sum.inr b)
  · rcases i with x | b
    · have h1 : hterm (S.shift μ) t' h A (Sum.inl x) =
          cellHam S x + vterm S t' h μ A (Sum.inl x) := by simp [hterm, vterm]
      rw [h1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ((hV.norm_le (Sum.inl x)).trans hle))
      rw [norm_cellHam]
      exact hR
    · exact ((hV.norm_le (Sum.inr b)).trans hle).trans (by linarith)

end Norms

/-! ### The evolution of a letter -/

section Letters

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- The cell of a letter. -/
def lcell (l : PLetter d L C) : Torus d L := (ofLex l).1.cell

omit [NeZero d] [NeZero L] in
theorem cluster_singleton (x : Torus d L) : Cluster x {x} := by
  refine ⟨Finset.mem_singleton_self x, fun y hy => ?_⟩
  rw [Finset.mem_singleton.1 hy, tdist_self]
  simp

omit [NeZero d] in
theorem letterOp_mem (l : PLetter d L C) : letterOp l ∈ modeAlg (cellModes C {lcell l}) := by
  have h : (ofLex l).1 ∈ cellModes C {lcell l} := rfl
  unfold letterOp
  split_ifs
  · exact cre_mem_modeAlg h
  · exact ann_mem_modeAlg h

omit [NeZero d] in
theorem isOddOp_letterOp (l : PLetter d L C) : IsOddOp (letterOp l) := by
  unfold letterOp
  split_ifs
  · exact isOddOp_cre _
  · exact isOddOp_ann _

omit [NeZero d] in
theorem ql_letterOp (l : PLetter d L C) : QL (-1) (lcell l) 2 (Real.exp 2) (letterOp l) := by
  have h := QL.single (σ := -1) 2 (cluster_singleton (lcell l)) (O := letterOp l)
    (by simpa using letterOp_mem l) (by simpa [IsOddOp] using isOddOp_letterOp l)
  refine h.mono le_rfl ?_
  rw [Finset.card_singleton, Nat.cast_one, mul_one]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_letterOp_le l)

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem evo_add_left {A B O : Matrix n n ℂ} (hAB : Commute A B) (hBO : Commute B O) (t : ℝ) :
    evo (A + B) t O = evo A t O := by
  unfold evo
  have h1 : NormedSpace.exp ((t : ℂ) • (A + B)) =
      NormedSpace.exp ((t : ℂ) • A) * NormedSpace.exp ((t : ℂ) • B) := by
    rw [smul_add, Matrix.exp_add_of_commute]
    exact (hAB.smul_left _).smul_right _
  have h2 : NormedSpace.exp ((-t : ℂ) • (A + B)) =
      NormedSpace.exp ((-t : ℂ) • B) * NormedSpace.exp ((-t : ℂ) • A) := by
    rw [smul_add, add_comm, Matrix.exp_add_of_commute]
    exact (hAB.symm.smul_left _).smul_right _
  have h3 : NormedSpace.exp ((t : ℂ) • B) * O = O * NormedSpace.exp ((t : ℂ) • B) :=
    (((hBO.symm.smul_right (t : ℂ)).exp_right).symm).eq
  rw [h1, h2]
  calc _ = NormedSpace.exp ((t : ℂ) • A) * (NormedSpace.exp ((t : ℂ) • B) * O) *
        NormedSpace.exp ((-t : ℂ) • B) * NormedSpace.exp ((-t : ℂ) • A) := by
        simp only [mul_assoc]
    _ = NormedSpace.exp ((t : ℂ) • A) * O * (NormedSpace.exp ((t : ℂ) • B) *
        NormedSpace.exp ((-t : ℂ) • B)) * NormedSpace.exp ((-t : ℂ) • A) := by
        rw [h3]
        simp only [mul_assoc]
    _ = _ := by rw [exp_smul_mul_exp_neg, mul_one]

end General

theorem exp_mem {M : Type*} [Fintype M] [LinearOrder M] {S : Set M} {X : Op M}
    (hX : X ∈ modeAlg S) : NormedSpace.exp X ∈ modeAlg S :=
  NormedSpace.exp_mem (R := ℂ) (s := modeAlg S)
    (Subalgebra.toSubmodule (modeAlg S)).isClosed_of_finiteDimensional hX

theorem evo_mem {M : Type*} [Fintype M] [LinearOrder M] {S : Set M} {H O : Op M}
    (hH : H ∈ modeAlg S) (hO : O ∈ modeAlg S) (t : ℝ) : evo H t O ∈ modeAlg S :=
  mul_mem (mul_mem (exp_mem (Subalgebra.smul_mem _ hH _)) hO)
    (exp_mem (Subalgebra.smul_mem _ hH _))

theorem evo_odd {M : Type*} [Fintype M] [LinearOrder M] {H O : Op M} (hH : IsEvenOp H)
    (hO : IsOddOp O) (t : ℝ) : IsOddOp (evo H t O) := by
  have hc : Commute (parity M) H := by
    have h1 : parity M * H * parity M = H := hH
    have h2 := congrArg (· * parity M) h1
    simp only [Matrix.mul_assoc, parity_mul_parity, Matrix.mul_one] at h2
    exact h2
  have he : ∀ z : ℂ, parity M * NormedSpace.exp (z • H) * parity M = NormedSpace.exp (z • H) := by
    intro z
    rw [((hc.smul_right z).exp_right).eq, Matrix.mul_assoc, parity_mul_parity, Matrix.mul_one]
  have hO' : parity M * O * parity M = -O := hO
  unfold IsOddOp evo
  rw [parity_conj_mul, parity_conj_mul, he, he, hO', Matrix.mul_neg, Matrix.neg_mul]

theorem evo_sum_cellHam (S : CellData C) (l : PLetter d L C) (t : ℝ) :
    evo (∑ x : Torus d L, cellHam S x) t (letterOp l) =
      evo (cellHam S (lcell l)) t (letterOp l) := by
  classical
  have hsplit : ∑ x : Torus d L, cellHam S x = cellHam S (lcell l) +
      ∑ x ∈ Finset.univ.erase (lcell l), cellHam S x :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have hcomm : ∀ Y ∈ modeAlg (cellModes C {lcell l}),
      Commute (∑ x ∈ Finset.univ.erase (lcell l), cellHam S x) Y := by
    intro Y hY
    refine Commute.sum_left _ _ _ fun x hx => ?_
    have hsub : cellModes C {lcell l} ⊆ (cellModes C {x})ᶜ :=
      fun m (hm : m.cell = lcell l) (hm' : m.cell = x) =>
        (Finset.mem_erase.1 hx).1 (hm'.symm.trans hm)
    exact commute_of_even (cellHam_mem S x) (modeAlg_mono hsub hY) (isEvenOp_cellHam S x)
  rw [hsplit]
  exact evo_add_left (hcomm _ (cellHam_mem S _)).symm (hcomm _ (letterOp_mem l)) t

theorem norm_evo_commutator_le {C₀ C' r : ℝ} (hC₀ : 0 ≤ C₀) (hC' : 0 ≤ C')
    {g g' : Torus d L ⊕ Bond d L → Op (Mode d L C)} (hg : IsLocal C₀ g) (hg' : IsLocal C' g')
    {x : Torus d L} {w : Op (Mode d L C)} (hw : w ∈ modeAlg (cellModes C {x})) (hodd : IsOddOp w)
    (hr : rate d C₀ * |r| ≤ 1) :
    ‖evo (∑ i, g i) r ((∑ i, g' i) * w - w * ∑ i, g' i)‖ ≤
      (2 * d + 1) * (2 * C' * Real.exp 4) * ‖w‖ := by
  have h1 := QL.commutator (σ := -1) (ρ := 2) (by norm_num) hC' hg' (cluster_singleton x)
    (f := w) (by simpa using hw) (by simpa [IsOddOp] using hodd)
  have h2 := h1.evo hC₀ le_rfl (by linarith) hg (t := r)
  refine (h2.norm_le (by linarith)).trans (le_of_eq ?_)
  rw [Finset.card_singleton]
  norm_num
  ring

/-- **Lemma 3.4 (a) for the letters.** The constants depend only on `d`, the number of the sites of
a cell, the sum of the coefficients `|f_ij|` and the bound for the norm of the Hamiltonian of a
cell. -/
theorem exists_evo_bounds (d : ℕ) [NeZero d] (C : Type) [Fintype C] (F R₀ : ℝ) :
    ∃ s₁ > 0, ∃ K ≥ 1, s₁ ≤ 1 ∧ ∀ S : CellData C, fSum S = F → cellNorm S ≤ R₀ →
      ∀ (L : ℕ) [NeZero L] (t' h μ : ℝ) (A : Bond d L → ℝ), 0 ≤ t' → t' ≤ 1 → 0 ≤ h → h ≤ 1 →
        |μ| ≤ 1 →
        (∀ t, |t| ≤ s₁ → ∀ l : PLetter d L C, ‖evo (hamGen (S.shift μ) t' h A) t (letterOp l)‖ ≤ K) ∧
        (∀ t u, |t| ≤ s₁ → |u| ≤ s₁ → ∀ l l' : PLetter d L C,
          ‖evo (hamGen (S.shift μ) t' h A) t (letterOp l) *
              evo (hamGen (S.shift μ) t' h A) u (letterOp l') +
            evo (hamGen (S.shift μ) t' h A) u (letterOp l') *
              evo (hamGen (S.shift μ) t' h A) t (letterOp l)‖ ≤
            K * Real.exp (-(tdist (lcell l) (lcell l') : ℝ))) ∧
        (∀ t, |t| ≤ s₁ → ∀ l : PLetter d L C,
          ‖evo (hamGen (S.shift μ) t' h A) t (letterOp l) - letterOp l‖ ≤ K * |t|) ∧
        (∀ t, |t| ≤ s₁ → ∀ l : PLetter d L C,
          ‖evo (hamGen (S.shift μ) t' h A) t (letterOp l) -
            evo (cellHam S (lcell l)) t (letterOp l)‖ ≤ K * (t' + |μ| + h)) := by
  set C₁ : ℝ := 4 * Fintype.card C + 3 * Fintype.card C + 2 * |F| with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set C₀ : ℝ := |R₀| + C₁ * 3 with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hrate : 0 ≤ rate d C₀ := by unfold rate; positivity
  set k3 : ℝ := (2 * d + 1) * (2 * C₀ * Real.exp 4) with hk3
  set k4 : ℝ := (2 * d + 1) * (2 * C₁ * Real.exp 4) * Real.exp (4 * |R₀|) with hk4
  have hk30 : 0 ≤ k3 := by positivity
  have hk40 : 0 ≤ k4 := by positivity
  set e2 := Real.exp 2 with he2
  have he20 : 1 ≤ e2 := Real.one_le_exp (by norm_num)
  refine ⟨1 / (rate d C₀ + 1), by positivity, e2 + 2 * (e2 * e2) + k3 + k4, by nlinarith, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  intro S hSF hSR L _ t' h μ A ht0 ht1 hh0 hh1 hμ
  have hF0 : 0 ≤ F := hSF ▸ fSum_nonneg S
  have hR0 : 0 ≤ R₀ := (norm_nonneg _).trans hSR
  have hs1 : ∀ t : ℝ, |t| ≤ 1 / (rate d C₀ + 1) → |t| ≤ 1 := fun t ht =>
    ht.trans ((div_le_one (by positivity)).2 (by linarith))
  have hs2 : ∀ t : ℝ, |t| ≤ 1 / (rate d C₀ + 1) → rate d C₀ * |t| ≤ 1 := by
    intro t ht
    have h1 := (le_div_iff₀ (by positivity)).1 ht
    nlinarith [abs_nonneg t]
  have hloc : IsLocal C₀ (hterm (S.shift μ) t' h A) := by
    have := isLocal_hterm S hSR ht0 ht1 hh0 hh1 hμ A
    rwa [hSF, ← abs_of_nonneg hF0, ← abs_of_nonneg hR0] at this
  have hlocV : IsLocal (C₁ * (t' + |μ| + h)) (vterm S t' h μ A) := by
    have := isLocal_vterm (μ := μ) S ht0 hh0 A
    rwa [hSF, ← abs_of_nonneg hF0] at this
  have hql : ∀ t, |t| ≤ 1 / (rate d C₀ + 1) → ∀ l : PLetter d L C,
      QL (-1) (lcell l) 1 e2 (evo (hamGen (S.shift μ) t' h A) t (letterOp l)) := by
    intro t ht l
    rw [hamGen_eq_sum]
    exact ((ql_letterOp l).evo hC₀0 le_rfl (by linarith [hs2 t ht]) hloc).mono
      (by linarith [hs2 t ht]) le_rfl
  have hμ0 := abs_nonneg μ
  refine ⟨fun t ht l => ?_, fun t u ht hu l l' => ?_, fun t ht l => ?_, fun t ht l => ?_⟩
  · refine ((hql t ht l).norm_le zero_le_one).trans ?_
    nlinarith
  · refine ((hql t ht l).norm_anticomm_le (hql u hu l')).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    linarith
  · have hder : ∀ r ∈ Set.Icc (-(1 / (rate d C₀ + 1))) (1 / (rate d C₀ + 1)),
        HasDerivWithinAt (fun r : ℝ => evo (hamGen (S.shift μ) t' h A) r (letterOp l))
          (evo (hamGen (S.shift μ) t' h A) r (hamGen (S.shift μ) t' h A * letterOp l -
            letterOp l * hamGen (S.shift μ) t' h A))
          (Set.Icc (-(1 / (rate d C₀ + 1))) (1 / (rate d C₀ + 1))) r :=
      fun r _ => (hasDerivAt_evo _ _ r).hasDerivWithinAt
    have hbound : ∀ r ∈ Set.Icc (-(1 / (rate d C₀ + 1))) (1 / (rate d C₀ + 1)),
        ‖evo (hamGen (S.shift μ) t' h A) r (hamGen (S.shift μ) t' h A * letterOp l -
            letterOp l * hamGen (S.shift μ) t' h A)‖ ≤ k3 := by
      intro r hr
      rw [hamGen_eq_sum]
      refine (norm_evo_commutator_le hC₀0 hC₀0 hloc hloc (letterOp_mem l) (isOddOp_letterOp l)
        (hs2 r (abs_le.2 hr))).trans ?_
      exact mul_le_of_le_one_right hk30 (norm_letterOp_le l)
    have hzero : (0 : ℝ) ∈ Set.Icc (-(1 / (rate d C₀ + 1))) (1 / (rate d C₀ + 1)) :=
      abs_le.1 (by rw [abs_zero]; positivity)
    have key := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound hzero
      (abs_le.1 ht)
    simp only [evo_zero, sub_zero, Real.norm_eq_abs] at key
    refine key.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg t))
    nlinarith
  · set H := hamGen (S.shift μ) t' h A with hH
    set H₀ := ∑ x : Torus d L, cellHam S x with hH₀
    set hx := cellHam S (lcell l) with hhx
    set w : ℝ → Op (Mode d L C) := fun r => evo H₀ (t - r) (letterOp l) with hw
    have hwx : ∀ r, w r = evo hx (t - r) (letterOp l) := fun r => evo_sum_cellHam S l (t - r)
    have hwder : ∀ r, HasDerivAt w (-(H₀ * w r - w r * H₀)) r := by
      intro r
      have h1 := (hasDerivAt_evo H₀ (letterOp l) (t - r)).scomp r ((hasDerivAt_id r).const_sub t)
      refine h1.congr_deriv ?_
      have h2 : evo H₀ (t - r) (H₀ * letterOp l - letterOp l * H₀) = H₀ * w r - w r * H₀ := by
        rw [evo_sub]
        simp only [hw]
        unfold evo
        have e1 := (commute_exp_smul H₀ ((t - r : ℝ) : ℂ)).eq
        have e2 := (commute_exp_smul H₀ (-((t - r : ℝ) : ℂ))).eq
        congr 1
        · simp only [← mul_assoc]
          rw [e1]
        · simp only [mul_assoc]
          rw [e2]
      rw [h2]
      simp
    have hder : ∀ r ∈ Set.uIcc 0 t, HasDerivWithinAt (fun r : ℝ => evo H r (w r))
        (evo H r ((∑ i, vterm S t' h μ A i) * w r - w r * ∑ i, vterm S t' h μ A i))
        (Set.uIcc 0 t) r := by
      intro r _
      refine (((hasDerivAt_evo_comp H (hwder r))).congr_deriv ?_).hasDerivWithinAt
      rw [sum_vterm, ← hH, ← hH₀]
      congr 1
      noncomm_ring
    have hrt : ∀ r ∈ Set.uIcc 0 t, |r| ≤ |t| ∧ |t - r| ≤ |t| := by
      intro r hr
      have h1 := Set.abs_sub_left_of_mem_uIcc hr
      have h2 := Set.abs_sub_right_of_mem_uIcc hr
      simp only [sub_zero] at h1 h2
      exact ⟨h1, h2⟩
    have hbound : ∀ r ∈ Set.uIcc 0 t,
        ‖evo H r ((∑ i, vterm S t' h μ A i) * w r - w r * ∑ i, vterm S t' h μ A i)‖ ≤
          k4 * (t' + |μ| + h) := by
      intro r hr
      have hwmem : w r ∈ modeAlg (cellModes C {lcell l}) := by
        rw [hwx]
        exact evo_mem (cellHam_mem S _) (letterOp_mem l) _
      have hwodd : IsOddOp (w r) := by
        rw [hwx]
        exact evo_odd (isEvenOp_cellHam S _) (isOddOp_letterOp l) _
      have hwn : ‖w r‖ ≤ Real.exp (4 * |R₀|) := by
        rw [hwx]
        refine (norm_evo_le _ _ _).trans ?_
        refine (mul_le_of_le_one_right (Real.exp_pos _).le (norm_letterOp_le l)).trans ?_
        refine Real.exp_le_exp.2 ?_
        have h1 : |t - r| ≤ 1 := (hrt r hr).2.trans (hs1 t ht)
        have h2 : ‖hx‖ ≤ |R₀| := by
          rw [hhx, norm_cellHam]
          exact hSR.trans (le_abs_self _)
        have h3 : |t - r| * ‖hx‖ ≤ 1 * |R₀| :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        nlinarith [abs_nonneg R₀]
      have hC' : 0 ≤ C₁ * (t' + |μ| + h) := by positivity
      have h5 := norm_evo_commutator_le hC₀0 hC' hloc hlocV hwmem hwodd (r := r)
        (hs2 r ((hrt r hr).1.trans ht))
      rw [← hamGen_eq_sum, ← hH] at h5
      refine h5.trans ?_
      calc _ ≤ (2 * d + 1) * (2 * (C₁ * (t' + |μ| + h)) * Real.exp 4) * Real.exp (4 * |R₀|) := by
            gcongr
        _ = _ := by
            rw [hk4]
            ring
    have key := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
      Set.left_mem_uIcc Set.right_mem_uIcc
    have e1 : evo H t (w t) = evo H t (letterOp l) := by simp [hw, evo_zero]
    have e2' : evo H 0 (w 0) = evo hx t (letterOp l) := by rw [evo_zero, hwx, sub_zero]
    rw [e1, e2', sub_zero, Real.norm_eq_abs] at key
    refine key.trans ?_
    have hsum : 0 ≤ t' + |μ| + h := by positivity
    calc k4 * (t' + |μ| + h) * |t| ≤ k4 * (t' + |μ| + h) * 1 := by
          gcongr
          exact hs1 t ht
      _ ≤ _ := by
          rw [mul_one]
          refine mul_le_mul_of_nonneg_right ?_ hsum
          nlinarith

end Letters

end MeissnerFlux.Src
