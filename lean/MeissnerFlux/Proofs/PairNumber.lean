-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.UniformSource
public import MeissnerFlux.Proofs.ExcitedHop

/-!
# Conservation of the electrons, and the double commutator of the pair field
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Gauge transformations with the number of electrons -/

section Rot

variable {M : Type*} [Fintype M] [LinearOrder M]

/-- The diagonal matrix `z^n`, `n` the number of electrons. It is unitary for `|z| = 1`. -/
noncomputable def numPhase (z : ℂ) (M : Type*) [Fintype M] [LinearOrder M] : Op M :=
  Matrix.diagonal fun s => z ^ s.card

theorem numPhase_unitary {z : ℂ} (hz : z * starRingEnd ℂ z = 1) :
    (numPhase z M)ᴴ * numPhase z M = 1 := by
  rw [numPhase, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext s
  change starRingEnd ℂ (z ^ s.card) * z ^ s.card = 1
  rw [map_pow, ← mul_pow, mul_comm, hz, one_pow]

/-- Conjugation with `z^n`. -/
noncomputable def rot (z : ℂ) (X : Op M) : Op M := numPhase z M * X * (numPhase z M)ᴴ

variable {z : ℂ}

theorem rot_add (X Y : Op M) : rot z (X + Y) = rot z X + rot z Y := by
  simp only [rot, Matrix.mul_add, Matrix.add_mul]

theorem rot_smul (r : ℂ) (X : Op M) : rot z (r • X) = r • rot z X := by
  simp only [rot, Matrix.mul_smul, Matrix.smul_mul]

theorem rot_sum {ι : Type*} (s : Finset ι) (X : ι → Op M) :
    rot z (∑ i ∈ s, X i) = ∑ i ∈ s, rot z (X i) := by
  simp only [rot, Matrix.mul_sum, Matrix.sum_mul]

theorem rot_mul (hz : z * starRingEnd ℂ z = 1) (X Y : Op M) :
    rot z (X * Y) = rot z X * rot z Y := by
  calc rot z (X * Y) = numPhase z M * X * 1 * Y * (numPhase z M)ᴴ := by
        simp only [rot, Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by
        rw [← numPhase_unitary hz]
        simp only [rot, Matrix.mul_assoc]

theorem rot_one (hz : z * starRingEnd ℂ z = 1) : rot z (1 : Op M) = 1 := by
  rw [rot, Matrix.mul_one, mul_eq_one_comm]
  exact numPhase_unitary hz

theorem rot_adjoint (X : Op M) : rot z Xᴴ = (rot z X)ᴴ := by
  simp only [rot, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem rot_list_prod (hz : z * starRingEnd ℂ z = 1) (l : List (Op M)) :
    rot z l.prod = (l.map (rot z)).prod := by
  induction l with
  | nil => simpa using rot_one hz
  | cons X l ih => rw [List.prod_cons, rot_mul hz, ih, List.map_cons, List.prod_cons]

theorem rot_ann (hz : z * starRingEnd ℂ z = 1) (m : M) :
    rot z (ann m) = starRingEnd ℂ z • ann m := by
  ext s t
  rw [rot, numPhase, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul]
  unfold ann
  split_ifs with h
  · have hc : t.card = s.card + 1 := by
      rw [h.2, Finset.card_erase_add_one h.1]
    have h1 : z ^ s.card * starRingEnd ℂ (z ^ s.card) = 1 := by
      rw [map_pow, ← mul_pow, hz, one_pow]
    have h2 : star (fun s : Finset M => z ^ s.card) t =
        starRingEnd ℂ (z ^ s.card) * starRingEnd ℂ z := by
      change starRingEnd ℂ (z ^ t.card) = _
      rw [hc, pow_succ, map_mul]
    rw [h2]
    linear_combination (starRingEnd ℂ z * jwSign m t) * h1
  · simp

theorem rot_cre (hz : z * starRingEnd ℂ z = 1) (m : M) : rot z (cre m) = z • cre m := by
  unfold cre
  rw [rot_adjoint, rot_ann hz, Matrix.conjTranspose_smul]
  simp

end Rot

section Lattice

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] {z : ℂ}

private theorem rot_cellLetter (hz : z * starRingEnd ℂ z = 1) (S : CellData C) (x : Torus d L)
    (l : Letter C) : rot z (cellLetter S x l) =
      (if l.2.2 then (if eps x = 1 then z else starRingEnd ℂ z)
        else (if eps x = 1 then starRingEnd ℂ z else z)) • cellLetter S x l := by
  unfold cellLetter
  split_ifs <;> simp [rot_smul, rot_ann hz, rot_cre hz, smul_smul, mul_comm]

private theorem prod_phase_word (a b : ℂ) (w : List (Letter C)) :
    (w.map fun l => if l.2.2 then a else b).prod =
      a ^ (w.countP fun l => l.2.2) * b ^ (w.countP fun l => !l.2.2) := by
  induction w with
  | nil => simp
  | cons c w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.countP_cons, List.countP_cons]
    cases c.2.2 <;> simp <;> ring

theorem rot_cellHam (hz : z * starRingEnd ℂ z = 1) (S : CellData C) (x : Torus d L) :
    rot z (cellHam S x) = cellHam S x := by
  unfold cellHam CellPoly.eval
  rw [Finsupp.sum, rot_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [real_smul_op, rot_smul, rot_list_prod hz, List.map_map]
  congr 1
  have e : (rot z ∘ cellLetter S x) = fun l => (if l.2.2 then (if eps x = 1 then z else
      starRingEnd ℂ z) else (if eps x = 1 then starRingEnd ℂ z else z)) • cellLetter S x l :=
    funext fun l => rot_cellLetter hz S x l
  rw [e, list_smul_prod, prod_phase_word, S.ham_balanced w hw, ← mul_pow]
  have hu : (if eps x = 1 then z else starRingEnd ℂ z) *
      (if eps x = 1 then starRingEnd ℂ z else z) = 1 := by
    split_ifs
    · exact hz
    · rw [mul_comm]
      exact hz
  rw [hu, one_pow, one_smul]

theorem rot_hop (hz : z * starRingEnd ℂ z = 1) (S : CellData C) (x : Torus d L) (l : Fin d)
    (A : ℝ) : rot z (hop S x l A) = hop S x l A := by
  have h : ∀ m n : Mode d L C, rot z (cre m * ann n) = cre m * ann n := by
    intro m n
    rw [rot_mul hz, rot_cre hz, rot_ann hz, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz,
      one_smul]
  unfold hop
  simp only [rot_smul, rot_sum, rot_add, h, c, cd]

theorem rot_pairOp (hz : z * starRingEnd ℂ z = 1) (S : CellData C) (x : Torus d L) :
    rot z (pairOp S x) = starRingEnd ℂ z ^ 2 • pairOp S x := by
  have h : ∀ m n : Mode d L C, rot z (ann m * ann n) = starRingEnd ℂ z ^ 2 • (ann m * ann n) := by
    intro m n
    rw [rot_mul hz, rot_ann hz, rot_ann hz, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  unfold pairOp
  simp only [rot_smul, rot_sum, h, c, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => smul_comm _ _ _

theorem conj_I_mul : Complex.I * starRingEnd ℂ Complex.I = 1 := by simp

/-- The gauge transformation `i^n` turns the pair field around. -/
theorem rot_pairField (S : CellData C) (x : Torus d L) :
    rot Complex.I (pairField S x) = -pairField S x := by
  rw [pairField_eq_pairOp, rot_smul, rot_add, rot_adjoint, rot_pairOp conj_I_mul]
  simp only [Complex.conj_I, neg_sq, Complex.I_sq, neg_smul, one_smul, Matrix.conjTranspose_neg,
    ← neg_add, smul_neg]

theorem rot_hamGen (hz : z * starRingEnd ℂ z = 1) (S : CellData C) (t' : ℝ) (A : Bond d L → ℝ) :
    rot z (hamGen S t' 0 A) = hamGen S t' 0 A := by
  unfold hamGen siteTerm
  simp only [Complex.ofReal_zero, zero_smul, sub_zero, rot_add, rot_smul, rot_sum,
    rot_cellHam hz, rot_hop hz]

theorem rot_meanField (S : CellData C) : rot Complex.I (meanField S d L) = -meanField S d L := by
  unfold meanField
  rw [rot_smul, rot_sum, Finset.sum_congr rfl fun x _ => rot_pairField S x,
    Finset.sum_neg_distrib, smul_neg]

/-- Operators that a gauge transformation multiplies with a factor `w ≠ 1` have the mean value
zero, if the Hamiltonian conserves the number of electrons. -/
theorem thermal_eq_zero_of_rot (hz : z * starRingEnd ℂ z = 1) {H X : Op (Mode d L C)}
    (hH : H.IsHermitian) (hHr : rot z H = H) {w : ℂ} (hw : w ≠ 1) (hX : rot z X = w • X) (T : ℝ) :
    thermal T H X = 0 := by
  have hcomm : Commute (numPhase z (Mode d L C)) H := by
    have h1 : rot z H * numPhase z (Mode d L C) = H * numPhase z (Mode d L C) := by rw [hHr]
    rw [rot, Matrix.mul_assoc, numPhase_unitary hz, Matrix.mul_one] at h1
    exact h1
  have hρ := thermalDensity_commute hH hcomm T
  have h1 : thermal T H (rot z X) = thermal T H X := by
    rw [thermal_eq_trace, thermal_eq_trace, rot, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have h2 : (numPhase z (Mode d L C))ᴴ * thermalDensity T H * numPhase z (Mode d L C) =
        thermalDensity T H := by
      rw [Matrix.mul_assoc, ← hρ.eq, ← Matrix.mul_assoc, numPhase_unitary hz, Matrix.one_mul]
    rw [h2]
  rw [hX, Exc.thermal_smul] at h1
  have h3 : (w - 1) * thermal T H X = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hw)

/-! ### The double commutator -/

/-- The double commutator of a sum of commuting operators with an operator that commutes with all
but few of them. -/
theorem norm_doubleComm_local {n X : Type*} [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X]
    (Φ : X → Matrix n n ℂ) (hΦ : ∀ x y, Commute (Φ x) (Φ y)) {B : ℝ} (hB : ∀ x, ‖Φ x‖ ≤ B)
    (A : Matrix n n ℂ) (R : Finset X) (hA : ∀ y, y ∉ R → Commute A (Φ y)) :
    ‖(∑ x, Φ x) * (A * ∑ x, Φ x - (∑ x, Φ x) * A) - (A * ∑ x, Φ x - (∑ x, Φ x) * A) * ∑ x, Φ x‖ ≤
      4 * ‖A‖ * (R.card * B) ^ 2 := by
  set OR := ∑ x ∈ R, Φ x with hOR
  set O' := ∑ x ∈ Rᶜ, Φ x with hO'
  have hsum : ∑ x, Φ x = OR + O' := (Finset.sum_add_sum_compl R Φ).symm
  have hAO : Commute A O' := Commute.sum_right _ _ _ fun y hy => hA y (Finset.mem_compl.1 hy)
  have hOO : Commute OR O' := Commute.sum_right _ _ _ fun y _ =>
    Commute.sum_left _ _ _ fun x _ => hΦ x y
  set D := A * OR - OR * A with hD
  have hDO : Commute D O' := (hAO.mul_left hOO).sub_left (hOO.mul_left hAO)
  have h1 : A * (OR + O') - (OR + O') * A = D := by
    rw [Matrix.mul_add, Matrix.add_mul, hAO.eq, hD]
    abel
  have h2 : (OR + O') * D - D * (OR + O') = OR * D - D * OR := by
    rw [Matrix.mul_add, Matrix.add_mul, hDO.eq]
    abel
  rw [hsum, h1, h2]
  have hOn : ‖OR‖ ≤ R.card * B := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hB x).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul]
  have hDn : ‖D‖ ≤ 2 * ‖A‖ * ‖OR‖ := by
    calc ‖D‖ ≤ ‖A * OR‖ + ‖OR * A‖ := norm_sub_le _ _
      _ ≤ ‖A‖ * ‖OR‖ + ‖OR‖ * ‖A‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ = _ := by ring
  calc ‖OR * D - D * OR‖ ≤ ‖OR * D‖ + ‖D * OR‖ := norm_sub_le _ _
    _ ≤ ‖OR‖ * ‖D‖ + ‖D‖ * ‖OR‖ :=
      add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ = 2 * ‖OR‖ * ‖D‖ := by ring
    _ ≤ 2 * ‖OR‖ * (2 * ‖A‖ * ‖OR‖) := by gcongr
    _ = 4 * ‖A‖ * ‖OR‖ ^ 2 := by ring
    _ ≤ _ := by gcongr

theorem norm_pairField_le (S : CellData C) (x : Torus d L) :
    ‖pairField S x‖ ≤ ‖cellPair S + (cellPair S)ᴴ‖ := by
  rw [pairField_eq_cellMap, norm_smul, norm_cellMap, Exc.norm_unit, one_mul]

theorem isEvenOp_cellPair (S : CellData C) : IsEvenOp (cellPair S) := by
  unfold cellPair
  exact IsEvenOp.sum _ _ fun i _ => IsEvenOp.sum _ _ fun k _ =>
    IsEvenOp.smul _ ((isOddOp_ann _).mul (isOddOp_ann _))

/-- The pair field of a cell commutes with the operators of the other cells. -/
theorem pairField_commute (S : CellData C) {x : Torus d L} {P : Set (Torus d L)} (hx : x ∉ P)
    {Y : Op (Mode d L C)} (hY : Y ∈ modeAlg (cellModes C P)) : Commute (pairField S x) Y := by
  rw [pairField_eq_cellMap]
  exact (cellMap_commute S ((isEvenOp_cellPair S).add (isEvenOp_cellPair S).adjoint) hx hY).smul_left _

theorem pairField_mem (S : CellData C) (x : Torus d L) :
    pairField S x ∈ modeAlg (cellModes C {x}) := by
  rw [pairField_eq_cellMap]
  exact Subalgebra.smul_mem _ (cellMap_mem S x _) _

theorem pairField_commute_pairField (S : CellData C) (x y : Torus d L) :
    Commute (pairField S x) (pairField S y) := by
  by_cases h : x = y
  · rw [h]
  · exact pairField_commute S (P := {y}) (by simpa using h) (pairField_mem S y)

theorem hop_mem (S : CellData C) (x : Torus d L) (l : Fin d) (A : ℝ) :
    hop S x l A ∈ modeAlg (cellModes C {x, x + unitVec l}) := by
  have hm1 : ∀ i σ, (⟨x, i, σ⟩ : Mode d L C) ∈ cellModes C {x, x + unitVec l} :=
    fun _ _ => Or.inl rfl
  have hm2 : ∀ i σ, (⟨x + unitVec l, i, σ⟩ : Mode d L C) ∈ cellModes C {x, x + unitVec l} :=
    fun _ _ => Or.inr rfl
  unfold hop
  refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _
    (Subalgebra.sum_mem _ fun σ _ => Subalgebra.add_mem _ (Subalgebra.smul_mem _ ?_ _)
      (Subalgebra.smul_mem _ ?_ _)) _) _
  · exact Subalgebra.mul_mem _ (cre_mem_modeAlg (hm1 _ _)) (ann_mem_modeAlg (hm2 _ _))
  · exact Subalgebra.mul_mem _ (cre_mem_modeAlg (hm2 _ _)) (ann_mem_modeAlg (hm1 _ _))

/-- The constant in the bound of the double commutator. -/
noncomputable def commConst (S : CellData C) (d : ℕ) (t' : ℝ) : ℝ :=
  4 * cellNorm S * ‖cellPair S + (cellPair S)ᴴ‖ ^ 2 +
    |t'| * d * (4 * (4 * Fintype.card C) * (2 * ‖cellPair S + (cellPair S)ᴴ‖) ^ 2)

theorem commConst_nonneg (S : CellData C) (d : ℕ) (t' : ℝ) : 0 ≤ commConst S d t' := by
  have : 0 ≤ cellNorm S := norm_nonneg _
  unfold commConst
  positivity

/-- The double commutator of the mean pair field with the Hamiltonian is of the order `1 / N`. -/
theorem norm_doubleComm_le (S : CellData C) (t' : ℝ) (A : Bond d L → ℝ) :
    ‖meanField S d L * (hamGen S t' 0 A * meanField S d L - meanField S d L * hamGen S t' 0 A) -
      (hamGen S t' 0 A * meanField S d L - meanField S d L * hamGen S t' 0 A) * meanField S d L‖ ≤
        commConst S d t' / (L : ℝ) ^ d := by
  classical
  set N : ℝ := (L : ℝ) ^ d with hN
  have hNpos : 0 < N := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  set B := ‖cellPair S + (cellPair S)ᴴ‖ with hB
  set O := ∑ x : Torus d L, pairField S x with hO
  let D : Op (Mode d L C) → Op (Mode d L C) := fun X => O * (X * O - O * X) - (X * O - O * X) * O
  have hDadd : ∀ X Y, D (X + Y) = D X + D Y := by
    intro X Y
    simp only [D, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hDsmul : ∀ (z : ℂ) X, D (z • X) = z • D X := by
    intro z X
    simp only [D, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  have hD0 : D 0 = 0 := by simp [D]
  have hDsum : ∀ {ι : Type} (s : Finset ι) (X : ι → Op (Mode d L C)),
      D (∑ i ∈ s, X i) = ∑ i ∈ s, D (X i) := by
    intro ι s X
    induction s using Finset.induction_on with
    | empty => simpa using hD0
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hDadd, ih]
  have hcell : ∀ x : Torus d L, ‖D (cellHam S x)‖ ≤ 4 * cellNorm S * B ^ 2 := by
    intro x
    have hn : ‖cellHam S x‖ = cellNorm S := by
      rw [cellHam_eq_cellMap, norm_cellMap]
      rfl
    have h := norm_doubleComm_local (fun x : Torus d L => pairField S x)
      (pairField_commute_pairField S) (norm_pairField_le S) (cellHam S x) {x} fun y hy =>
        (pairField_commute S (P := {x}) (by simpa using hy) (by
          rw [cellHam_eq_cellMap]
          exact cellMap_mem S x _)).symm
    rw [hn, Finset.card_singleton, Nat.cast_one, one_mul] at h
    exact h
  have hhop : ∀ b : Bond d L, ‖D (hop S b.1 b.2 (A b))‖ ≤
      4 * (4 * Fintype.card C) * (2 * B) ^ 2 := by
    intro b
    have h := norm_doubleComm_local (fun x : Torus d L => pairField S x)
      (pairField_commute_pairField S) (norm_pairField_le S) (hop S b.1 b.2 (A b))
      {b.1, b.1 + unitVec b.2} fun y hy =>
        (pairField_commute S (P := {b.1, b.1 + unitVec b.2}) (by simpa using hy)
          (hop_mem S b.1 b.2 (A b))).symm
    refine h.trans ?_
    have hc : ((({b.1, b.1 + unitVec b.2} : Finset (Torus d L)).card : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast Finset.card_le_two
    have hn := Exc.norm_hop_le S b.1 b.2 (A b)
    have hB0 : 0 ≤ B := norm_nonneg _
    gcongr
  have hH : ‖D (hamGen S t' 0 A)‖ ≤ N * commConst S d t' := by
    have e : hamGen S t' 0 A = ∑ x, cellHam S x + (t' : ℂ) • ∑ b : Bond d L, hop S b.1 b.2 (A b) := by
      unfold hamGen siteTerm
      simp
    rw [e, hDadd, hDsmul, hDsum, hDsum]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖∑ x : Torus d L, D (cellHam S x)‖ ≤ N * (4 * cellNorm S * B ^ 2) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hcell x).trans (le_of_eq ?_))
      rw [Finset.sum_const, nsmul_eq_mul, card_torus]
    have h2 : ‖∑ b : Bond d L, D (hop S b.1 b.2 (A b))‖ ≤
        N * d * (4 * (4 * Fintype.card C) * (2 * B) ^ 2) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hhop x).trans (le_of_eq ?_))
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Nat.cast_mul, ← Finset.card_univ, card_torus]
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg t')
    unfold commConst
    rw [← hB]
    linarith
  have hm : meanField S d L = ((N⁻¹ : ℝ) : ℂ) • O := by
    rw [meanField, cellCount, Complex.ofReal_inv]
  have e : meanField S d L * (hamGen S t' 0 A * meanField S d L - meanField S d L * hamGen S t' 0 A) -
      (hamGen S t' 0 A * meanField S d L - meanField S d L * hamGen S t' 0 A) * meanField S d L =
        ((N⁻¹ * N⁻¹ : ℝ) : ℂ) • D (hamGen S t' 0 A) := by
    rw [hm, Complex.ofReal_mul]
    simp only [D, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul]
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc N⁻¹ * N⁻¹ * ‖D (hamGen S t' 0 A)‖ ≤ N⁻¹ * N⁻¹ * (N * commConst S d t') := by gcongr
    _ = commConst S d t' / N := by
      field_simp

end Lattice

end MeissnerFlux
