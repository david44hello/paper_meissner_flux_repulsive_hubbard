-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Loops
public import MeissnerFlux.Proofs.Excited

/-!
# The Hubbard cells as a system of Section 11
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace FluxCells

/-! ### Unitary equivalence of matrix algebras -/

section Conj

variable {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

/-- `X ↦ W X W†` for a unitary map `W`. -/
noncomputable def conjHom (W : Matrix n' n ℂ) (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1) :
    Matrix n n ℂ →⋆ₐ[ℂ] Matrix n' n' ℂ where
  toFun X := W * X * Wᴴ
  map_one' := by rw [Matrix.mul_one, h2]
  map_mul' X Y := by
    calc W * (X * Y) * Wᴴ = W * X * (1 : Matrix n n ℂ) * Y * Wᴴ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by
        rw [← h1]
        simp only [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, h2]
  map_star' X := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

variable {W : Matrix n' n ℂ} (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1)

theorem conjHom_apply (X : Matrix n n ℂ) : conjHom W h1 h2 X = W * X * Wᴴ := rfl

theorem conjHom_adjoint (X : Matrix n n ℂ) : conjHom W h1 h2 Xᴴ = (conjHom W h1 h2 X)ᴴ :=
  map_star (conjHom W h1 h2) X

theorem trace_conjHom (X : Matrix n n ℂ) : (conjHom W h1 h2 X).trace = X.trace := by
  rw [conjHom_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem conjHom_injective : Function.Injective (conjHom W h1 h2) := by
  intro X Y h
  have e : ∀ X : Matrix n n ℂ, Wᴴ * conjHom W h1 h2 X * W = X := fun X => by
    rw [conjHom_apply]
    calc Wᴴ * (W * X * Wᴴ) * W = (Wᴴ * W) * X * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  rw [← e X, ← e Y, h]

theorem norm_conjHom (X : Matrix n n ℂ) : ‖conjHom W h1 h2 X‖ = ‖X‖ :=
  NonUnitalStarAlgHom.norm_map (conjHom W h1 h2) (conjHom_injective h1 h2) X

theorem conjHom_posSemidef {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (conjHom W h1 h2 X).PosSemidef := hX.mul_mul_conjTranspose_same W

theorem conjHom_isHermitian {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (conjHom W h1 h2 X).IsHermitian := by
  rw [Matrix.IsHermitian, ← conjHom_adjoint, hX.eq]

theorem conjHom_exp (X : Matrix n n ℂ) :
    conjHom W h1 h2 (NormedSpace.exp X) = NormedSpace.exp (conjHom W h1 h2 X) := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (Matrix n' n' ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (conjHom W h1 h2)
    ((conjHom W h1 h2).toAlgHom.toLinearMap.continuous_of_finiteDimensional) X

/-- Unitarily equivalent Hamiltonians have the same free energy. -/
theorem freeEnergyAt_conjHom [Nonempty n] [Nonempty n'] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {T : ℝ} (hT : 0 ≤ T) : freeEnergyAt T (conjHom W h1 h2 H) = freeEnergyAt T H := by
  have hpos : ∀ T : ℝ, 0 < T → freeEnergyAt T (conjHom W h1 h2 H) = freeEnergyAt T H := by
    intro T hT
    rw [Exc.freeEnergyAt_of_pos _ hT, Exc.freeEnergyAt_of_pos _ hT, ← map_smul, ← conjHom_exp,
      trace_conjHom]
  rcases hT.eq_or_lt with rfl | h
  · refine tendsto_nhds_unique (tendsto_freeEnergyAt (conjHom_isHermitian h1 h2 hH)) ?_
    refine (tendsto_freeEnergyAt hH).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact (hpos T hT).symm
  · exact hpos T h

end Conj

/-! ### The number of electrons in a cell -/

section Number

theorem num_mul_ann {M : Type*} [Fintype M] [LinearOrder M] (m k : M) :
    cre m * ann m * ann k = ann k * (cre m * ann m) - (if m = k then ann k else 0 : Op M) := by
  have e1 := (isCar_ann (M := M)).anti m k
  have e2 := (isCar_ann (M := M)).mixed k m
  change ann k * cre m + cre m * ann k = _ at e2
  have e3 : ann m * ann k = -(ann k * ann m) := eq_neg_of_add_eq_zero_left e1
  have e4 : cre m * ann k = (if k = m then 1 else 0 : Op M) - ann k * cre m :=
    eq_sub_of_add_eq' e2
  rw [Matrix.mul_assoc, e3, Matrix.mul_neg, ← Matrix.mul_assoc, e4, Matrix.sub_mul,
    Matrix.mul_assoc]
  by_cases h : k = m
  · subst h
    simp
  · simp [h, Ne.symm h]

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- The number of electrons in the cell `x`. -/
noncomputable def numAt (d L : ℕ) [NeZero L] (C : Type) [Fintype C] (x : Torus d L) :
    Op (Mode d L C) := ∑ a : C × Spin, cre ⟨x, a.1, a.2⟩ * ann ⟨x, a.1, a.2⟩

theorem numAt_adjoint (x : Torus d L) : (numAt d L C x)ᴴ = numAt d L C x := by
  unfold numAt
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ => (Matrix.isHermitian_conjTranspose_mul_self _).eq

theorem numAt_mul_ann (x : Torus d L) (i : C) (σ : Spin) :
    numAt d L C x * ann ⟨x, i, σ⟩ = ann ⟨x, i, σ⟩ * numAt d L C x + (-1 : ℂ) • ann ⟨x, i, σ⟩ := by
  classical
  unfold numAt
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_congr rfl fun a _ => num_mul_ann _ _,
    Finset.sum_sub_distrib, sub_eq_add_neg, neg_one_smul]
  congr 2
  rw [Finset.sum_eq_single (i, σ)]
  · simp
  · rintro ⟨i', σ'⟩ - h
    rw [if_neg]
    intro h'
    apply h
    simp only [Mode.mk.injEq, true_and] at h'
    rw [h'.1, h'.2]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem numAt_mul_cre (x : Torus d L) (i : C) (σ : Spin) :
    numAt d L C x * cre ⟨x, i, σ⟩ = cre ⟨x, i, σ⟩ * numAt d L C x + (1 : ℂ) • cre ⟨x, i, σ⟩ := by
  have h := congrArg Matrix.conjTranspose (numAt_mul_ann x i σ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_smul, numAt_adjoint] at h
  change cre _ * numAt d L C x = numAt d L C x * cre _ + star (-1 : ℂ) • cre _ at h
  rw [h]
  simp

/-- `±1` for the two kinds of letters in the two kinds of cells. -/
noncomputable def letterSign (x : Torus d L) (l : Letter C) : ℂ :=
  (if l.2.2 then 1 else -1) * ((eps x : ℤ) : ℂ)

theorem numAt_mul_letter (S : CellData C) (x : Torus d L) (l : Letter C) :
    numAt d L C x * cellLetter S x l =
      cellLetter S x l * numAt d L C x + letterSign x l • cellLetter S x l := by
  obtain ⟨i, σ, b⟩ := l
  have hne : ((-1 : ℤˣ) = 1) = False := by simp
  rcases eps_eq_or x with hx | hx <;> cases b <;>
    simp only [cellLetter, letterSign, hx, hne, if_true, if_false, Bool.false_eq_true,
      Matrix.mul_smul, Matrix.smul_mul, c, cd, numAt_mul_ann, numAt_mul_cre, smul_add,
      smul_smul] <;>
    congr 2 <;> push_cast <;> ring

theorem numAt_mul_word (S : CellData C) (x : Torus d L) (w : List (Letter C)) :
    numAt d L C x * (w.map (cellLetter S x)).prod = (w.map (cellLetter S x)).prod * numAt d L C x +
      (w.map (letterSign x)).sum • (w.map (cellLetter S x)).prod := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, ← Matrix.mul_assoc,
      numAt_mul_letter, Matrix.add_mul, Matrix.mul_assoc, ih, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc, add_smul]
    abel

theorem sum_letterSign (x : Torus d L) (w : List (Letter C)) :
    (w.map (letterSign x)).sum =
      ((w.countP fun l => l.2.2 : ℕ) - (w.countP fun l => !l.2.2 : ℕ) : ℂ) * ((eps x : ℤ) : ℂ) := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons, List.countP_cons]
    unfold letterSign
    cases l.2.2 <;> simp <;> ring

theorem cellHam_mul_numAt (S : CellData C) (x : Torus d L) :
    cellHam S x * numAt d L C x = numAt d L C x * cellHam S x := by
  unfold cellHam CellPoly.eval
  rw [Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [real_smul_op, Matrix.smul_mul, Matrix.mul_smul, numAt_mul_word, sum_letterSign,
    S.ham_balanced w hw, sub_self, zero_mul, zero_smul, add_zero]

end Number

/-! ### The parity of a cell -/

section Parity

/-- Products of the factors `1 - 2 n_m`. -/
theorem prod_number_eq {M : Type*} [Fintype M] [LinearOrder M] (l : List M) :
    (l.map fun m => (1 : Op M) - (2 : ℂ) • (cre m * ann m)).prod =
      Matrix.diagonal fun s => (l.map fun m => if m ∈ s then (-1 : ℂ) else 1).prod := by
  induction l with
  | nil => simp
  | cons m l ih =>
    rw [List.map_cons, List.prod_cons, ih, number_eq_diagonal, Matrix.diagonal_mul_diagonal]
    simp

theorem parity_eq_prod (M : Type*) [Fintype M] [LinearOrder M] :
    parity M = ((Finset.univ : Finset M).toList.map fun m =>
      (1 : Op M) - (2 : ℂ) • (cre m * ann m)).prod := by
  classical
  rw [prod_number_eq]
  unfold parity
  congr 1
  funext s
  rw [Finset.prod_map_toList, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 2
  ext m
  simp

end Parity

/-! ### The system of Section 11 -/

section System

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- The names of the modes in Section 11. -/
def toL (m : Mode d L C) : LMode d L (C × Spin) := ⟨m.cell, m.site, m.spin⟩

theorem toL_injective : Function.Injective (toL (d := d) (L := L) (C := C)) := by
  rintro ⟨x, i, σ⟩ ⟨y, j, τ⟩ h
  simp only [toL, LMode.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1, h2, h3]

theorem exists_conj (d L : ℕ) [NeZero d] [NeZero L] (C : Type) [Fintype C] :
    ∃ (W : Matrix (Finset (LMode d L (C × Spin))) (Finset (Mode d L C)) ℂ) (h1 : Wᴴ * W = 1)
      (h2 : W * Wᴴ = 1), ∀ m : Mode d L C, conjHom W h1 h2 (ann m) = ann (toL m) := by
  have hcar : IsCar fun m : Mode d L C => (ann (toL m) : Op (LMode d L (C × Spin))) := by
    refine ⟨fun i j => (isCar_ann (M := LMode d L (C × Spin))).anti _ _, fun i j => ?_⟩
    have h := (isCar_ann (M := LMode d L (C × Spin))).mixed (toL i) (toL j)
    simp only [toL_injective.eq_iff] at h
    exact h
  have hcard : Fintype.card (Finset (LMode d L (C × Spin))) = 2 ^ Fintype.card (Mode d L C) := by
    rw [Fintype.card_finset]
    congr 1
    rw [Fintype.card_congr (LMode.equivProd d L (C × Spin)),
      Fintype.card_congr (Mode.equivProd d L C)]
  obtain ⟨W, h1, h2, h⟩ := hcar.exists_isometry_ann hcard
  exact ⟨W, h1, h2, h⟩

variable {W : Matrix (Finset (LMode d L (C × Spin))) (Finset (Mode d L C)) ℂ} {h1 : Wᴴ * W = 1}
  {h2 : W * Wᴴ = 1}

theorem conj_cre (hW : ∀ m : Mode d L C, conjHom W h1 h2 (ann m) = ann (toL m)) (m : Mode d L C) :
    conjHom W h1 h2 (cre m) = cre (toL m) := by
  unfold cre
  rw [conjHom_adjoint, hW]

theorem conj_mem (hW : ∀ m : Mode d L C, conjHom W h1 h2 (ann m) = ann (toL m)) (x : Torus d L)
    {X : Op (Mode d L C)} (hX : X ∈ modeAlg (cellModes C {x})) :
    conjHom W h1 h2 X ∈ cellAlg x := by
  unfold modeAlg at hX
  induction hX using Algebra.adjoin_induction with
  | mem X h =>
    obtain ⟨⟨y, i, σ⟩, hy, hX⟩ := h
    have hy' : y = x := hy
    subst hy'
    rcases hX with rfl | rfl
    · rw [hW]
      exact Algebra.subset_adjoin ⟨(i, σ), Or.inl rfl⟩
    · rw [conj_cre hW]
      exact Algebra.subset_adjoin ⟨(i, σ), Or.inr rfl⟩
  | algebraMap r =>
    rw [AlgHomClass.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | add X Y _ _ hX hY =>
    rw [map_add]
    exact add_mem hX hY
  | mul X Y _ _ hX hY =>
    rw [map_mul]
    exact mul_mem hX hY

theorem conj_numAt (hW : ∀ m : Mode d L C, conjHom W h1 h2 (ann m) = ann (toL m))
    (x : Torus d L) : conjHom W h1 h2 (numAt d L C x) = cellNumber x := by
  unfold numAt cellNumber
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, hW, conj_cre hW]
  rfl

/-- The parity of a cell in the notation of Section 11. -/
theorem conj_cellPar (hW : ∀ m : Mode d L C, conjHom W h1 h2 (ann m) = ann (toL m))
    (S : CellData C) (x : Torus d L) :
    conjHom W h1 h2 (Exc.cellPar S x) = 1 - (2 : ℂ) • oddProj x := by
  classical
  let ι : Mode 0 1 C → LMode d L (C × Spin) := fun m => ⟨x, m.site, m.spin⟩
  have hfac : ∀ m : Mode 0 1 C, conjHom W h1 h2 (cellMap S x (1 - (2 : ℂ) • (cre m * ann m))) =
      ((eps x : ℤ) : ℂ) • ((1 : Op (LMode d L (C × Spin))) - (2 : ℂ) • (cre (ι m) * ann (ι m))) := by
    rintro ⟨y, i, σ⟩
    have hy : y = 0 := Subsingleton.elim _ _
    subst hy
    rw [map_sub, map_one, map_smul, map_mul]
    by_cases hx : eps x = 1
    · rw [cellMap_ann_of_even S hx, cellMap_cre_of_even S hx, map_sub, map_one, map_smul, map_mul,
        hW, conj_cre hW, hx]
      simp [ι, toL]
    · have hneg : eps x = -1 := (eps_eq_or x).resolve_left hx
      have key := (isCar_ann (M := LMode d L (C × Spin))).mixed (toL ⟨x, i, σ⟩) (toL ⟨x, i, σ⟩)
      rw [if_pos rfl] at key
      have key' : ann (toL ⟨x, i, σ⟩) * cre (toL ⟨x, i, σ⟩) =
          (1 : Op (LMode d L (C × Spin))) - cre (toL ⟨x, i, σ⟩) * ann (toL ⟨x, i, σ⟩) :=
        eq_sub_of_add_eq key
      rw [cellMap_ann_of_odd S hx, cellMap_cre_of_odd S hx, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul _ _ (c x i σ * cd x i σ), unit_sq, one_smul, map_sub, map_one, map_smul, map_mul, hW, conj_cre hW, key',
        hneg]
      simp only [ι, toL, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul,
        one_smul]
      module
  have hcard : (Finset.univ : Finset (Mode 0 1 C)).toList.length = 2 * Fintype.card C := by
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_congr (Mode.equivProd 0 1 C)]
    have hs : Fintype.card Spin = 2 := rfl
    simp [hs, mul_comm]
  have hlist : ∀ l : List (Mode 0 1 C), conjHom W h1 h2 (cellMap S x
      (l.map fun m => (1 : CellOp C) - (2 : ℂ) • (cre m * ann m)).prod) =
        ((eps x : ℤ) : ℂ) ^ l.length • ((l.map ι).map fun m =>
          (1 : Op (LMode d L (C × Spin))) - (2 : ℂ) • (cre m * ann m)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, ih, hfac, List.map_cons, List.map_cons,
        List.prod_cons, List.length_cons, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ']
  unfold Exc.cellPar
  rw [parity_eq_prod, hlist, hcard, pow_mul, sq, unit_sq, one_pow, one_smul, prod_number_eq]
  unfold oddProj
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
  congr 1
  funext s
  rw [List.map_map, Finset.prod_map_toList]
  have hprod : ∏ m : Mode 0 1 C, ((fun m => if m ∈ s then (-1 : ℂ) else 1) ∘ ι) m =
      (-1) ^ (s.filter fun m => m.cell = x).card := by
    simp only [Function.comp_apply]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    refine Finset.card_bij (fun m _ => ι m) ?_ ?_ ?_
    · intro m hm
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hm).2, rfl⟩
    · rintro ⟨y, i, σ⟩ - ⟨y', i', σ'⟩ - h
      simp only [ι, LMode.mk.injEq, Prod.mk.injEq, true_and] at h
      rw [h.1, h.2, Subsingleton.elim y y']
    · rintro ⟨y, i, σ⟩ hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
      have hy : y = x := hm2
      subst hy
      exact ⟨⟨0, i, σ⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm1⟩, rfl⟩
  rw [hprod]
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases Nat.even_or_odd (s.filter fun m => m.cell = x).card with h | h
  · rw [h.neg_one_pow, if_neg (Nat.not_odd_iff_even.2 h)]
    simp
  · rw [h.neg_one_pow, if_pos h]
    norm_num

end System

end FluxCells

end MeissnerFlux
