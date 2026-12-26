-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.GoodCell
public import MeissnerFlux.Proofs.RPFinal
public import MeissnerFlux.Proofs.CellMapGen
public import MeissnerFlux.Proofs.CellHerm

/-!
# The operators of one cell inside of the lattice

For each cell `x` there is a homomorphism of `*`-algebras from the operators on the Fock space of
one cell to the operators on the Fock space of the lattice. In an even cell it maps the operators
`c_i` to `c_{xi}`, in an odd cell to `κ_i c†_{xi}`. So it maps the Hamiltonian `𝔥` to `H_x`.
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

theorem exists_cellMap (S : CellData C) (x : Torus d L) :
    ∃ φ : CellOp C →⋆ₐ[ℂ] Op (Mode d L C), ∀ l : Letter C, φ (singleCell l) = cellLetter S x l := by
  obtain ⟨φ, hφ, _⟩ := exists_cellStarHom S x
  exact ⟨φ, hφ⟩

/-- The operators of one cell as operators of the cell `x` of the lattice. -/
noncomputable def cellMap (S : CellData C) (x : Torus d L) : CellOp C →⋆ₐ[ℂ] Op (Mode d L C) :=
  (exists_cellMap S x).choose

theorem cellMap_letter (S : CellData C) (x : Torus d L) (l : Letter C) :
    cellMap S x (singleCell l) = cellLetter S x l := (exists_cellMap S x).choose_spec l

/-- The map is the only homomorphism with these values at the letters. -/
theorem eq_cellMap (S : CellData C) (x : Torus d L) {φ : CellOp C →⋆ₐ[ℂ] Op (Mode d L C)}
    (h : ∀ l : Letter C, φ (singleCell l) = cellLetter S x l) : φ = cellMap S x :=
  DFunLike.ext _ _ fun X => DFunLike.congr_fun
    (singleCell_hom_ext (φ := φ.toAlgHom) (ψ := (cellMap S x).toAlgHom) fun l =>
      (h l).trans (cellMap_letter S x l).symm) X

/-- The map keeps the normalized trace. -/
theorem trace_cellMap (S : CellData C) (x : Torus d L) (X : CellOp C) :
    (cellMap S x X).trace * 2 ^ Fintype.card (Mode 0 1 C) =
      X.trace * 2 ^ Fintype.card (Mode d L C) := by
  obtain ⟨φ, hφ, htr⟩ := exists_cellStarHom S x
  rw [← eq_cellMap S x hφ]
  exact htr X

/-- The map depends only on the signs `κ`. -/
theorem cellMap_congr {S S' : CellData C} (h : S.kappa = S'.kappa) (x : Torus d L) :
    cellMap S x = cellMap S' x := by
  refine eq_cellMap S' x fun l => ?_
  rw [cellMap_letter, cellLetter, cellLetter, h]

theorem cellMap_mem (S : CellData C) (x : Torus d L) (X : CellOp C) :
    cellMap S x X ∈ modeAlg (cellModes C {x}) := by
  induction X using singleCell_induction with
  | letter l =>
    rw [cellMap_letter]
    exact cellLetter_mem S (Set.mem_singleton x) l
  | scalar r =>
    rw [AlgHomClass.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | add X Y hX hY =>
    rw [map_add]
    exact add_mem hX hY
  | mul X Y hX hY =>
    rw [map_mul]
    exact mul_mem hX hY

private lemma parity_conj_algebraMap {M : Type*} [Fintype M] [LinearOrder M] (r : ℂ) :
    parity M * algebraMap ℂ (Op M) r * parity M = algebraMap ℂ (Op M) r := by
  rw [← Algebra.commutes, Matrix.mul_assoc, parity_mul_parity, Matrix.mul_one]

private lemma isOddOp_singleCell (l : Letter C) : IsOddOp (singleCell l) := by
  unfold singleCell
  split_ifs
  · exact isOddOp_cre _
  · exact isOddOp_ann _

/-- The map respects the grading. -/
theorem cellMap_parity_conj (S : CellData C) (x : Torus d L) (X : CellOp C) :
    parity _ * cellMap S x X * parity _ = cellMap S x (parity _ * X * parity _) := by
  induction X using singleCell_induction with
  | letter l =>
    have h1 : parity _ * cellLetter S x l * parity _ = -cellLetter S x l :=
      isOddOp_cellLetter S x l
    have h2 : parity _ * singleCell l * parity _ = -singleCell l := isOddOp_singleCell l
    rw [h2, map_neg, cellMap_letter, h1]
  | scalar r => rw [parity_conj_algebraMap, AlgHomClass.commutes, parity_conj_algebraMap]
  | add X Y hX hY =>
    rw [map_add, Matrix.mul_add, Matrix.add_mul, hX, hY, Matrix.mul_add, Matrix.add_mul, map_add]
  | mul X Y hX hY => rw [map_mul, parity_conj_mul, hX, hY, ← map_mul, ← parity_conj_mul]

theorem cellMap_even (S : CellData C) (x : Torus d L) {X : CellOp C} (hX : IsEvenOp X) :
    IsEvenOp (cellMap S x X) := by
  unfold IsEvenOp at *
  rw [cellMap_parity_conj, hX]

theorem cellMap_odd (S : CellData C) (x : Torus d L) {X : CellOp C} (hX : IsOddOp X) :
    IsOddOp (cellMap S x X) := by
  unfold IsOddOp at *
  rw [cellMap_parity_conj, hX, map_neg]

theorem cellMap_injective (S : CellData C) (x : Torus d L) :
    Function.Injective (cellMap S x) :=
  RingHom.injective (cellMap S x : CellOp C →+* Op (Mode d L C))

theorem norm_cellMap (S : CellData C) (x : Torus d L) (X : CellOp C) :
    ‖cellMap S x X‖ = ‖X‖ :=
  NonUnitalStarAlgHom.norm_map (cellMap S x) (cellMap_injective S x) X

theorem cellMap_posSemidef (S : CellData C) (x : Torus d L) {X : CellOp C} (hX : X.PosSemidef) :
    (cellMap S x X).PosSemidef := by
  obtain ⟨B, rfl⟩ : ∃ B : CellOp C, X = star B * B := by
    open scoped MatrixOrder in
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hX.nonneg
  rw [map_mul, map_star]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem cellMap_exp (S : CellData C) (x : Torus d L) (X : CellOp C) :
    cellMap S x (NormedSpace.exp X) = NormedSpace.exp (cellMap S x X) := by
  let _ : NormedAlgebra ℚ (CellOp C) := NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (Op (Mode d L C)) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (cellMap S x)
    ((cellMap S x).toAlgHom.toLinearMap.continuous_of_finiteDimensional) X

/-- Every operator of the cell `x` comes from an operator of one cell. -/
theorem exists_cellMap_eq (S : CellData C) (x : Torus d L) {Y : Op (Mode d L C)}
    (hY : Y ∈ modeAlg (cellModes C {x})) : ∃ X : CellOp C, cellMap S x X = Y := by
  unfold modeAlg at hY
  induction hY using Algebra.adjoin_induction with
  | mem Y hY =>
    obtain ⟨⟨y, i, σ⟩, hy, hY⟩ := hY
    obtain rfl : y = x := hy
    by_cases hx : eps y = 1
    · rcases hY with rfl | rfl
      · refine ⟨singleCell (i, σ, false), ?_⟩
        rw [cellMap_letter, cellLetter, ite_eq_left hx]
        rfl
      · refine ⟨singleCell (i, σ, true), ?_⟩
        rw [cellMap_letter, cellLetter, ite_eq_left hx]
        rfl
    · rcases hY with rfl | rfl
      · refine ⟨((S.kappa i : ℤ) : ℂ) • singleCell (i, σ, true), ?_⟩
        rw [map_smul, cellMap_letter, cellLetter, ite_eq_right hx, smul_smul, unit_sq, one_smul]
        rfl
      · refine ⟨((S.kappa i : ℤ) : ℂ) • singleCell (i, σ, false), ?_⟩
        rw [map_smul, cellMap_letter, cellLetter, ite_eq_right hx, smul_smul, unit_sq, one_smul]
        rfl
  | algebraMap r => exact ⟨algebraMap ℂ _ r, AlgHomClass.commutes _ r⟩
  | add Y Z _ _ hY hZ =>
    obtain ⟨X, rfl⟩ := hY
    obtain ⟨X', rfl⟩ := hZ
    exact ⟨X + X', map_add _ _ _⟩
  | mul Y Z _ _ hY hZ =>
    obtain ⟨X, rfl⟩ := hY
    obtain ⟨X', rfl⟩ := hZ
    exact ⟨X * X', map_mul _ _ _⟩

theorem cellHam_eq_cellMap (S : CellData C) (x : Torus d L) :
    cellHam S x = cellMap S x (cellMatrix S) := by
  rw [cellMatrix, map_cellPoly_eval, cellHam]
  congr 1
  funext l
  exact (cellMap_letter S x l).symm

/-- The images of the operators of an even cell. -/
theorem cellMap_ann_of_even (S : CellData C) {x : Torus d L} (hx : eps x = 1) (i : C) (σ : Spin) :
    cellMap S x (ann ⟨0, i, σ⟩) = c x i σ := by
  have h := cellMap_letter S x (i, σ, false)
  rw [cellLetter, ite_eq_left hx] at h
  exact h

theorem cellMap_cre_of_even (S : CellData C) {x : Torus d L} (hx : eps x = 1) (i : C) (σ : Spin) :
    cellMap S x (cre ⟨0, i, σ⟩) = cd x i σ := by
  have h := cellMap_letter S x (i, σ, true)
  rw [cellLetter, ite_eq_left hx] at h
  exact h

/-- The images of the operators of an odd cell. -/
theorem cellMap_ann_of_odd (S : CellData C) {x : Torus d L} (hx : eps x ≠ 1) (i : C) (σ : Spin) :
    cellMap S x (ann ⟨0, i, σ⟩) = ((S.kappa i : ℤ) : ℂ) • cd x i σ := by
  have h := cellMap_letter S x (i, σ, false)
  rw [cellLetter, ite_eq_right hx] at h
  exact h

theorem cellMap_cre_of_odd (S : CellData C) {x : Torus d L} (hx : eps x ≠ 1) (i : C) (σ : Spin) :
    cellMap S x (cre ⟨0, i, σ⟩) = ((S.kappa i : ℤ) : ℂ) • c x i σ := by
  have h := cellMap_letter S x (i, σ, true)
  rw [cellLetter, ite_eq_right hx] at h
  exact h

private lemma cellMap_conjTranspose (S : CellData C) (x : Torus d L) (X : CellOp C) :
    cellMap S x Xᴴ = (cellMap S x X)ᴴ := map_star (cellMap S x) X

/-- The image of the pair operator: `Δ_x` in an even cell, `Δ_x†` in an odd cell. -/
theorem cellMap_pair_of_even (S : CellData C) {x : Torus d L} (hx : eps x = 1) :
    cellMap S x (cellPair S) = pairOp S x := by
  simp only [cellPair, pairOp, map_sum, map_smul, map_mul, cellMap_ann_of_even S hx]

theorem cellMap_pair_of_odd (S : CellData C) {x : Torus d L} (hx : eps x ≠ 1) :
    cellMap S x (cellPair S) = (pairOp S x)ᴴ := by
  simp only [cellPair, pairOp, map_sum, map_smul, map_mul, cellMap_ann_of_odd S hx,
    Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hik : S.kappa i = S.kappa k
  · rw [S.f_eq_zero i k hik]
    simp
  · have hprod : ((S.kappa i : ℤ) : ℂ) • cd x i Spin.up * ((S.kappa k : ℤ) : ℂ) • cd x k Spin.down =
        (c x i Spin.up * c x k Spin.down)ᴴ := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, kappa_mul_of_ne hik, cre_mul_cre_eq,
        neg_smul, one_smul, neg_neg]
    rw [hprod, Matrix.conjTranspose_smul]
    simp

omit [NeZero d] in
theorem pairField_eq_pairOp (S : CellData C) (x : Torus d L) :
    pairField S x = ((eps x : ℤ) : ℂ) • (pairOp S x + (pairOp S x)ᴴ) := by
  simp only [pairField, pairOp, Matrix.conjTranspose_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_smul, smul_add]
  simp

/-- The pair field is the image of `Δ + Δ†` with the sign of the cell. -/
theorem pairField_eq_cellMap (S : CellData C) (x : Torus d L) :
    pairField S x = ((eps x : ℤ) : ℂ) • cellMap S x (cellPair S + (cellPair S)ᴴ) := by
  rw [pairField_eq_pairOp, map_add, cellMap_conjTranspose]
  by_cases hx : eps x = 1
  · rw [cellMap_pair_of_even S hx]
  · rw [cellMap_pair_of_odd S hx, Matrix.conjTranspose_conjTranspose, add_comm]

/-- The number of electrons in a cell, counted from half filling, changes its sign in the odd
cells. -/
theorem cellMap_num (S : CellData C) (x : Torus d L) :
    cellMap S x (cellNum C - (Fintype.card C : ℂ) • 1) =
      ((eps x : ℤ) : ℂ) • (∑ i : C, ∑ σ : Spin, cd x i σ * c x i σ - (Fintype.card C : ℂ) • 1) := by
  rw [cellNum, sum_singleCell_mode, map_sub, map_smul, map_one]
  simp only [map_sum, map_mul]
  by_cases hx : eps x = 1
  · simp only [cellMap_ann_of_even S hx, cellMap_cre_of_even S hx, hx, Units.val_one,
      Int.cast_one, one_smul]
  · have hneg : eps x = -1 := (eps_eq_or x).resolve_left hx
    have hterm : ∀ (i : C) (σ : Spin),
        cellMap S x (cre ⟨0, i, σ⟩) * cellMap S x (ann ⟨0, i, σ⟩) = 1 - cd x i σ * c x i σ := by
      intro i σ
      have key := (isCar_ann (M := Mode d L C)).mixed ⟨x, i, σ⟩ ⟨x, i, σ⟩
      rw [ite_eq_left rfl] at key
      rw [cellMap_ann_of_odd S hx, cellMap_cre_of_odd S hx, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, unit_sq, one_smul]
      exact eq_sub_of_add_eq key
    have hcard : ∑ _i : C, ∑ _σ : Spin, (1 : Op (Mode d L C)) =
        (Fintype.card C : ℂ) • 1 + (Fintype.card C : ℂ) • 1 := by
      rw [Finset.sum_congr rfl fun i _ => spin_sum fun _ => (1 : Op (Mode d L C)),
        Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_add]
    simp only [hterm, Finset.sum_sub_distrib, hcard, hneg, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_smul, one_smul]
    abel

/-- An even operator of one cell commutes with every operator of the other cells. -/
theorem cellMap_commute (S : CellData C) {x : Torus d L} {X : CellOp C} (hX : IsEvenOp X)
    {P : Set (Torus d L)} (hxP : x ∉ P) {Y : Op (Mode d L C)} (hY : Y ∈ modeAlg (cellModes C P)) :
    Commute (cellMap S x X) Y := by
  have hsub : cellModes C P ⊆ (cellModes C {x})ᶜ := fun m (hm : m.cell ∈ P) (hmx : m.cell = x) =>
    hxP (hmx ▸ hm)
  exact commute_of_even (cellMap_mem S x X) (modeAlg_mono hsub hY) (cellMap_even S x hX)

/-- A product of operators of the cells in a list belongs to these cells. -/
theorem list_prod_cellMap_mem (S : CellData C) (X : Torus d L → CellOp C) (l : List (Torus d L)) :
    (l.map fun x => cellMap S x (X x)).prod ∈ modeAlg (cellModes C {x | x ∈ l}) := by
  refine list_prod_mem fun Y hY => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hY
  refine modeAlg_mono ?_ (cellMap_mem S x (X x))
  rintro m (hm : m.cell = x)
  change m.cell ∈ l
  rwa [hm]

private lemma trace_list_prod_cellMap (S : CellData C) (X : Torus d L → CellOp C)
    (l : List (Torus d L)) (hl : l.Nodup) :
    (l.map fun x => cellMap S x (X x)).prod.trace *
        (2 ^ Fintype.card (Mode 0 1 C)) ^ l.length =
      (l.map fun x => (X x).trace).prod * 2 ^ Fintype.card (Mode d L C) := by
  induction l with
  | nil => simp [Matrix.trace_one]
  | cons x l ih =>
    obtain ⟨hxl, hl⟩ := List.nodup_cons.1 hl
    have hsub : cellModes C {y | y ∈ l} ⊆ (cellModes C {x})ᶜ :=
      fun m (hm : m.cell ∈ l) (hmx : m.cell = x) => hxl (hmx ▸ hm)
    have hmul := trace_mul_of_disjoint (cellMap_mem S x (X x))
      (modeAlg_mono hsub (list_prod_cellMap_mem S X l))
    have hx := trace_cellMap S x (X x)
    have hne : (2 : ℂ) ^ Fintype.card (Mode d L C) ≠ 0 := by positivity
    refine mul_right_cancel₀ hne ?_
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    linear_combination (2 ^ Fintype.card (Mode 0 1 C)) ^ l.length *
      2 ^ Fintype.card (Mode 0 1 C) * hmul +
      (l.map fun y => cellMap S y (X y)).prod.trace *
        (2 ^ Fintype.card (Mode 0 1 C)) ^ l.length * hx +
      (X x).trace * 2 ^ Fintype.card (Mode d L C) * ih hl

omit [NeZero d] in
private lemma card_mode_eq :
    Fintype.card (Mode d L C) = Fintype.card (Mode 0 1 C) * Fintype.card (Torus d L) := by
  have hone : Fintype.card (Mode 0 1 C) = Fintype.card (C × Spin) := by
    rw [Fintype.card_congr (Mode.equivProd 0 1 C), Fintype.card_prod, Fintype.card_unique, one_mul]
  rw [hone, Fintype.card_congr (Mode.equivProd d L C), Fintype.card_prod, mul_comm]

/-- The trace of a product of even operators, one for each cell, is the product of the traces. -/
theorem trace_prod_cellMap (S : CellData C) (X : Torus d L → CellOp C)
    (hX : ∀ x, IsEvenOp (X x)) :
    ((Finset.univ : Finset (Torus d L)).toList.map fun x => cellMap S x (X x)).prod.trace =
      ∏ x, (X x).trace := by
  have key := trace_list_prod_cellMap S X _ (Finset.nodup_toList Finset.univ)
  rw [Finset.length_toList, Finset.card_univ, ← pow_mul, ← card_mode_eq,
    Finset.prod_map_toList] at key
  exact mul_right_cancel₀ (by positivity) key

/-- The number of electrons in the whole lattice. -/
noncomputable def totalNum (d L : ℕ) [NeZero L] (C : Type) [Fintype C] : Op (Mode d L C) :=
  ∑ m, cre m * ann m

end MeissnerFlux
