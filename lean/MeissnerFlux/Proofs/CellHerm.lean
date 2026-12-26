-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.ModeAlg
public import MeissnerFlux.Defs

/-!
# The Hamiltonian of a cell is self-adjoint on the Fock space of the lattice
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix Kronecker

/-! ### Two sets of modes on a product of Fock spaces -/

section Product

variable {M₀ M₁ : Type*} [Fintype M₀] [LinearOrder M₀] [Fintype M₁] [LinearOrder M₁]

private lemma parity_conjTranspose : (parity M₀)ᴴ = parity M₀ := by
  unfold parity
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  simp

private lemma parity_anti_ann (m : M₀) : parity M₀ * ann m + ann m * parity M₀ = 0 := by
  have key : parity M₀ * ann m * parity M₀ = -ann m := isOddOp_ann m
  have key' := congrArg (· * parity M₀) key
  simp only [Matrix.mul_assoc, parity_mul_parity, Matrix.mul_one, Matrix.neg_mul] at key'
  rw [key', neg_add_cancel]

private lemma parity_anti_annH (m : M₀) :
    parity M₀ * (ann m)ᴴ + (ann m)ᴴ * parity M₀ = 0 := by
  have key := congrArg Matrix.conjTranspose (parity_anti_ann m)
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    parity_conjTranspose, Matrix.conjTranspose_zero, add_comm] at key
  exact key

/-- The annihilation operators of two sets of modes on the product of the two Fock spaces. -/
private def prodAnn : M₀ ⊕ M₁ → Matrix (Finset M₀ × Finset M₁) (Finset M₀ × Finset M₁) ℂ
  | Sum.inl m => ann m ⊗ₖ (1 : Op M₁)
  | Sum.inr m => parity M₀ ⊗ₖ ann m

private lemma isCar_prodAnn : IsCar (prodAnn : M₀ ⊕ M₁ → _) := by
  constructor
  · rintro (i | i) (j | j)
    · simp only [prodAnn]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.add_kronecker,
        isCar_ann.anti, Matrix.zero_kronecker]
    · simp only [prodAnn]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        ← Matrix.add_kronecker, add_comm, parity_anti_ann, Matrix.zero_kronecker]
    · simp only [prodAnn]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        ← Matrix.add_kronecker, parity_anti_ann, Matrix.zero_kronecker]
    · simp only [prodAnn]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.kronecker_add,
        isCar_ann.anti, Matrix.kronecker_zero]
  · rintro (i | i) (j | j)
    · simp only [prodAnn, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.add_kronecker,
        isCar_ann.mixed, Matrix.one_mul]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]
    · simp only [prodAnn, Matrix.conjTranspose_kronecker, parity_conjTranspose]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        ← Matrix.add_kronecker, add_comm, parity_anti_ann, Matrix.zero_kronecker]
      simp
    · simp only [prodAnn, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        ← Matrix.add_kronecker, parity_anti_annH, Matrix.zero_kronecker]
      simp
    · simp only [prodAnn, Matrix.conjTranspose_kronecker, parity_conjTranspose]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.kronecker_add,
        isCar_ann.mixed, parity_mul_parity]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]

end Product

private lemma IsCar.comp_injective {ι κ n : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype n]
    [DecidableEq n] {a : ι → Matrix n n ℂ} (ha : IsCar a) {g : κ → ι}
    (hg : Function.Injective g) : IsCar fun k => a (g k) := by
  refine ⟨fun i j => ha.anti _ _, fun i j => ?_⟩
  rw [ha.mixed]
  simp only [hg.eq_iff]

/-! ### Polynomials and homomorphisms -/

private lemma CellPoly.map_eval {R R' : Type*} [Ring R] [Algebra ℝ R] [Ring R'] [Algebra ℝ R']
    (φ : R →ₐ[ℝ] R') {C : Type} (p : CellPoly C) (g : Letter C → R) :
    φ (p.eval g) = p.eval fun l => φ (g l) := by
  unfold CellPoly.eval
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [map_smul, map_list_prod, List.map_map]
  rfl

/-- The homomorphism `X ↦ Wᴴ (X ⊗ 1) W` for a unitary matrix `W`. -/
private noncomputable def dilate {n₀ n₁ n : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁]
    [DecidableEq n₁] [Fintype n] [DecidableEq n] (W : Matrix (n₀ × n₁) n ℂ) (hW : Wᴴ * W = 1)
    (hW' : W * Wᴴ = 1) : Matrix n₀ n₀ ℂ →ₐ[ℝ] Matrix n n ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun X => Wᴴ * (X ⊗ₖ (1 : Matrix n₁ n₁ ℂ)) * W
      map_add' := fun X Y => by
        rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X => by
        rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    (by
      change Wᴴ * ((1 : Matrix n₀ n₀ ℂ) ⊗ₖ (1 : Matrix n₁ n₁ ℂ)) * W = 1
      rw [Matrix.one_kronecker_one, Matrix.mul_one, hW])
    (fun X Y => by
      change Wᴴ * ((X * Y) ⊗ₖ (1 : Matrix n₁ n₁ ℂ)) * W =
        Wᴴ * (X ⊗ₖ (1 : Matrix n₁ n₁ ℂ)) * W * (Wᴴ * (Y ⊗ₖ (1 : Matrix n₁ n₁ ℂ)) * W)
      calc Wᴴ * ((X * Y) ⊗ₖ (1 : Matrix n₁ n₁ ℂ)) * W
          = Wᴴ * (X ⊗ₖ (1 : Matrix n₁ n₁ ℂ) * (Y ⊗ₖ (1 : Matrix n₁ n₁ ℂ))) * W := by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        _ = Wᴴ * (X ⊗ₖ (1 : Matrix n₁ n₁ ℂ)) * (W * Wᴴ) * (Y ⊗ₖ (1 : Matrix n₁ n₁ ℂ)) * W := by
            rw [hW', Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc])

private lemma dilate_apply {n₀ n₁ n : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁]
    [DecidableEq n₁] [Fintype n] [DecidableEq n] (W : Matrix (n₀ × n₁) n ℂ) (hW : Wᴴ * W = 1)
    (hW' : W * Wᴴ = 1) (X : Matrix n₀ n₀ ℂ) :
    dilate W hW hW' X = Wᴴ * (X ⊗ₖ (1 : Matrix n₁ n₁ ℂ)) * W := rfl

private lemma dilate_conjTranspose {n₀ n₁ n : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁]
    [DecidableEq n₁] [Fintype n] [DecidableEq n] (W : Matrix (n₀ × n₁) n ℂ) (hW : Wᴴ * W = 1)
    (hW' : W * Wᴴ = 1) (X : Matrix n₀ n₀ ℂ) :
    dilate W hW hW' Xᴴ = (dilate W hW hW' X)ᴴ := by
  rw [dilate_apply, dilate_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- For every splitting of the modes into two sets, a family with the canonical anticommutation
relations gives a homomorphism from the operators on the Fock space of the first set. -/
private lemma IsCar.exists_algHom {M M₀ M₁ n : Type*} [Fintype M] [LinearOrder M] [Fintype M₀]
    [LinearOrder M₀] [Fintype M₁] [LinearOrder M₁] [Fintype n] [DecidableEq n]
    {B : M → Matrix n n ℂ} (hB : IsCar B) (hn : Fintype.card n = 2 ^ Fintype.card M)
    (e : M ≃ M₀ ⊕ M₁) :
    ∃ φ : Op M₀ →ₐ[ℝ] Matrix n n ℂ, (∀ X, φ Xᴴ = (φ X)ᴴ) ∧
      ∀ m m₀, e m = Sum.inl m₀ → φ (ann m₀) = B m := by
  have hb : IsCar fun m : M => prodAnn (e m) := isCar_prodAnn.comp_injective e.injective
  have hcard : Fintype.card (Finset M₀ × Finset M₁) = 2 ^ Fintype.card M := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_finset, ← pow_add,
      ← Fintype.card_sum, Fintype.card_congr e]
  obtain ⟨W, hW, hW', hWB⟩ := hB.exists_unitary hb hn hcard
  refine ⟨dilate W hW hW', dilate_conjTranspose W hW hW', fun m m₀ hm => ?_⟩
  have key : W * B m * Wᴴ = ann m₀ ⊗ₖ (1 : Op M₁) := by
    rw [hWB, hm]
    rfl
  rw [dilate_apply, ← key]
  calc Wᴴ * (W * B m * Wᴴ) * W = (Wᴴ * W) * B m * (Wᴴ * W) := by
        simp only [Matrix.mul_assoc]
    _ = B m := by rw [hW, Matrix.one_mul, Matrix.mul_one]

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-! ### The modes of one cell and the other modes -/

open Classical in
/-- The modes of the cell `x` and the modes of the other cells. -/
private noncomputable def splitMode (x : Torus d L) :
    Mode d L C ≃ Mode 0 1 C ⊕ {m : Mode d L C // m.cell ≠ x} where
  toFun m := if h : m.cell = x then Sum.inl ⟨0, m.site, m.spin⟩ else Sum.inr ⟨m, h⟩
  invFun := Sum.elim (fun m => ⟨x, m.site, m.spin⟩) (fun m => m.1)
  left_inv m := by
    by_cases h : m.cell = x
    · subst h
      simp
    · simp [h]
  right_inv m := by
    rcases m with m | m
    · obtain ⟨y, i, σ⟩ := m
      simp [Subsingleton.elim y 0]
    · simp [m.2]

private lemma splitMode_cell (x : Torus d L) (i : C) (σ : Spin) :
    splitMode x ⟨x, i, σ⟩ = Sum.inl ⟨0, i, σ⟩ := by
  simp [splitMode]

/-- A polynomial that is self-adjoint in the operators of one cell on its own Fock space is
self-adjoint in the operators of the cell `x` of every family with the canonical anticommutation
relations. -/
theorem IsCar.eval_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {B : Mode d L C → Matrix n n ℂ} (hB : IsCar B)
    (hn : Fintype.card n = 2 ^ Fintype.card (Mode d L C)) (x : Torus d L) (p : CellPoly C)
    (hp : (p.eval singleCell).IsHermitian) :
    (p.eval fun l : Letter C =>
      if l.2.2 then (B ⟨x, l.1, l.2.1⟩)ᴴ else B ⟨x, l.1, l.2.1⟩).IsHermitian := by
  obtain ⟨φ,hφ, hann⟩ := hB.exists_algHom hn (splitMode x)
  have hletter : (fun l : Letter C =>
      if l.2.2 then (B ⟨x, l.1, l.2.1⟩)ᴴ else B ⟨x, l.1, l.2.1⟩) =
      fun l => φ (singleCell l) := by
    funext l
    unfold singleCell
    split_ifs
    · rw [cre, hφ, hann _ _ (splitMode_cell x l.1 l.2.1)]
    · rw [hann _ _ (splitMode_cell x l.1 l.2.1)]
  rw [hletter, ← CellPoly.map_eval φ p singleCell, Matrix.IsHermitian, ← hφ, hp.eq]

/-! ### The exchange of particles and holes -/

private lemma kappa_mul_self (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

private lemma star_kappa (u : ℤˣ) : star ((u : ℤ) : ℂ) = ((u : ℤ) : ℂ) := by
  simp

private lemma isCar_smul_cre {M : Type*} [Fintype M] [LinearOrder M] (u : M → ℤˣ) :
    IsCar fun m : M => ((u m : ℤ) : ℂ) • cre m := by
  constructor
  · intro i j
    have key := congrArg Matrix.conjTranspose (isCar_ann.anti j i)
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_zero] at key
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm ((u j : ℤ) : ℂ), ← smul_add, cre, cre, key, smul_zero]
  · intro i j
    have key := isCar_ann.mixed j i
    simp only [Matrix.conjTranspose_smul, star_kappa, cre, Matrix.conjTranspose_conjTranspose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm ((u j : ℤ) : ℂ), ← smul_add, add_comm, key]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, kappa_mul_self, one_smul]
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), smul_zero]

/-- The Hamiltonian `H_x` is self-adjoint. -/
theorem cellHam_isHermitian (S : CellData C) (x : Torus d L) : (cellHam S x).IsHermitian := by
  have hcard : Fintype.card (Finset (Mode d L C)) = 2 ^ Fintype.card (Mode d L C) :=
    Fintype.card_finset
  unfold cellHam
  by_cases hx : eps x = 1
  · have hletter : cellLetter S x = fun l : Letter C =>
        if l.2.2 then (ann (⟨x, l.1, l.2.1⟩ : Mode d L C))ᴴ else ann ⟨x, l.1, l.2.1⟩ := by
      funext l
      rw [cellLetter, ite_eq_left hx]
      rfl
    rw [hletter]
    exact isCar_ann.eval_isHermitian hcard x S.ham S.ham_selfAdjoint
  · have hletter : cellLetter S x = fun l : Letter C =>
        if l.2.2 then (((S.kappa l.1 : ℤ) : ℂ) • cre (⟨x, l.1, l.2.1⟩ : Mode d L C))ᴴ
        else ((S.kappa l.1 : ℤ) : ℂ) • cre ⟨x, l.1, l.2.1⟩ := by
      funext l
      rw [cellLetter, ite_eq_right hx]
      split_ifs
      · rw [Matrix.conjTranspose_smul, star_kappa, cre, Matrix.conjTranspose_conjTranspose]
      · rfl
    rw [hletter]
    exact (isCar_smul_cre fun m : Mode d L C => S.kappa m.site).eval_isHermitian hcard x S.ham
      S.ham_selfAdjoint

/-! ### The homomorphism over the complex numbers -/

/-- The homomorphism `X ↦ Wᴴ (X ⊗ 1) W` for a unitary matrix `W`, as a homomorphism of
`*`-algebras over `ℂ`. -/
private noncomputable def dilateStar {n₀ n₁ n : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁]
    [DecidableEq n₁] [Fintype n] [DecidableEq n] (W : Matrix (n₀ × n₁) n ℂ) (hW : Wᴴ * W = 1)
    (hW' : W * Wᴴ = 1) : Matrix n₀ n₀ ℂ →⋆ₐ[ℂ] Matrix n n ℂ where
  toFun := dilate W hW hW'
  map_one' := map_one _
  map_mul' := map_mul _
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' r := by
    change dilate W hW hW' (algebraMap ℂ (Matrix n₀ n₀ ℂ) r) = algebraMap ℂ (Matrix n n ℂ) r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, dilate_apply,
      Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hW]
  map_star' X := dilate_conjTranspose W hW hW' X

private lemma dilateStar_apply {n₀ n₁ n : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁]
    [DecidableEq n₁] [Fintype n] [DecidableEq n] (W : Matrix (n₀ × n₁) n ℂ) (hW : Wᴴ * W = 1)
    (hW' : W * Wᴴ = 1) (X : Matrix n₀ n₀ ℂ) :
    dilateStar W hW hW' X = Wᴴ * (X ⊗ₖ (1 : Matrix n₁ n₁ ℂ)) * W := rfl

private lemma trace_dilateStar {n₀ n₁ n : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁]
    [DecidableEq n₁] [Fintype n] [DecidableEq n] (W : Matrix (n₀ × n₁) n ℂ) (hW : Wᴴ * W = 1)
    (hW' : W * Wᴴ = 1) (X : Matrix n₀ n₀ ℂ) :
    (dilateStar W hW hW' X).trace = X.trace * Fintype.card n₁ := by
  rw [dilateStar_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW', Matrix.one_mul,
    Matrix.trace_kronecker, Matrix.trace_one]

private lemma IsCar.exists_starAlgHom_split {M M₀ M₁ n : Type*} [Fintype M] [LinearOrder M]
    [Fintype M₀] [LinearOrder M₀] [Fintype M₁] [LinearOrder M₁] [Fintype n] [DecidableEq n]
    {B : M → Matrix n n ℂ} (hB : IsCar B) (hn : Fintype.card n = 2 ^ Fintype.card M)
    (e : M ≃ M₀ ⊕ M₁) :
    ∃ φ : Op M₀ →⋆ₐ[ℂ] Matrix n n ℂ, (∀ m m₀, e m = Sum.inl m₀ → φ (ann m₀) = B m) ∧
      ∀ X, (φ X).trace * 2 ^ Fintype.card M₀ = X.trace * 2 ^ Fintype.card M := by
  have hb : IsCar fun m : M => prodAnn (e m) := isCar_prodAnn.comp_injective e.injective
  have hmodes : Fintype.card M₀ + Fintype.card M₁ = Fintype.card M := by
    rw [← Fintype.card_sum, Fintype.card_congr e]
  have hcard : Fintype.card (Finset M₀ × Finset M₁) = 2 ^ Fintype.card M := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_finset, ← pow_add, hmodes]
  obtain ⟨W, hW, hW', hWB⟩ := hB.exists_unitary hb hn hcard
  refine ⟨dilateStar W hW hW', fun m m₀ hm => ?_, fun X => ?_⟩
  · have key : W * B m * Wᴴ = ann m₀ ⊗ₖ (1 : Op M₁) := by
      rw [hWB, hm]
      rfl
    rw [dilateStar_apply, ← key]
    calc Wᴴ * (W * B m * Wᴴ) * W = (Wᴴ * W) * B m * (Wᴴ * W) := by
          simp only [Matrix.mul_assoc]
      _ = B m := by rw [hW, Matrix.one_mul, Matrix.mul_one]
  · rw [trace_dilateStar, Fintype.card_finset, ← hmodes, pow_add]
    push_cast
    ring

/-- A family `B` with the canonical anticommutation relations on the modes of the lattice gives
for every cell `x` a homomorphism of `*`-algebras from the operators of one cell, and this
homomorphism keeps the normalized trace. -/
theorem IsCar.exists_starAlgHom {n : Type*} [Fintype n] [DecidableEq n]
    {B : Mode d L C → Matrix n n ℂ} (hB : IsCar B)
    (hn : Fintype.card n = 2 ^ Fintype.card (Mode d L C)) (x : Torus d L) :
    ∃ φ : Op (Mode 0 1 C) →⋆ₐ[ℂ] Matrix n n ℂ, (∀ i σ, φ (ann ⟨0, i, σ⟩) = B ⟨x, i, σ⟩) ∧
      ∀ X, (φ X).trace * 2 ^ Fintype.card (Mode 0 1 C) =
        X.trace * 2 ^ Fintype.card (Mode d L C) := by
  obtain ⟨φ, hφ, htr⟩ := hB.exists_starAlgHom_split hn (splitMode x)
  exact ⟨φ, fun i σ => hφ _ _ (splitMode_cell x i σ), htr⟩

/-- The homomorphism of the cell `x`: it maps the letters of one cell to the letters of the cell
`x`. -/
theorem exists_cellStarHom (S : CellData C) (x : Torus d L) :
    ∃ φ : Op (Mode 0 1 C) →⋆ₐ[ℂ] Op (Mode d L C),
      (∀ l : Letter C, φ (singleCell l) = cellLetter S x l) ∧
      ∀ X, (φ X).trace * 2 ^ Fintype.card (Mode 0 1 C) =
        X.trace * 2 ^ Fintype.card (Mode d L C) := by
  have hcard : Fintype.card (Finset (Mode d L C)) = 2 ^ Fintype.card (Mode d L C) :=
    Fintype.card_finset
  by_cases hx : eps x = 1
  · obtain ⟨φ, hφ, htr⟩ := isCar_ann.exists_starAlgHom hcard x
    refine ⟨φ, fun l => ?_, htr⟩
    rw [cellLetter, ite_eq_left hx, singleCell]
    split_ifs
    · rw [cre, ← Matrix.star_eq_conjTranspose, map_star, hφ]
      rfl
    · exact hφ _ _
  · obtain ⟨φ, hφ, htr⟩ :=
      (isCar_smul_cre fun m : Mode d L C => S.kappa m.site).exists_starAlgHom hcard x
    refine ⟨φ, fun l => ?_, htr⟩
    rw [cellLetter, ite_eq_right hx, singleCell]
    split_ifs
    · rw [cre, ← Matrix.star_eq_conjTranspose, map_star, hφ, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_smul, star_kappa, cre, Matrix.conjTranspose_conjTranspose]
    · exact hφ _ _

/-- A homomorphism over the complex numbers maps the value of a polynomial to the value of the
polynomial at the images of the letters. -/
theorem map_cellPoly_eval {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] (φ : Matrix n n ℂ →⋆ₐ[ℂ] Matrix n' n' ℂ) (p : CellPoly C)
    (g : Letter C → Matrix n n ℂ) : φ (p.eval g) = p.eval fun l => φ (g l) :=
  CellPoly.map_eval (φ.toAlgHom.restrictScalars ℝ) p g

end MeissnerFlux
