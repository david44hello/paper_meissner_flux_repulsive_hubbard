-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.CellExistsVec
public import MeissnerFlux.Proofs.CellExistsTens
public import MeissnerFlux.Proofs.CellMapGen

/-!
# The cell as a product of rings

On the tensor product of the Fock spaces of the `m` rings the Hamiltonian of a cell is the sum of
the Hamiltonians of the rings and of the hopping between the rings.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix

namespace CellRing

/-- The modes of one ring. -/
abbrev RMode : Type := Mode 0 1 (HSite 1)

/-- The basis of the product of the Fock spaces of the rings. -/
abbrev KIdx (m : ℕ) : Type := ZMod m → Finset RMode

/-- The mode `(r, σ)` of a ring. -/
def rm (r : ZMod 4) (σ : Spin) : RMode := ⟨0, (r, 0), σ⟩

theorem sum_rmode {R : Type*} [AddCommMonoid R] (g : RMode → R) :
    ∑ j, g j = ∑ r : ZMod 4, ∑ σ : Spin, g (rm r σ) := by
  rw [sum_singleCell_mode, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_unique]
  rfl

theorem rmode_eq (j : RMode) : j = rm j.site.1 j.spin := by
  obtain ⟨y, ⟨r, s⟩, σ⟩ := j
  rw [rm, Subsingleton.elim y 0, Subsingleton.elim s 0]

variable {m : ℕ} [NeZero m]

theorem sum_mode {R : Type*} [AddCommMonoid R] (g : Mode 0 1 (HSite m) → R) :
    ∑ j, g j = ∑ a : ZMod m, ∑ r : ZMod 4, ∑ σ : Spin, g ⟨0, (r, a), σ⟩ := by
  rw [sum_singleCell_mode, Fintype.sum_prod_type_right]

/-- An operator of one ring at the place `a`, with its string. -/
noncomputable abbrev Bf (a : ZMod m) (x : Op RMode) : Matrix (KIdx m) (KIdx m) ℂ :=
  fer ZMod.val (parity RMode) a x

theorem parity_isHermitian {M : Type*} [Fintype M] [LinearOrder M] : (parity M)ᴴ = parity M := by
  unfold parity
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  simp

theorem parity_mul_of_odd {M : Type*} [Fintype M] [LinearOrder M] {X : Op M} (hX : IsOddOp X) :
    parity M * X = -(X * parity M) := by
  have h := congrArg (· * parity M) hX
  simp only [Matrix.mul_assoc, parity_mul_parity, Matrix.mul_one, Matrix.neg_mul] at h
  exact h

theorem parity_mul_of_even {M : Type*} [Fintype M] [LinearOrder M] {X : Op M} (hX : IsEvenOp X) :
    parity M * X = X * parity M := by
  have h := congrArg (· * parity M) hX
  simp only [Matrix.mul_assoc, parity_mul_parity, Matrix.mul_one] at h
  exact h

theorem Bf_mul_Bf (a : ZMod m) (x y : Op RMode) : Bf a x * Bf a y = lift a (x * y) :=
  fer_mul_fer parity_mul_parity a x y

theorem Bf_conjTranspose (a : ZMod m) (x : Op RMode) : (Bf a x)ᴴ = Bf a xᴴ :=
  fer_conjTranspose parity_isHermitian a x

/-- The annihilation operators on the product of the Fock spaces of the rings. -/
noncomputable def cellAnn (M : Mode 0 1 (HSite m)) : Matrix (KIdx m) (KIdx m) ℂ :=
  Bf M.site.2 (ann (rm M.site.1 M.spin))

theorem isCar_cellAnn : IsCar (cellAnn : Mode 0 1 (HSite m) → _) := by
  have h := isCar_fer (I := ZMod m) (r := ZMod.val) (ZMod.val_injective m)
    (parity_mul_parity (M := RMode)) parity_isHermitian (isCar_ann (M := RMode))
    fun j => parity_mul_of_odd (isOddOp_ann j)
  have hinj : Function.Injective fun M : Mode 0 1 (HSite m) => (M.site.2, rm M.site.1 M.spin) := by
    rintro ⟨y, ⟨r, a⟩, σ⟩ ⟨y', ⟨r', a'⟩, σ'⟩ h
    simp only [rm, Prod.mk.injEq, Mode.mk.injEq, and_true, true_and] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [Subsingleton.elim y y']
  refine ⟨fun i j => h.anti (i.site.2, rm i.site.1 i.spin) (j.site.2, rm j.site.1 j.spin),
    fun i j => ?_⟩
  have key := h.mixed (i.site.2, rm i.site.1 i.spin) (j.site.2, rm j.site.1 j.spin)
  refine key.trans ?_
  by_cases hij : i = j
  · subst hij
    simp
  · rw [ite_eq_right hij, ite_eq_right fun h' => hij (hinj h')]

theorem card_mode (m : ℕ) [NeZero m] : Fintype.card (Mode 0 1 (HSite m)) = 8 * m := by
  rw [Fintype.card_congr (Mode.equivProd 0 1 (HSite m)), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, ZMod.card, ZMod.card]
  have h1 : Fintype.card (Torus 0 1) = 1 := by simp
  have h2 : Fintype.card Spin = 2 := rfl
  rw [h1, h2]
  ring

theorem card_kIdx : Fintype.card (KIdx m) = 2 ^ Fintype.card (Mode 0 1 (HSite m)) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_finset, card_mode, card_mode, ← pow_mul]

/-- Unitary matrices between two index sets. -/
structure IsUni {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]
    (V : Matrix k n ℂ) : Prop where
  left : Vᴴ * V = 1
  right : V * Vᴴ = 1

/-- The homomorphism `X ↦ Vᴴ X V`. -/
def conjHom {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]
    (V : Matrix k n ℂ) (hV : IsUni V) : Matrix k k ℂ →⋆ₐ[ℂ] Matrix n n ℂ where
  toFun X := Vᴴ * X * V
  map_one' := by rw [Matrix.mul_one, hV.left]
  map_mul' X Y := by
    calc Vᴴ * (X * Y) * V = Vᴴ * X * (1 : Matrix k k ℂ) * Y * V := by
          simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = Vᴴ * X * V * (Vᴴ * Y * V) := by rw [← hV.right]; simp only [Matrix.mul_assoc]
  map_zero' := by rw [Matrix.mul_zero, Matrix.zero_mul]
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hV.left]
  map_star' X := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem conjHom_apply {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]
    (V : Matrix k n ℂ) (hV : IsUni V) (X : Matrix k k ℂ) : conjHom V hV X = Vᴴ * X * V := rfl

/-- The unitary matrix from the Fock space of the cell to the product of the Fock spaces of the
rings. -/
theorem exists_cellUnitary (m : ℕ) [NeZero m] :
    ∃ (V : Matrix (KIdx m) (Finset (Mode 0 1 (HSite m))) ℂ) (hV : IsUni V),
      ∀ M, conjHom V hV (cellAnn M) = ann M := by
  obtain ⟨V, h1, h2, h3⟩ := isCar_cellAnn.exists_isometry_ann (card_kIdx (m := m))
  refine ⟨V, ⟨h1, h2⟩, fun M => ?_⟩
  rw [conjHom_apply, ← h3 M]
  simp only [← Matrix.mul_assoc]
  rw [h1, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]

/-! ### The Hamiltonian -/

section Eval

variable {C : Type} {R : Type*} [Ring R] [Algebra ℝ R] (g : Letter C → R)

theorem eval_word' (r : ℝ) (w : List (Letter C)) : (word r w).eval g = r • (w.map g).prod :=
  Finsupp.sum_single_index (zero_smul ℝ _)

theorem eval_add' (p q : CellPoly C) : (p + q).eval g = p.eval g + q.eval g :=
  Finsupp.sum_add_index' (fun _ => zero_smul ℝ _) fun _ _ _ => add_smul _ _ _

theorem eval_sub' (p q : CellPoly C) : (p - q).eval g = p.eval g - q.eval g :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

theorem eval_sum' {ι : Type*} (s : Finset ι) (p : ι → CellPoly C) :
    (∑ i ∈ s, p i).eval g = ∑ i ∈ s, (p i).eval g :=
  map_sum (AddMonoidHom.mk' (fun q : CellPoly C => q.eval g) (eval_add' g)) p s

theorem eval_hop' (r : ℝ) (i j : C) : (hopPoly r i j).eval g =
    r • ∑ σ : Spin, (g (i, σ, true) * g (j, σ, false) + g (j, σ, true) * g (i, σ, false)) := by
  rw [hopPoly, eval_sum', Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [eval_add', eval_word', eval_word', smul_add]
  simp

theorem eval_rep' (r : ℝ) (i : C) : (repulsionPoly r i).eval g =
    r • (g (i, Spin.up, true) * g (i, Spin.up, false) *
      (g (i, Spin.down, true) * g (i, Spin.down, false))) -
      (r / 2) • (g (i, Spin.up, true) * g (i, Spin.up, false)) -
      (r / 2) • (g (i, Spin.down, true) * g (i, Spin.down, false)) + (r / 4) • 1 := by
  rw [repulsionPoly, eval_add', eval_sub', eval_sub', eval_word', eval_word', eval_word',
    eval_word']
  simp [mul_assoc]

theorem eval_dens' (r : ℝ) (i : C) : (densityPoly r i).eval g =
    r • (g (i, Spin.up, true) * g (i, Spin.up, false)) +
      r • (g (i, Spin.down, true) * g (i, Spin.down, false)) - r • 1 := by
  rw [densityPoly, eval_sub', eval_add', eval_word', eval_word', eval_word']
  simp

end Eval

/-- The part of the Hamiltonian of a ring at the site `r`. -/
noncomputable def ringSite (U ν : ℝ) (r : ZMod 4) : Op RMode :=
  (-1 : ℝ) • ∑ σ : Spin, (cre (rm r σ) * ann (rm (r + 1) σ) + cre (rm (r + 1) σ) * ann (rm r σ)) +
    (U • (cre (rm r Spin.up) * ann (rm r Spin.up) *
      (cre (rm r Spin.down) * ann (rm r Spin.down))) -
      (U / 2) • (cre (rm r Spin.up) * ann (rm r Spin.up)) -
      (U / 2) • (cre (rm r Spin.down) * ann (rm r Spin.down)) + (U / 4) • 1) +
    ((-ν) • (cre (rm r Spin.up) * ann (rm r Spin.up)) +
      (-ν) • (cre (rm r Spin.down) * ann (rm r Spin.down)) - (-ν) • 1)

theorem ring_eq (U ν : ℝ) : cellMatrix (hubbard 1 0 U ν) = ∑ r : ZMod 4, ringSite U ν r := by
  change (hubbardPoly 1 0 U ν).eval singleCell = _
  rw [hubbardPoly, eval_sum', Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_unique, eval_add', eval_add', eval_add', eval_hop', eval_hop', eval_rep',
    eval_dens', neg_zero, zero_smul, add_zero]
  rfl

theorem lift_real_smul (a : ZMod m) (z : ℝ) (X : Op RMode) : lift a (z • X) = z • lift a X :=
  (liftHom a).toLinearMap.map_smul_of_tower z X

/-- The hopping between the rings, with the amplitude one. -/
noncomputable def hopT (m : ℕ) [NeZero m] : Matrix (KIdx m) (KIdx m) ℂ :=
  -∑ a : ZMod m, ∑ j : RMode, (Bf a (cre j) * Bf (a + 1) (ann j) + Bf (a + 1) (cre j) * Bf a (ann j))

/-- The Hamiltonian of the rings without the hopping between them. -/
noncomputable def sumLift (m : ℕ) [NeZero m] (X : Op RMode) : Matrix (KIdx m) (KIdx m) ℂ :=
  ∑ a : ZMod m, lift a X

/-- The letters on the product of the Fock spaces of the rings. -/
noncomputable def kLetter (l : Letter (HSite m)) : Matrix (KIdx m) (KIdx m) ℂ :=
  Bf l.1.2 (if l.2.2 then cre (rm l.1.1 l.2.1) else ann (rm l.1.1 l.2.1))

theorem eval_hubbardPoly (t U ν : ℝ) : (hubbardPoly m t U ν).eval kLetter =
    sumLift m (cellMatrix (hubbard 1 0 U ν)) + t • hopT m := by
  rw [hubbardPoly, eval_sum', Fintype.sum_prod_type_right, sumLift, hopT, ← Finset.sum_neg_distrib,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ring_eq, lift_sum, sum_rmode, ← Finset.sum_neg_distrib, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [eval_add', eval_add', eval_add', eval_hop', eval_hop', eval_rep', eval_dens']
  have hring : lift a (ringSite U ν r) = (-1 : ℝ) • ∑ σ : Spin,
      (kLetter ((r, a), σ, true) * kLetter ((r + 1, a), σ, false) +
        kLetter ((r + 1, a), σ, true) * kLetter ((r, a), σ, false)) +
      (U • (kLetter ((r, a), Spin.up, true) * kLetter ((r, a), Spin.up, false) *
        (kLetter ((r, a), Spin.down, true) * kLetter ((r, a), Spin.down, false))) -
      (U / 2) • (kLetter ((r, a), Spin.up, true) * kLetter ((r, a), Spin.up, false)) -
      (U / 2) • (kLetter ((r, a), Spin.down, true) * kLetter ((r, a), Spin.down, false)) +
        (U / 4) • 1) +
      ((-ν) • (kLetter ((r, a), Spin.up, true) * kLetter ((r, a), Spin.up, false)) +
      (-ν) • (kLetter ((r, a), Spin.down, true) * kLetter ((r, a), Spin.down, false)) -
        (-ν) • 1) := by
    simp only [kLetter, ite_true, Bool.false_eq_true, ite_false, Bf_mul_Bf, ← lift_mul]
    rw [ringSite]
    simp only [lift_add, lift_sub, lift_real_smul, lift_one, lift_sum]
  rw [hring]
  have hhop : (-t) • ∑ σ : Spin, (kLetter ((r, a), σ, true) * kLetter ((r, a + 1), σ, false) +
      kLetter ((r, a + 1), σ, true) * kLetter ((r, a), σ, false)) =
      t • -∑ σ : Spin, (Bf a (cre (rm r σ)) * Bf (a + 1) (ann (rm r σ)) +
        Bf (a + 1) (cre (rm r σ)) * Bf a (ann (rm r σ))) := by
    rw [neg_smul, smul_neg]
    rfl
  rw [hhop]
  abel

section Transport

variable {V : Matrix (KIdx m) (Finset (Mode 0 1 (HSite m))) ℂ} (hV : IsUni V)
  (hVa : ∀ M, conjHom V hV (cellAnn M) = ann M)
include hVa

theorem conjHom_ann (a : ZMod m) (r : ZMod 4) (σ : Spin) :
    conjHom V hV (Bf a (ann (rm r σ))) = ann ⟨0, (r, a), σ⟩ :=
  hVa ⟨0, (r, a), σ⟩

theorem conjHom_cre (a : ZMod m) (r : ZMod 4) (σ : Spin) :
    conjHom V hV (Bf a (cre (rm r σ))) = cre ⟨0, (r, a), σ⟩ := by
  have h : Bf a (cre (rm r σ)) = star (Bf a (ann (rm r σ))) := (Bf_conjTranspose a _).symm
  rw [h, map_star, conjHom_ann hV hVa]
  rfl

theorem conjHom_kLetter (l : Letter (HSite m)) : conjHom V hV (kLetter l) = singleCell l := by
  obtain ⟨⟨r, a⟩, σ, b⟩ := l
  cases b
  · exact conjHom_ann hV hVa a r σ
  · exact conjHom_cre hV hVa a r σ

/-- The Hamiltonian of the cell on the product of the Fock spaces of the rings. -/
theorem conjHom_ham (t U ν : ℝ) : conjHom V hV
    (sumLift m (cellMatrix (hubbard 1 0 U ν)) + t • hopT m) = cellMatrix (hubbard m t U ν) := by
  rw [← eval_hubbardPoly, map_cellPoly_eval, funext (conjHom_kLetter hV hVa)]
  rfl

theorem conjHom_num : conjHom V hV (sumLift m (cellNum (HSite 1))) = cellNum (HSite m) := by
  have hright : cellNum (HSite m) = ∑ a : ZMod m, ∑ r : ZMod 4, ∑ σ : Spin,
      cre (⟨0, (r, a), σ⟩ : Mode 0 1 (HSite m)) * ann ⟨0, (r, a), σ⟩ := sum_mode _
  rw [sumLift, map_sum, cellNum, hright]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_rmode (R := Op RMode), lift_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lift_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Bf_mul_Bf, map_mul, conjHom_ann hV hVa, conjHom_cre hV hVa]

theorem conjHom_pair (t t' U ν ν' : ℝ) :
    conjHom V hV (lift 1 (cellPair (hubbard 1 t' U ν'))) = cellPair (hubbard m t U ν) := by
  have hcell : cellPair (hubbard m t U ν) = ∑ r : ZMod 4, ∑ r' : ZMod 4,
      ((((1 / 2) * (-1) ^ r.val * ((if r' = r + 1 then 1 else 0) -
        if r' = r - 1 then 1 else 0) : ℝ)) : ℂ) •
        (ann (⟨0, (r, 1), Spin.up⟩ : Mode 0 1 (HSite m)) * ann ⟨0, (r', 1), Spin.down⟩) := by
    rw [cellPair, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (1 : ZMod m)]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.sum_eq_single (1 : ZMod m)]
      · congr 2
        change hubbardPair _ _ = _
        rw [hubbardPair, ite_eq_left ⟨rfl, rfl⟩]
      · intro b _ hb
        have : (hubbard m t U ν).f (r, 1) (r', b) = 0 := by
          change hubbardPair _ _ = _
          rw [hubbardPair, ite_eq_right fun h => hb h.2]
        rw [this, Complex.ofReal_zero, zero_smul]
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro b _ hb
      refine Finset.sum_eq_zero fun j _ => ?_
      have : (hubbard m t U ν).f (r, b) j = 0 := by
        change hubbardPair _ _ = _
        rw [hubbardPair, ite_eq_right fun h => hb h.1]
      rw [this, Complex.ofReal_zero, zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hring : cellPair (hubbard 1 t' U ν') = ∑ r : ZMod 4, ∑ r' : ZMod 4,
      ((((1 / 2) * (-1) ^ r.val * ((if r' = r + 1 then 1 else 0) -
        if r' = r - 1 then 1 else 0) : ℝ)) : ℂ) • (ann (rm r Spin.up) * ann (rm r' Spin.down)) := by
    rw [cellPair, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_unique, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Fintype.sum_unique]
    congr 2
  rw [hcell, hring, lift_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lift_sum, map_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [lift_smul, map_smul, ← Bf_mul_Bf, map_mul, conjHom_ann hV hVa, conjHom_ann hV hVa]

end Transport

end CellRing

end MeissnerFlux
