-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.ExcitedCell

/-!
# The translation by one cell with the exchange of particles and holes (Lemma 2.1)

The antiunitary map `X ↦ W X̄ W†` with `ann (x, i, σ) ↦ τ_x κ_i cre (x + e_k, i, σ)` maps the
Hamiltonian with a uniform twist to itself, and the operators of the cell `x` to those of the
cell `x + e_k`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace Exc

/-! ### The signs -/

section Signs

variable {d L : ℕ} [NeZero d] [NeZero L]

theorem two_le_of_even (hL : Even L) : 2 ≤ L := by
  have h0 := NeZero.ne L
  obtain ⟨k, hk⟩ := hL
  omega

theorem sgn_add_one (hL : Even L) (u : ZMod L) :
    (-1 : ℤˣ) ^ (u + 1).val = -(-1) ^ u.val := by
  have h1 : (1 : ZMod L).val = 1 := by
    have : Fact (1 < L) := ⟨two_le_of_even hL⟩
    exact ZMod.val_one L
  have h2 : (-1 : ℤˣ) ^ ((u.val + 1) % L) = (-1) ^ (u.val + 1) := by
    conv_rhs => rw [← Nat.mod_add_div (u.val + 1) L]
    rw [pow_add, pow_mul, hL.neg_one_pow, one_pow, mul_one]
  rw [ZMod.val_add, h1, h2, pow_succ, mul_neg_one]

theorem add_unitVec_self (x : Torus d L) (l : Fin d) : (x + unitVec l : Torus d L) l = x l + 1 := by
  simp [unitVec]

theorem add_unitVec_ne (x : Torus d L) {l m : Fin d} (h : m ≠ l) : (x + unitVec l : Torus d L) m = x m := by
  simp [unitVec, h]

/-- The parity of the coordinates in a set of directions. -/
theorem prod_sgn_add (hL : Even L) (s : Finset (Fin d)) (x : Torus d L) (k : Fin d) :
    ∏ l ∈ s, (-1 : ℤˣ) ^ ((x + unitVec k : Torus d L) l).val =
      (if k ∈ s then -1 else 1) * ∏ l ∈ s, (-1 : ℤˣ) ^ (x l).val := by
  split_ifs with hk
  · rw [← Finset.mul_prod_erase s _ hk,
      ← Finset.mul_prod_erase s (fun l => (-1 : ℤˣ) ^ (x l).val) hk, add_unitVec_self,
      sgn_add_one hL, neg_mul, neg_one_mul]
    congr 2
    exact Finset.prod_congr rfl fun l hl => by rw [add_unitVec_ne x (Finset.ne_of_mem_erase hl)]
  · rw [one_mul]
    exact Finset.prod_congr rfl fun l hl => by
      rw [add_unitVec_ne x (ne_of_mem_of_not_mem hl hk)]

theorem eps_add (hL : Even L) (x : Torus d L) (k : Fin d) : eps (x + unitVec k) = -eps x := by
  unfold eps
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, prod_sgn_add hL]
  simp

/-- The extra sign of a bond over the seam. -/
def seamSign (u : ZMod L) : ℤˣ := if u.val = L - 1 then (-1) ^ (L / 2 - 1) else 1

theorem bondSign_eq (x : Torus d L) (j : Fin d) :
    bondSign x j =
      (∏ l ∈ Finset.univ.filter (· < j), (-1 : ℤˣ) ^ (x l).val) * seamSign (x j) := by
  unfold bondSign seamSign
  rw [pow_add, Finset.prod_pow_eq_pow_sum]
  split_ifs <;> simp

/-- The signs of the translation. -/
def shiftSign (k : Fin d) (x : Torus d L) : ℤˣ := (-1) ^ (x k).val * bondSign x k

theorem shiftSign_mul (hL : Even L) (k l : Fin d) (x : Torus d L) :
    shiftSign k x * shiftSign k (x + unitVec l) =
      -(bondSign x l * bondSign (x + unitVec k) l) := by
  unfold shiftSign
  simp only [bondSign_eq, prod_sgn_add hL, Finset.mem_filter, Finset.mem_univ, true_and]
  set P := ∏ m ∈ Finset.univ.filter (· < k), (-1 : ℤˣ) ^ (x m).val
  set R := ∏ m ∈ Finset.univ.filter (· < l), (-1 : ℤˣ) ^ (x m).val
  have hsq : ∀ u v : ℤˣ, u * v * (u * v) = 1 := fun u v => Int.units_mul_self _
  rcases lt_trichotomy l k with h | h | h
  · rw [add_unitVec_ne x h.ne', add_unitVec_ne x h.ne, ite_eq_left h, ite_eq_right h.asymm]
    have e1 := hsq ((-1) ^ (x k).val) (P * seamSign (x k))
    have e2 := hsq R (seamSign (x l))
    calc _ = -((-1) ^ (x k).val * (P * seamSign (x k)) *
          ((-1) ^ (x k).val * (P * seamSign (x k)))) := by
          rw [← mul_neg]; congr 1; rw [← mul_neg, neg_one_mul, neg_mul]
      _ = _ := by rw [e1, one_mul, e2]
  · subst h
    simp only [add_unitVec_self, lt_irrefl, ite_false, one_mul, sgn_add_one hL]
    have e1 := Int.units_mul_self ((-1 : ℤˣ) ^ (x l).val)
    calc _ = -(((-1 : ℤˣ) ^ (x l).val * (-1) ^ (x l).val) *
          ((P * seamSign (x l)) * (P * seamSign (x l + 1)))) := by
          rw [neg_mul, mul_neg]; congr 1; ac_rfl
      _ = _ := by rw [e1, one_mul]
  · rw [add_unitVec_ne x h.ne, add_unitVec_ne x h.ne', ite_eq_right h.asymm, ite_eq_left h]
    have e1 := hsq ((-1) ^ (x k).val) (P * seamSign (x k))
    have e2 := hsq R (seamSign (x l))
    rw [one_mul, e1, neg_one_mul, neg_mul, mul_neg, neg_neg, e2]

end Signs

/-! ### The antiunitary map -/

section Map

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

theorem isCar_smul_cre {π : Mode d L C → Mode d L C} (hπ : Function.Injective π)
    (u : Mode d L C → ℂ) (hu : ∀ m, u m * starRingEnd ℂ (u m) = 1) :
    IsCar (fun m : Mode d L C => u m • cre (π m)) := by
  have h := isCar_ann (M := Mode d L C)
  constructor
  · intro m n
    have h1 := congrArg Matrix.conjTranspose (h.anti (π n) (π m))
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_zero] at h1
    change (u m • cre (π m)) * (u n • cre (π n)) + (u n • cre (π n)) * (u m • cre (π m)) = 0
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm (u n), ← smul_add]
    unfold cre
    rw [h1, smul_zero]
  · intro m n
    have h1 := h.mixed (π n) (π m)
    have e : (cre (π n))ᴴ = ann (π n) := Matrix.conjTranspose_conjTranspose _
    change (u m • cre (π m)) * (u n • cre (π n))ᴴ + (u n • cre (π n))ᴴ * (u m • cre (π m)) =
      if m = n then 1 else 0
    rw [Matrix.conjTranspose_smul, e, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, smul_smul, mul_comm (star (u n)), ← smul_add, add_comm]
    change (u m * star (u n)) • (ann _ * (ann _)ᴴ + (ann _)ᴴ * ann _) = _
    rw [h1]
    by_cases hmn : m = n
    · subst hmn
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have := hu m
      rw [starRingEnd_apply] at this
      rw [this, one_smul]
    · rw [ite_eq_right hmn, ite_eq_right (fun e => hmn (hπ e).symm), smul_zero]

/-- The translation of a mode. -/
def shiftMode (k : Fin d) (m : Mode d L C) : Mode d L C := ⟨m.cell + unitVec k, m.site, m.spin⟩

theorem shiftMode_injective (k : Fin d) : Function.Injective (shiftMode (L := L) (C := C) k) := by
  rintro ⟨x, i, σ⟩ ⟨y, j, ρ⟩ h
  simp only [shiftMode, Mode.mk.injEq, add_left_inj] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1 h2 h3
  rfl

/-- The coefficient `τ_x κ_i`. -/
def shiftCoeff (S : CellData C) (k : Fin d) (m : Mode d L C) : ℂ :=
  ((shiftSign k m.cell : ℤ) : ℂ) * ((S.kappa m.site : ℤ) : ℂ)

theorem conj_shiftCoeff (S : CellData C) (k : Fin d) (m : Mode d L C) :
    starRingEnd ℂ (shiftCoeff S k m) = shiftCoeff S k m := by
  unfold shiftCoeff
  rw [map_mul, conj_unit, conj_unit]

/-- `W` realizes the translation with the exchange of particles and holes. -/
structure IsShift (S : CellData C) (k : Fin d) (W : Op (Mode d L C)) : Prop where
  unitary : Wᴴ * W = 1
  ann_eq : ∀ m, mirror W (ann m) = shiftCoeff S k m • cre (shiftMode k m)

theorem exists_shift (S : CellData C) (k : Fin d) : ∃ W : Op (Mode d L C), IsShift S k W := by
  have hu : ∀ m : Mode d L C, shiftCoeff S k m * starRingEnd ℂ (shiftCoeff S k m) = 1 := by
    intro m
    rw [conj_shiftCoeff]
    unfold shiftCoeff
    linear_combination ((S.kappa m.site : ℤ) : ℂ) ^ 2 * unit_sq (shiftSign k m.cell) +
      unit_sq (S.kappa m.site)
  obtain ⟨W, h1, -, h3⟩ := (isCar_ann (M := Mode d L C)).exists_unitary
    (isCar_smul_cre (shiftMode_injective k) (shiftCoeff S k) hu) (by simp) (by simp)
  exact ⟨W, h1, fun m => by rw [Mir.ann_eq]; exact h3 m⟩

variable {S : CellData C} {k : Fin d} {W : Op (Mode d L C)}

theorem IsShift.cre_eq (h : IsShift S k W) (m : Mode d L C) :
    mirror W (cre m) = shiftCoeff S k m • ann (shiftMode k m) := by
  unfold cre
  rw [Mir.adjoint, h.ann_eq, Matrix.conjTranspose_smul]
  have : star (shiftCoeff S k m) = shiftCoeff S k m := conj_shiftCoeff S k m
  rw [this]
  congr 1
  exact Matrix.conjTranspose_conjTranspose _

theorem IsShift.cellLetter_eq (h : IsShift S k W) (hL : Even L) (x : Torus d L) (l : Letter C) :
    mirror W (cellLetter S x l) =
      ((shiftSign k x : ℤ) : ℂ) • cellLetter S (x + unitVec k) l := by
  obtain ⟨i, σ, b⟩ := l
  have hk := unit_sq (S.kappa i)
  have hne : ((-1 : ℤˣ) = 1) = False := by simp
  rcases eps_eq_or x with hx | hx <;> cases b <;>
    simp only [cellLetter, eps_add hL, hx, neg_neg, hne, ite_true, ite_false, c, cd,
      Bool.false_eq_true, Mir.smul, h.ann_eq, h.cre_eq, conj_unit, smul_smul, shiftMode,
      shiftCoeff] <;>
    congr 1
  · linear_combination ((shiftSign k x : ℤ) : ℂ) * hk
  · linear_combination ((shiftSign k x : ℤ) : ℂ) * hk

/-! ### The operators of one cell -/

/-- The letters generate all operators of one cell. -/
theorem adjoin_letters (S : CellData C) (x : Torus d L) :
    Algebra.adjoin ℂ (Set.range (singleCell : Letter C → CellOp C)) = ⊤ := by
  rw [eq_top_iff]
  intro X _
  have hle : modeAlg (cellModes C {x}) ≤
      (Algebra.adjoin ℂ (Set.range (singleCell : Letter C → CellOp C))).map
        (cellMap S x).toAlgHom := by
    unfold modeAlg
    refine Algebra.adjoin_le ?_
    have hlet : ∀ l : Letter C, cellLetter S x l ∈
        (Algebra.adjoin ℂ (Set.range (singleCell : Letter C → CellOp C))).map
          (cellMap S x).toAlgHom := fun l =>
      ⟨singleCell l, Algebra.subset_adjoin ⟨l, rfl⟩, cellMap_letter S x l⟩
    rintro Y ⟨⟨y, i, σ⟩, hm, hY⟩
    have hy : y = x := hm
    subst hy
    have hk := unit_sq (S.kappa i)
    by_cases he : eps y = 1
    · rcases hY with rfl | rfl
      · simpa [cellLetter, he] using hlet (i, σ, false)
      · simpa [cellLetter, he] using hlet (i, σ, true)
    · rcases hY with rfl | rfl
      · have := Subalgebra.smul_mem _ (hlet (i, σ, true)) ((S.kappa i : ℤ) : ℂ)
        simpa [cellLetter, he, smul_smul, hk] using this
      · have := Subalgebra.smul_mem _ (hlet (i, σ, false)) ((S.kappa i : ℤ) : ℂ)
        simpa [cellLetter, he, smul_smul, hk] using this
  obtain ⟨Y, hY, hYX⟩ := hle (cellMap_mem S x X)
  have h0 : cellMap S x (Y - X) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hYX
  have h1 := norm_cellMap S x (Y - X)
  rw [h0, norm_zero] at h1
  have h2 : Y = X := sub_eq_zero.1 (norm_eq_zero.1 h1.symm)
  rw [← h2]
  exact hY

theorem singleCell_map_conj (l : Letter C) :
    mirror (1 : CellOp C) (singleCell l) = singleCell l := by
  have ha : ∀ m : Mode 0 1 C, mirror (1 : CellOp C) (ann m) = ann m := by
    intro m
    rw [Mir.ann_eq]
    simp
  unfold singleCell
  split_ifs
  · unfold cre
    rw [Mir.adjoint, ha]
  · exact ha _

theorem parity_conj_smul {M : Type*} [Fintype M] [LinearOrder M] (u : ℤˣ) {X : Op M}
    (hX : IsOddOp X) :
    (if u = 1 then (1 : Op M) else parity M) * X * (if u = 1 then (1 : Op M) else parity M) =
      ((u : ℤ) : ℂ) • X := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · have hne : ((-1 : ℤˣ) = 1) = False := by simp
    simp only [hne, ite_false]
    rw [hX]
    simp

/-- The map takes the operators of the cell `x` to those of the cell `x + e_k`. -/
theorem IsShift.cellMap_eq (h : IsShift S k W) (hL : Even L) (x : Torus d L) (X : CellOp C)
    (hX : IsEvenOp X) (hXr : mirror (1 : CellOp C) X = X) :
    mirror W (cellMap S x X) = cellMap S (x + unitVec k) X := by
  have h11 : (1 : CellOp C)ᴴ * 1 = 1 := by simp
  set u : ℤˣ := shiftSign k x with hu
  set V : CellOp C := if u = 1 then 1 else parity (Mode 0 1 C) with hV
  have hV2 : V * V = 1 := by
    rw [hV]
    split_ifs
    · simp
    · exact parity_mul_parity
  have key : ∀ Y : CellOp C, mirror W (cellMap S x Y) =
      cellMap S (x + unitVec k) (V * mirror (1 : CellOp C) Y * V) := by
    intro Y
    have hY : Y ∈ Algebra.adjoin ℂ (Set.range (singleCell : Letter C → CellOp C)) := by
      rw [adjoin_letters S x]
      trivial
    induction hY using Algebra.adjoin_induction with
    | mem Z hZ =>
      obtain ⟨l, rfl⟩ := hZ
      rw [cellMap_letter, h.cellLetter_eq hL, singleCell_map_conj, hV,
        parity_conj_smul u (isOddOp_singleCell l), map_smul, cellMap_letter]
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, Mir.smul, Mir.one h.unitary, Mir.smul,
        Mir.one h11, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hV2, map_smul, map_one]
    | add Y Z _ _ hY hZ =>
      rw [map_add, Mir.add, hY, hZ, Mir.add, Matrix.mul_add, Matrix.add_mul, map_add]
    | mul Y Z _ _ hY hZ =>
      rw [map_mul, Mir.mul h.unitary, hY, hZ, Mir.mul h11, ← map_mul]
      congr 1
      calc V * mirror 1 Y * V * (V * mirror 1 Z * V)
          = V * mirror 1 Y * (V * V) * mirror 1 Z * V := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hV2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [key, hXr]
  congr 1
  rw [hV]
  split_ifs
  · simp
  · exact hX

theorem cellMatrix_real (S : CellData C) : mirror (1 : CellOp C) (cellMatrix S) = cellMatrix S := by
  have h11 : (1 : CellOp C)ᴴ * 1 = 1 := by simp
  unfold cellMatrix CellPoly.eval
  rw [Finsupp.sum, Mir.sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Mir.real_smul, Mir.list_prod h11, List.map_map]
  congr 2
  exact List.map_congr_left fun l _ => singleCell_map_conj l

theorem IsShift.cellHam_eq (h : IsShift S k W) (hL : Even L) (x : Torus d L) :
    mirror W (cellHam S x) = cellHam S (x + unitVec k) := by
  rw [cellHam_eq_cellMap, cellHam_eq_cellMap,
    h.cellMap_eq hL x _ (isEvenOp_cellMatrix S) (cellMatrix_real S)]

/-! ### The bonds -/

theorem IsShift.hop_eq (h : IsShift S k W) (hL : Even L) (hL4 : 4 ≤ L) (x : Torus d L)
    (l : Fin d) (A : ℝ) : mirror W (hop S x l A) = hop S (x + unitVec k) l A := by
  have hs := congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) (shiftSign_mul hL k l x)
  simp only [Units.val_mul, Units.val_neg, Int.cast_mul, Int.cast_neg] at hs
  have hsb := unit_sq (bondSign x l)
  have hcomm : x + unitVec l + unitVec k = x + unitVec k + unitVec l := add_right_comm _ _ _
  have hne : ∀ i σ, (⟨x + unitVec k, i, σ⟩ : Mode d L C) ≠
      ⟨x + unitVec k + unitVec l, i, σ⟩ := fun i σ e =>
    ne_add_unitVec hL4 (x + unitVec k) l (congrArg Mode.cell e)
  have hterm : ∀ i σ, mirror W (Complex.exp (Complex.I * A) • (cd x i σ * c (x + unitVec l) i σ) +
      Complex.exp (-(Complex.I * A)) • (cd (x + unitVec l) i σ * c x i σ)) =
      (-(((shiftSign k x : ℤ) : ℂ) * ((shiftSign k (x + unitVec l) : ℤ) : ℂ))) •
        (Complex.exp (Complex.I * A) •
            (cd (x + unitVec k) i σ * c (x + unitVec k + unitVec l) i σ) +
          Complex.exp (-(Complex.I * A)) •
            (cd (x + unitVec k + unitVec l) i σ * c (x + unitVec k) i σ)) := by
    intro i σ
    have hk := unit_sq (S.kappa i)
    have c1 : shiftCoeff S k ⟨x, i, σ⟩ * shiftCoeff S k ⟨x + unitVec l, i, σ⟩ =
        ((shiftSign k x : ℤ) : ℂ) * ((shiftSign k (x + unitVec l) : ℤ) : ℂ) := by
      unfold shiftCoeff
      linear_combination (((shiftSign k x : ℤ) : ℂ) *
        ((shiftSign k (x + unitVec l) : ℤ) : ℂ)) * hk
    rw [Mir.add, Mir.smul, Mir.smul, conj_exp_I, conj_exp_neg_I, Mir.mul h.unitary,
      Mir.mul h.unitary, h.cre_eq, h.ann_eq, h.cre_eq, h.ann_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, shiftMode, hcomm]
    rw [ann_mul_cre_of_ne (hne i σ), ann_mul_cre_of_ne (hne i σ).symm, smul_neg, smul_neg,
      ← neg_smul, ← neg_smul, smul_add, smul_smul, smul_smul, add_comm]
    congr 2
    · linear_combination (-Complex.exp (Complex.I * A)) * c1
    · linear_combination (-Complex.exp (-(Complex.I * A))) * c1
  unfold hop
  rw [Mir.smul, conj_unit, Mir.sum]
  have hfirst : ∀ i, mirror W (((S.kappa i : ℤ) : ℂ) • ∑ σ : Spin,
      (Complex.exp (Complex.I * A) • (cd x i σ * c (x + unitVec l) i σ) +
      Complex.exp (-(Complex.I * A)) • (cd (x + unitVec l) i σ * c x i σ))) =
      (-(((shiftSign k x : ℤ) : ℂ) * ((shiftSign k (x + unitVec l) : ℤ) : ℂ))) •
      (((S.kappa i : ℤ) : ℂ) • ∑ σ : Spin, (Complex.exp (Complex.I * A) •
            (cd (x + unitVec k) i σ * c (x + unitVec k + unitVec l) i σ) +
          Complex.exp (-(Complex.I * A)) •
            (cd (x + unitVec k + unitVec l) i σ * c (x + unitVec k) i σ))) := by
    intro i
    rw [Mir.smul, conj_unit, Mir.sum, Finset.sum_congr rfl fun σ _ => hterm i σ,
      ← Finset.smul_sum, smul_comm]
  rw [Finset.sum_congr rfl fun i _ => hfirst i, ← Finset.smul_sum, smul_smul]
  congr 1
  rw [hs]
  linear_combination ((bondSign (x + unitVec k) l : ℤ) : ℂ) * hsb

theorem hamTwist_expand (S : CellData C) (t' α : ℝ) :
    hamTwist S d L t' α = ∑ x, cellHam S x +
      (t' : ℂ) • ∑ b : Bond d L, hop S b.1 b.2 (twist d L α b) := by
  unfold hamTwist hamGen siteTerm
  simp

/-- The map preserves the Hamiltonian with a uniform twist. -/
theorem IsShift.hamTwist_eq (h : IsShift S k W) (hL : Even L) (hL4 : 4 ≤ L) (t' α : ℝ) :
    mirror W (hamTwist S d L t' α) = hamTwist S d L t' α := by
  rw [hamTwist_expand, Mir.add, Mir.smul, Complex.conj_ofReal, Mir.sum, Mir.sum]
  congr 1
  · rw [Finset.sum_congr rfl fun x _ => h.cellHam_eq hL x]
    exact Fintype.sum_equiv (Equiv.addRight (unitVec k)) _ _ fun x => rfl
  · congr 1
    rw [Finset.sum_congr rfl fun b _ => h.hop_eq hL hL4 b.1 b.2 (twist d L α b)]
    exact Fintype.sum_equiv ((Equiv.addRight (unitVec k : Torus d L)).prodCongr (Equiv.refl _))
      _ _ fun b => rfl

theorem mirror_one_eq {M : Type*} [Fintype M] [LinearOrder M] (X : Op M) :
    mirror (1 : Op M) X = X.map (starRingEnd ℂ) := by
  simp [mirror]

/-- The mean value of an even real operator of one cell does not depend on the cell. -/
theorem thermal_cellMap_eq (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) (t' α : ℝ) {T : ℝ}
    (hT : 0 ≤ T) {X : CellOp C} (hX : IsEvenOp X) (hXr : X.map (starRingEnd ℂ) = X)
    (x y : Torus d L) :
    (thermal T (hamTwist S d L t' α) (cellMap S x X)).re =
      (thermal T (hamTwist S d L t' α) (cellMap S y X)).re := by
  refine eq_of_forall_bond
    (fun x : Torus d L => (thermal T (hamTwist S d L t' α) (cellMap S x X)).re) ?_ x y
  intro x k
  obtain ⟨W, hW⟩ := exists_shift (L := L) S k
  have hH : (hamTwist S d L t' α).IsHermitian := hamGen_isHermitian S t' 0 _
  have h1 := thermal_mirror hW.unitary hH hT (cellMap S x X)
  rw [hW.hamTwist_eq hL hL4, hW.cellMap_eq hL x X hX (by rw [mirror_one_eq, hXr])] at h1
  change (thermal T (hamTwist S d L t' α) (cellMap S (x + unitVec k) X)).re = _
  rw [h1, Complex.conj_re]

/-! ### Complex conjugation -/

theorem ann_conj {M : Type*} [Fintype M] [LinearOrder M] (m : M) :
    mirror (1 : Op M) (ann m) = ann m := by
  rw [mirror_one_eq, ann_map_conj]

theorem cre_conj {M : Type*} [Fintype M] [LinearOrder M] (m : M) :
    mirror (1 : Op M) (cre m) = cre m := by
  unfold cre
  rw [Mir.adjoint, ann_conj]

theorem hop_conj (S : CellData C) (x : Torus d L) (l : Fin d) (A : ℝ) :
    mirror 1 (hop S x l A) = hop S x l (-A) := by
  have h11 : (1 : Op (Mode d L C))ᴴ * 1 = 1 := by simp
  unfold hop
  simp only [Mir.smul, Mir.sum, Mir.add, conj_unit, Mir.mul h11, ann_conj, cre_conj, conj_exp_I,
    conj_exp_neg_I, c, cd]
  push_cast
  simp only [mul_neg, neg_neg]

theorem cellLetter_conj (S : CellData C) (x : Torus d L) (l : Letter C) :
    mirror 1 (cellLetter S x l) = cellLetter S x l := by
  unfold cellLetter
  split_ifs <;> simp only [Mir.smul, conj_unit, ann_conj, cre_conj, c, cd]

theorem cellHam_conj (S : CellData C) (x : Torus d L) :
    mirror 1 (cellHam S x) = cellHam S x := by
  have h11 : (1 : Op (Mode d L C))ᴴ * 1 = 1 := by simp
  unfold cellHam CellPoly.eval
  rw [Finsupp.sum, Mir.sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Mir.real_smul, Mir.list_prod h11, List.map_map]
  congr 2
  exact List.map_congr_left fun l _ => cellLetter_conj S x l

theorem hamTwist_conj (S : CellData C) (t' α : ℝ) :
    mirror 1 (hamTwist S d L t' α) = hamTwist S d L t' (-α) := by
  rw [hamTwist_expand, hamTwist_expand, Mir.add, Mir.smul, Complex.conj_ofReal, Mir.sum, Mir.sum]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => cellHam_conj S x
  · congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hop_conj]
    congr 1
    unfold twist
    split_ifs <;> simp

end Map

end Exc

end MeissnerFlux
