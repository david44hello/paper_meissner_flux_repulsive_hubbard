-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.OneScaleUpper
public import MeissnerFlux.Proofs.OneScaleProd

/-!
# States on the doublets and states of the spin model (Section 7.3)
-/

@[expose] public section

namespace MeissnerFlux.OneScale

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] {S : CellData C}

/-! ### One cell -/

/-- The sign of the state `p` in the odd cells. -/
noncomputable def sgn (x : Torus d L) (r : Bool) : ℂ := if r then 1 else ((eps x : ℤ) : ℂ)

omit [NeZero d] [NeZero L] in
theorem sgn_sq (x : Torus d L) (r : Bool) : sgn x r * sgn x r = 1 := by
  unfold sgn
  split_ifs
  · simp
  · exact unit_sq _

omit [NeZero d] [NeZero L] in
theorem sgn_star (x : Torus d L) (r : Bool) : star (sgn x r) = sgn x r := by
  unfold sgn
  split_ifs <;> simp

variable (G : GoodCell S)

/-- `|s⟩⟨t| + η² δ_{st} Q` with the signs of the cell. -/
noncomputable def ucell (η : ℝ) (x : Torus d L) (s t : Bool) : CellOp C :=
  (sgn x s * sgn x t) • munit G s t + if s = t then ((η ^ 2 : ℝ) : ℂ) • (1 - G.proj) else 0

/-- Kraus operators of the map. -/
noncomputable def kraus (η : ℝ) (x : Torus d L) (r : Option Bool) (s : Bool) : CellOp C :=
  match r with
  | none => sgn x s • munit G s true
  | some r => if r = s then (η : ℂ) • (1 - G.proj) else 0

theorem kraus_sum (η : ℝ) (x : Torus d L) (s t : Bool) :
    ∑ r, kraus G η x r s * (kraus G η x r t)ᴴ = ucell G η x s t := by
  have h1 : star (η : ℂ) = η := Complex.conj_ofReal η
  rw [Fintype.sum_option, Fintype.sum_bool]
  unfold ucell kraus
  simp only [Matrix.conjTranspose_smul, munit_adjoint, sgn_star]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, munit_mul]
  cases s <;> cases t <;>
    simp [h1, Matrix.conjTranspose_smul, proj_adjoint, one_sub_proj_sq, smul_smul, sq]
  all_goals rw [real_smul_op, Complex.ofReal_mul]

/-- The image of a matrix `a` on the doublet. -/
noncomputable def cpsi (η : ℝ) (x : Torus d L) (a : Matrix Bool Bool ℂ) : CellOp C :=
  ∑ p : Bool × Bool, a p.1 p.2 • ucell G η x p.1 p.2

theorem one_sub_proj_even : IsEvenOp (1 - G.proj) := IsEvenOp.sub isEvenOp_one (proj_even G)

theorem ucell_even (η : ℝ) (x : Torus d L) (s t : Bool) : IsEvenOp (ucell G η x s t) := by
  unfold ucell
  refine IsEvenOp.add (IsEvenOp.smul _ (munit_even G s t)) ?_
  split_ifs
  · exact IsEvenOp.smul _ (one_sub_proj_even G)
  · exact isEvenOp_zero

theorem kraus_even (η : ℝ) (x : Torus d L) (r : Option Bool) (s : Bool) :
    IsEvenOp (kraus G η x r s) := by
  unfold kraus
  cases r with
  | none => exact IsEvenOp.smul _ (munit_even G _ _)
  | some r =>
    dsimp only
    split_ifs
    · exact IsEvenOp.smul _ (one_sub_proj_even G)
    · exact isEvenOp_zero

theorem cpsi_even (η : ℝ) (x : Torus d L) (a : Matrix Bool Bool ℂ) : IsEvenOp (cpsi G η x a) :=
  IsEvenOp.sum _ _ fun _ _ => IsEvenOp.smul _ (ucell_even G η x _ _)

theorem cpsi_eq (η : ℝ) (x : Torus d L) (a : Matrix Bool Bool ℂ) :
    cpsi G η x a = a true true • munit G true true + a false false • munit G false false +
      ((eps x : ℤ) : ℂ) • (a true false • munit G true false + a false true • munit G false true) +
        ((η ^ 2 : ℝ) : ℂ) • (a true true + a false false) • (1 - G.proj) := by
  have h1 := unit_sq (eps x)
  unfold cpsi ucell
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [sgn, ite_true, Bool.false_eq_true, ite_false, one_mul, mul_one, h1, one_smul,
    reduceCtorEq, add_zero]
  module

theorem cpsi_one {η : ℝ} (hη : η ^ 2 = 1 / 2) (x : Torus d L) : cpsi G η x 1 = 1 := by
  rw [cpsi_eq, hη, proj_eq]
  simp
  module

/-! ### Products over all cells -/

theorem commFam_cellMap {X Y : Torus d L → CellOp C} (hX : ∀ x, IsEvenOp (X x)) :
    CommFam (fun x => cellMap S x (X x)) fun x => cellMap S x (Y x) :=
  fun _ _ hxy => cellMap_comm S hxy (hX _) _

theorem cellProd_smul {α R : Type*} [Fintype α] [Ring R] [Algebra ℂ R] (z : α → ℂ) (f : α → R) :
    cellProd (fun x => z x • f x) = (∏ x, z x) • cellProd f := by
  unfold cellProd
  rw [list_smul_prod, Finset.prod_map_toList]

/-- The product of the operators `|s_x⟩⟨t_x| + η² δ Q_x`. -/
noncomputable def uprod (η : ℝ) (s t : Torus d L → Bool) : Op (Mode d L C) :=
  cellProd fun x => cellMap S x (ucell G η x (s x) (t x))

/-- The product of the Kraus operators. -/
noncomputable def kprod (η : ℝ) (r : Torus d L → Option Bool) (s : Torus d L → Bool) :
    Op (Mode d L C) :=
  cellProd fun x => cellMap S x (kraus G η x (r x) (s x))

theorem uprod_eq (η : ℝ) (s t : Torus d L → Bool) :
    uprod G η s t = ∑ r, kprod G η r s * (kprod G η r t)ᴴ := by
  classical
  have h1 : uprod G η s t = cellProd fun x => ∑ r, cellMap S x (kraus G η x r (s x)) *
      cellMap S x (kraus G η x r (t x))ᴴ := by
    unfold uprod
    congr 1
    funext x
    rw [← kraus_sum, map_sum]
    exact Finset.sum_congr rfl fun r _ => map_mul _ _ _
  rw [h1, cellProd_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h2 : (kprod G η r t)ᴴ = cellProd fun x => cellMap S x (kraus G η x (r x) (t x))ᴴ := by
    unfold kprod
    rw [← Matrix.star_eq_conjTranspose,
      cellProd_star (commFam_cellMap fun x => kraus_even G η x _ _)]
    congr 1
    funext x
    exact cellMap_adjoint S x _
  rw [h2]
  unfold kprod
  rw [cellProd_mul (commFam_cellMap fun x => kraus_even G η x _ _)]

/-- The sum over pairs of configurations. -/
theorem uprod_sum (η : ℝ) (a : Torus d L → Matrix Bool Bool ℂ) :
    cellProd (fun x => cellMap S x (cpsi G η x (a x))) =
      ∑ s : Torus d L → Bool, ∑ t : Torus d L → Bool, tens a s t • uprod G η s t := by
  classical
  have h1 : (fun x => cellMap S x (cpsi G η x (a x))) = fun x => ∑ p : Bool × Bool,
      a x p.1 p.2 • cellMap S x (ucell G η x p.1 p.2) := by
    funext x
    unfold cpsi
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => map_smul _ _ _
  rw [h1, cellProd_sum, ← Fintype.sum_prod_type',
    ← (Equiv.arrowProdEquivProdArrow (Torus d L) (fun _ => Bool) fun _ => Bool).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [cellProd_smul]
  rfl

/-! ### From the lattice to the spins -/

/-- The operator `Ψ_x(a)` of the cell `x`. -/
noncomputable def psi (x : Torus d L) (a : Matrix Bool Bool ℂ) : Op (Mode d L C) :=
  cellMap S x (cpsi G (Real.sqrt (1 / 2)) x a)

/-- Two states with the same mean values of the operators of one and of two cells. -/
structure Matched (D : Op (Mode d L C)) (E : SpinOp d L) : Prop where
  one : ∀ x a, (E * siteOp x a).trace = (D * psi G x a).trace
  two : ∀ x y, x ≠ y → ∀ a b,
    (E * (siteOp x a * siteOp y b)).trace = (D * (psi G x a * psi G y b)).trace

private lemma half_sq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)

theorem psi_one (x : Torus d L) : psi G x 1 = 1 := by
  unfold psi
  rw [cpsi_one G half_sq, map_one]

theorem cellProd_psi_one (x : Torus d L) (a : Matrix Bool Bool ℂ) [DecidableEq (Torus d L)] :
    cellProd (fun z => psi G z (if z = x then a else 1)) = psi G x a := by
  rw [← cellProd_single x (psi G x a)]
  congr 1
  funext z
  split_ifs with h
  · rw [h]
  · exact psi_one G z

theorem cellProd_psi_two {x y : Torus d L} (hxy : x ≠ y) (a b : Matrix Bool Bool ℂ)
    [DecidableEq (Torus d L)] :
    cellProd (fun z => psi G z (if z = x then a else if z = y then b else 1)) =
      psi G x a * psi G y b := by
  have hcomm : Commute (psi G x a) (psi G y b) := cellMap_comm S hxy (cpsi_even G _ x a) _
  rw [← cellProd_pair hxy hcomm]
  congr 1
  funext z
  split_ifs with h h'
  · rw [h]
  · rw [h']
  · exact psi_one G z

/-- States that agree on all products agree on one and two cells. -/
theorem matched_of_tens {D : Op (Mode d L C)} {E : SpinOp d L}
    (h : ∀ a, (E * tens a).trace = (D * cellProd fun x => psi G x (a x)).trace) :
    Matched G D E := by
  classical
  refine ⟨fun x a => ?_, fun x y hxy a b => ?_⟩
  · rw [siteOp_eq_tens, h, ← cellProd_psi_one]
  · rw [siteOp_mul_eq_tens hxy, h, ← cellProd_psi_two G hxy]

omit [NeZero d] in
theorem tens_one : tens (fun _ : Torus d L => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext s t
  unfold tens
  by_cases hst : s = t
  · subst hst
    simp
  · rw [Matrix.one_apply_ne hst]
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hst
    exact Finset.prod_eq_zero (Finset.mem_univ x) (Matrix.one_apply_ne hx)

/-! ### The number of electrons -/

theorem cellNum_even : IsEvenOp (cellNum C) := by
  unfold IsEvenOp parity
  rw [cellNum_eq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  have h : ((-1 : ℂ) ^ s.card) * (-1) ^ s.card = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination (s.card : ℂ) * h

theorem totalNum_eq (S : CellData C) : totalNum d L C = ∑ x : Torus d L,
    (((eps x : ℤ) : ℂ) • cellMap S x (cellNum C - (Fintype.card C : ℂ) • 1) +
      (Fintype.card C : ℂ) • 1) := by
  have h1 : totalNum d L C = ∑ x : Torus d L, ∑ i : C, ∑ σ : Spin, cd x i σ * c x i σ := by
    unfold totalNum
    rw [Fintype.sum_equiv (Mode.equivProd d L C) (fun m => cre m * ann m)
      (fun p => cre ⟨p.1, p.2.1, p.2.2⟩ * ann ⟨p.1, p.2.1, p.2.2⟩) fun _ => rfl,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _
  rw [h1]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cellMap_num, smul_smul, unit_sq, one_smul, sub_add_cancel]

theorem totalNum_cellMap (x : Torus d L) {X : CellOp C} {z : ℂ}
    (hX : cellNum C * X = X * cellNum C + z • X) :
    totalNum d L C * cellMap S x X =
      cellMap S x X * totalNum d L C + (((eps x : ℤ) : ℂ) * z) • cellMap S x X := by
  classical
  have h1 : ∀ y : Torus d L,
      (((eps y : ℤ) : ℂ) • cellMap S y (cellNum C - (Fintype.card C : ℂ) • 1) +
        (Fintype.card C : ℂ) • 1) * cellMap S x X =
      cellMap S x X * (((eps y : ℤ) : ℂ) • cellMap S y (cellNum C - (Fintype.card C : ℂ) • 1) +
        (Fintype.card C : ℂ) • 1) +
        if y = x then (((eps x : ℤ) : ℂ) * z) • cellMap S x X else 0 := by
    intro y
    have heven : IsEvenOp (cellNum C - (Fintype.card C : ℂ) • 1) :=
      IsEvenOp.sub cellNum_even (IsEvenOp.smul _ isEvenOp_one)
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    split_ifs with h
    · subst h
      rw [← map_mul, ← map_mul, Matrix.sub_mul, Matrix.mul_sub, hX, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, add_sub_right_comm, map_add, map_smul]
      module
    · rw [cellMap_comm S h heven, add_zero]
  rw [totalNum_eq S, Finset.sum_mul, Finset.mul_sum, Finset.sum_congr rfl fun y _ => h1 y,
    Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x)]

theorem num_mul_ucell (η : ℝ) (x : Torus d L) (s t : Bool) : cellNum C * ucell G η x s t =
    ucell G η x s t * cellNum C + (num C s - num C t) • ucell G η x s t := by
  have hp : cellNum C * G.proj = G.proj * cellNum C := by
    rw [proj_eq, Matrix.mul_add, Matrix.add_mul]
    simp only [num_mul_munit, munit_mul_num]
  unfold ucell
  split_ifs with h
  · subst h
    rw [sub_self, zero_smul, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, num_mul_munit, munit_mul_num,
      Matrix.mul_sub, Matrix.sub_mul, hp, Matrix.mul_one, Matrix.one_mul]
  · rw [add_zero, Matrix.mul_smul, Matrix.smul_mul, num_mul_munit, munit_mul_num]
    module

/-- The eigenvalues of `S^z`. -/
noncomputable def zval (r : Bool) : ℂ := if r then 1 / 2 else -(1 / 2)

omit [NeZero d] in
theorem spinZ_eq (x : Torus d L) : spinZ x = Matrix.diagonal fun s => zval (s x) := by
  ext s t
  unfold spinZ siteOp pauliZ zval
  by_cases hst : s = t
  · subst hst
    simp
  · rw [Matrix.diagonal_apply_ne _ hst]
    split_ifs with h1 h2
    · exfalso
      refine hst (funext fun y => ?_)
      by_cases hy : y = x
      · rw [hy, h2]
      · exact h1 y hy
    · exfalso
      refine hst (funext fun y => ?_)
      by_cases hy : y = x
      · rwa [hy]
      · exact h1 y hy
    · rfl
    · rfl

omit [NeZero d] in
theorem stagZ_eq : stagZ d L =
    Matrix.diagonal fun s => ∑ x : Torus d L, ((eps x : ℤ) : ℂ) * zval (s x) := by
  ext s t
  unfold stagZ
  rw [Matrix.sum_apply]
  simp only [spinZ_eq, Matrix.smul_apply, smul_eq_mul]
  by_cases hst : s = t
  · subst hst
    simp
  · simp [hst]

theorem num_sub_num (r s : Bool) : num C r - num C s = 2 * (zval r - zval s) := by
  cases r <;> cases s <;> simp [num, zval] <;> norm_num

/-- **The state on the doublets.** -/
theorem exists_spin {D : Op (Mode d L C)} (hD : IsDens D) (hN : Commute (totalNum d L C) D) :
    ∃ E : SpinOp d L, IsDens E ∧ Commute E (stagZ d L) ∧ Matched G D E := by
  classical
  obtain ⟨η, hη⟩ : ∃ η, η = Real.sqrt (1 / 2) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ := hD.exists_gram
  obtain ⟨E, hE⟩ : ∃ E : SpinOp d L, ∀ t s, E t s = (D * uprod G η s t).trace :=
    ⟨fun t s => (D * uprod G η s t).trace, fun _ _ => rfl⟩
  have htens : ∀ a, (E * tens a).trace = (D * cellProd fun x => psi G x (a x)).trace := by
    intro a
    have h1 : (cellProd fun x => psi G x (a x)) =
        ∑ s : Torus d L → Bool, ∑ t : Torus d L → Bool, tens a s t • uprod G η s t := by
      rw [← uprod_sum, hη]
      rfl
    rw [h1, Finset.mul_sum, Matrix.trace_sum]
    simp only [Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hE, mul_comm]
    rfl
  refine ⟨E, ⟨?_, ?_⟩, ?_, matched_of_tens G htens⟩
  · let Z : Matrix ((Torus d L → Option Bool) × (Finset (Mode d L C) × Finset (Mode d L C)))
        (Torus d L → Bool) ℂ := fun w s => (Y * kprod G η w.1 s) w.2.1 w.2.2
    have h1 : E = Zᴴ * Z := by
      ext t s
      rw [hE, uprod_eq, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h2 : (D * (kprod G η r s * (kprod G η r t)ᴴ)).trace =
          ((Y * kprod G η r t)ᴴ * (Y * kprod G η r s)).trace := by
        rw [hY, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [h2, Fintype.sum_prod_type_right]
      rfl
    rw [h1]
    exact Matrix.posSemidef_conjTranspose_mul_self Z
  · have h1 := htens fun _ => 1
    have h2 : (cellProd fun x : Torus d L => psi G x 1) = 1 := by
      simp only [psi_one]
      exact cellProd_one
    rwa [tens_one, Matrix.mul_one, h2, Matrix.mul_one, hD.tr] at h1
  · have key : ∀ t s, (∑ x : Torus d L, ((eps x : ℤ) : ℂ) * (num C (s x) - num C (t x))) *
        E t s = 0 := by
      intro t s
      have h1 : totalNum d L C * uprod G η s t = uprod G η s t * totalNum d L C +
          (∑ x : Torus d L, ((eps x : ℤ) : ℂ) * (num C (s x) - num C (t x))) • uprod G η s t :=
        cellProd_deriv _ _ _ fun x => totalNum_cellMap x (num_mul_ucell G η x (s x) (t x))
      have h2 := congrArg (fun X => (D * X).trace) h1
      simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul] at h2
      have h3 : (D * (totalNum d L C * uprod G η s t)).trace =
          (D * (uprod G η s t * totalNum d L C)).trace := by
        rw [← Matrix.mul_assoc, ← hN.eq, Matrix.mul_assoc, Matrix.trace_mul_comm,
          Matrix.mul_assoc]
      rw [h3] at h2
      rw [hE]
      exact left_eq_add.1 h2
    change E * stagZ d L = stagZ d L * E
    ext t s
    rw [stagZ_eq, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have h1 := key t s
    simp only [num_sub_num] at h1
    have h2 : ∑ x : Torus d L, ((eps x : ℤ) : ℂ) * (2 * (zval (s x) - zval (t x))) =
        2 * (∑ x : Torus d L, ((eps x : ℤ) : ℂ) * zval (s x) -
          ∑ x : Torus d L, ((eps x : ℤ) : ℂ) * zval (t x)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h2] at h1
    linear_combination (1 / 2 : ℂ) * h1

/-- **The trial state.** -/
theorem exists_trial {E : SpinOp d L} (hE : IsDens E) :
    ∃ D : Op (Mode d L C), IsCalm G D 0 ∧ Matched G D E := by
  classical
  obtain ⟨Y, hY⟩ := hE.exists_gram
  obtain ⟨D, hD⟩ : ∃ D : Op (Mode d L C), D = ∑ s : Torus d L → Bool, ∑ t : Torus d L → Bool,
    E s t • uprod G 0 s t := ⟨_, rfl⟩
  have hform : ∀ X : Torus d L → CellOp C, (∀ x, IsEvenOp (X x)) →
      (D * cellProd fun x => cellMap S x (X x)).trace = ∑ s : Torus d L → Bool,
        ∑ t : Torus d L → Bool, E s t * ∏ x, (ucell G 0 x (s x) (t x) * X x).trace := by
    intro X hX
    rw [hD, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    unfold uprod
    rw [cellProd_mul (commFam_cellMap fun x => ucell_even G 0 x _ _)]
    simp only [← map_mul]
    refine trace_prod_cellMap S _ fun x => ?_
    have h1 := ucell_even G 0 x (s x) (t x)
    unfold IsEvenOp at *
    rw [parity_conj_mul, h1, hX x]
  have hcell : ∀ (η : ℝ) (x : Torus d L) (s t : Bool) (a : Matrix Bool Bool ℂ),
      (ucell G 0 x s t * cpsi G η x a).trace = a t s := by
    intro η x s t a
    have h1 : ∀ r r', munit G r r' * (1 - G.proj) = 0 := by
      intro r r'
      rw [Matrix.mul_sub, munit_mul_proj, Matrix.mul_one, sub_self]
    have h2 : ucell G 0 x s t = (sgn x s * sgn x t) • munit G s t := by
      unfold ucell
      simp
    have h3 := unit_sq (eps x)
    rw [h2, cpsi_eq]
    simp only [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, munit_mul, h1, smul_add,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, smul_zero, add_zero]
    cases s <;> cases t <;> simp [sgn, munit_trace, h3]
    · linear_combination a true false * h3
    · linear_combination a false true * h3
  have htens : ∀ a, (E * tens a).trace = (D * cellProd fun x => psi G x (a x)).trace := by
    intro a
    have h1 := hform (fun x => cpsi G (Real.sqrt (1 / 2)) x (a x)) fun x => cpsi_even G _ x _
    simp only [hcell] at h1
    unfold psi
    rw [h1]
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    rfl
  refine ⟨D, ⟨⟨?_, ?_⟩, le_rfl, fun x => ?_⟩, matched_of_tens G htens⟩
  · have h1 : D = ∑ e, ∑ r, (∑ s, star (Y e s) • kprod G 0 r s) *
        (∑ s, star (Y e s) • kprod G 0 r s)ᴴ := by
      have h2 : ∀ e r, (∑ s, star (Y e s) • kprod G 0 r s) *
          (∑ s, star (Y e s) • kprod G 0 r s)ᴴ = ∑ s, ∑ t, (star (Y e s) * Y e t) •
            (kprod G 0 r s * (kprod G 0 r t)ᴴ) := by
        intro e r
        rw [Matrix.conjTranspose_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        rw [Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      simp only [h2]
      rw [hD]
      have h3 : ∀ s t, E s t • uprod G 0 s t = ∑ e, ∑ r, (star (Y e s) * Y e t) •
          (kprod G 0 r s * (kprod G 0 r t)ᴴ) := by
        intro s t
        rw [hY, Matrix.mul_apply, uprod_eq, Finset.sum_smul]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.smul_sum]
        rfl
      simp only [h3]
      calc _ = ∑ s, ∑ e, ∑ t, ∑ r, (star (Y e s) * Y e t) •
            (kprod G 0 r s * (kprod G 0 r t)ᴴ) :=
              Finset.sum_congr rfl fun s _ => Finset.sum_comm
        _ = ∑ e, ∑ s, ∑ t, ∑ r, (star (Y e s) * Y e t) •
            (kprod G 0 r s * (kprod G 0 r t)ᴴ) := Finset.sum_comm
        _ = ∑ e, ∑ s, ∑ r, ∑ t, (star (Y e s) * Y e t) •
            (kprod G 0 r s * (kprod G 0 r t)ᴴ) :=
              Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun e _ => Finset.sum_comm
    rw [h1]
    exact Matrix.posSemidef_sum _ fun e _ => Matrix.posSemidef_sum _ fun r _ =>
      Matrix.posSemidef_self_mul_conjTranspose _
  · have h1 := htens fun _ => 1
    have h2 : (cellProd fun x : Torus d L => psi G x 1) = 1 := by
      simp only [psi_one]
      exact cellProd_one
    rwa [tens_one, Matrix.mul_one, h2, Matrix.mul_one, hE.tr, eq_comm] at h1
  · have h1 : excited G x = cellProd fun z => cellMap S z (if z = x then 1 - G.proj else 1) := by
      rw [← cellProd_single x (excited G x)]
      congr 1
      funext z
      split_ifs with h
      · rw [h]
        rfl
      · rw [map_one]
    have h2 : (D * excited G x).trace = 0 := by
      rw [h1, hform _ fun z => by
        split_ifs
        · exact one_sub_proj_even G
        · exact isEvenOp_one]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ x), mul_zero]
      rw [ite_eq_left rfl]
      have h3 : ucell G 0 x (s x) (t x) = (sgn x (s x) * sgn x (t x)) • munit G (s x) (t x) := by
        unfold ucell
        simp
      rw [h3, Matrix.smul_mul, Matrix.mul_sub, munit_mul_proj, Matrix.mul_one, sub_self,
        smul_zero, Matrix.trace_zero]
    rw [h2]
    simp

end MeissnerFlux.OneScale
