-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.CellExistsVec
public import MeissnerFlux.Proofs.CellExistsHeat
public import MeissnerFlux.Proofs.CellExistsGround
public import MeissnerFlux.Proofs.CellExistsModel

/-!
# Number of electrons, reality, and the matrix elements of one ring
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace CellRing

/-! ### Every cell -/

section Cell

variable {C : Type} [Fintype C]

theorem cellNum_eq : cellNum C = numOp (Finset.card : Finset (Mode 0 1 C) → ℕ) := by
  have h1 : ∀ m : Mode 0 1 C, cre m * ann m =
      Matrix.diagonal fun s : Finset (Mode 0 1 C) => if m ∈ s then (1 : ℂ) else 0 := by
    intro m
    have key := number_eq_diagonal m
    have h2 : cre m * ann m = (1 / 2 : ℂ) • ((1 : Op (Mode 0 1 C)) -
        ((1 : Op (Mode 0 1 C)) - (2 : ℂ) • (cre m * ann m))) := by module
    rw [h2, key, ← Matrix.diagonal_one, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
    congr 1
    funext s
    by_cases hm : m ∈ s <;> simp [hm]
    norm_num
  rw [cellNum, Finset.sum_congr rfl fun m _ => h1 m, numOp]
  ext s t
  rw [Matrix.sum_apply]
  by_cases hst : s = t
  · subst hst
    simp
  · simp [hst]

/-- The operator `X` changes the number of electrons by `d`. -/
def HasDeg (d : ℤ) (X : CellOp C) : Prop := cellNum C * X = X * cellNum C + (d : ℂ) • X

theorem HasDeg.mul {d e : ℤ} {X Y : CellOp C} (hX : HasDeg d X) (hY : HasDeg e Y) :
    HasDeg (d + e) (X * Y) := by
  unfold HasDeg at *
  rw [← Matrix.mul_assoc, hX, Matrix.add_mul, Matrix.mul_assoc, hY, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  push_cast
  module

theorem hasDeg_ann (j : Mode 0 1 C) : HasDeg (-1) (ann j) := by
  unfold HasDeg
  rw [cellNum_eq, numOp]
  ext s t
  rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, ann]
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    have h2 := Finset.card_erase_add_one h1
    rw [← h2]
    push_cast
    simp only [smul_eq_mul]
    ring
  · simp

theorem HasDeg.adjoint {d : ℤ} {X : CellOp C} (hX : HasDeg d X) : HasDeg (-d) Xᴴ := by
  unfold HasDeg at *
  have hN : (cellNum C)ᴴ = cellNum C := by rw [cellNum_eq]; exact numOp_isHermitian
  have h1 := congrArg Matrix.conjTranspose hX
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hN,
    Matrix.conjTranspose_smul] at h1
  rw [h1]
  simp

theorem hasDeg_cre (j : Mode 0 1 C) : HasDeg 1 (cre j) := by
  have := (hasDeg_ann j).adjoint
  rwa [neg_neg] at this

theorem hasDeg_zero_iff {X : CellOp C} : HasDeg 0 X ↔ X * cellNum C = cellNum C * X := by
  unfold HasDeg
  rw [Int.cast_zero, zero_smul, add_zero, eq_comm]

/-- The Hamiltonian of a cell conserves the number of electrons. -/
theorem cellMatrix_comm (S : CellData C) :
    cellMatrix S * cellNum C = cellNum C * cellMatrix S := by
  have hword : ∀ w : List (Letter C),
      HasDeg ((w.countP fun l => l.2.2 : ℕ) - (w.countP fun l => !l.2.2 : ℕ) : ℤ)
        ((w.map singleCell).prod) := by
    intro w
    induction w with
    | nil => simp [HasDeg]
    | cons l w ih =>
      rw [List.map_cons, List.prod_cons]
      have hl : HasDeg (if l.2.2 then 1 else -1) (singleCell l) := by
        unfold singleCell
        split_ifs
        · exact hasDeg_cre _
        · exact hasDeg_ann _
      have h1 := hl.mul ih
      convert h1 using 1
      cases hb : l.2.2 <;> simp [hb] <;> ring
  unfold cellMatrix CellPoly.eval Finsupp.sum
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have h1 := hword w
  rw [S.ham_balanced w hw, sub_self, hasDeg_zero_iff] at h1
  rw [Matrix.smul_mul, Matrix.mul_smul, h1]

theorem cre_map_conj (j : Mode 0 1 C) : (cre j).map (starRingEnd ℂ) = cre j := by
  have h1 := congrArg Matrix.conjTranspose (ann_map_conj j)
  rw [cre]
  conv_rhs => rw [← h1]
  rfl

theorem real_mul {n : Type*} [Fintype n] {X Y : Matrix n n ℂ} (hX : X.map (starRingEnd ℂ) = X)
    (hY : Y.map (starRingEnd ℂ) = Y) : (X * Y).map (starRingEnd ℂ) = X * Y := by
  rw [Matrix.map_mul, hX, hY]

theorem real_sum {n ι : Type*} [Fintype n] (s : Finset ι) {X : ι → Matrix n n ℂ}
    (hX : ∀ i ∈ s, (X i).map (starRingEnd ℂ) = X i) :
    (∑ i ∈ s, X i).map (starRingEnd ℂ) = ∑ i ∈ s, X i := by
  have h := map_sum ((starRingEnd ℂ).toAddMonoidHom.mapMatrix (m := n) (n := n)) X s
  exact h.trans (Finset.sum_congr rfl hX)

theorem real_smul' {n : Type*} {X : Matrix n n ℂ} (hX : X.map (starRingEnd ℂ) = X) (r : ℝ) :
    (r • X).map (starRingEnd ℂ) = r • X := by
  ext i j
  have h : (starRingEnd ℂ) (X i j) = X i j := congrFun (congrFun hX i) j
  simp [h]

theorem real_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℂ).map (starRingEnd ℂ) = 1 := by
  ext i j
  rw [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem real_add {n : Type*} {X Y : Matrix n n ℂ} (hX : X.map (starRingEnd ℂ) = X)
    (hY : Y.map (starRingEnd ℂ) = Y) : (X + Y).map (starRingEnd ℂ) = X + Y := by
  rw [Matrix.map_add _ (map_add _), hX, hY]

theorem real_sub {n : Type*} {X Y : Matrix n n ℂ} (hX : X.map (starRingEnd ℂ) = X)
    (hY : Y.map (starRingEnd ℂ) = Y) : (X - Y).map (starRingEnd ℂ) = X - Y := by
  rw [Matrix.map_sub _ (map_sub _), hX, hY]

/-- The Hamiltonian of a cell is a real matrix. -/
theorem cellMatrix_real (S : CellData C) :
    (cellMatrix S).map (starRingEnd ℂ) = cellMatrix S := by
  have hword : ∀ w : List (Letter C),
      ((w.map singleCell).prod).map (starRingEnd ℂ) = (w.map singleCell).prod := by
    intro w
    induction w with
    | nil => exact real_one
    | cons l w ih =>
      rw [List.map_cons, List.prod_cons]
      refine real_mul ?_ ih
      unfold singleCell
      split_ifs
      · exact cre_map_conj _
      · exact ann_map_conj _
  unfold cellMatrix CellPoly.eval Finsupp.sum
  exact real_sum _ fun w _ => real_smul' (hword w) _

theorem cellNum_real : (cellNum C).map (starRingEnd ℂ) = cellNum C :=
  real_sum _ fun j _ => real_mul (cre_map_conj j) (ann_map_conj j)

/-- An operator that conserves the number of electrons commutes with the parity. -/
theorem parity_comm_of_num {X : CellOp C} (hX : X * cellNum C = cellNum C * X) :
    parity (Mode 0 1 C) * X = X * parity (Mode 0 1 C) := by
  rw [cellNum_eq] at hX
  ext s t
  rw [parity, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hst : s.card = t.card
  · rw [hst, mul_comm]
  · rw [apply_eq_zero_of_commute hX hst, zero_mul, mul_zero]

/-- A vector with an even number of electrons is even. -/
theorem parity_mulVec_of_num {k : ℕ} (hk : Even k) {x : Finset (Mode 0 1 C) → ℂ}
    (hx : cellNum C *ᵥ x = (k : ℂ) • x) : parity (Mode 0 1 C) *ᵥ x = x := by
  rw [cellNum_eq, numOp_mulVec_iff] at hx
  funext s
  rw [parity, Matrix.mulVec_diagonal]
  by_cases hs : s.card = k
  · rw [hs, hk.neg_one_pow, one_mul]
  · rw [hx s hs, mul_zero]

/-- Matrix elements between vectors with the wrong numbers of electrons vanish. -/
theorem dot_eq_zero_of_deg {d : ℤ} {X : CellOp C} (hX : HasDeg d X) {k l : ℕ}
    (hkl : (k : ℤ) ≠ l + d) {x y : Finset (Mode 0 1 C) → ℂ}
    (hx : cellNum C *ᵥ x = (k : ℂ) • x) (hy : cellNum C *ᵥ y = (l : ℂ) • y) :
    star x ⬝ᵥ (X *ᵥ y) = 0 := by
  have hXy : cellNum C *ᵥ (X *ᵥ y) = ((l : ℂ) + d) • (X *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, hX, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hy,
      Matrix.mulVec_smul, Matrix.smul_mulVec, ← add_smul]
  have hN : (cellNum C)ᴴ = cellNum C := by rw [cellNum_eq]; exact numOp_isHermitian
  have h1 : star x ⬝ᵥ (cellNum C *ᵥ (X *ᵥ y)) = (k : ℂ) * (star x ⬝ᵥ (X *ᵥ y)) := by
    rw [Matrix.dotProduct_mulVec, ← hN, ← Matrix.star_mulVec, hx, star_smul, smul_dotProduct]
    simp
  rw [hXy, dotProduct_smul, smul_eq_mul] at h1
  have h2 : ((l : ℂ) + d - k) * (star x ⬝ᵥ (X *ᵥ y)) = 0 := by rw [sub_mul, h1, sub_self]
  refine (mul_eq_zero.1 h2).resolve_left fun h3 => hkl ?_
  have h4 : (((l : ℤ) + d - k : ℤ) : ℂ) = 0 := by push_cast; exact h3
  have h5 : (l : ℤ) + d - k = 0 := by exact_mod_cast h4
  linarith

/-- Matrix elements of real matrices between real vectors are real. -/
theorem dot_real {n : Type*} [Fintype n] {X : Matrix n n ℂ} (hX : X.map (starRingEnd ℂ) = X)
    {x y : n → ℂ} (hx : star x = x) (hy : star y = y) :
    (star x ⬝ᵥ (X *ᵥ y)) = (((star x ⬝ᵥ (X *ᵥ y)).re : ℝ) : ℂ) := by
  classical
  refine (Complex.conj_eq_iff_re.1 ?_).symm
  have h1 : star (X *ᵥ y) = X *ᵥ y := by rw [← mulVec_star hX, hy]
  have h2 : star (star x ⬝ᵥ (X *ᵥ y)) = star x ⬝ᵥ (X *ᵥ y) := by
    rw [← star_dot_comm, h1, dotProduct_comm, hx]
  exact h2

theorem cvec_eq_cv (v : Finset (Mode 0 1 C) → ℝ) : cvec v = cv v := rfl

theorem matElt_eq (v w : Finset (Mode 0 1 C) → ℝ) (X : CellOp C) :
    matElt v X w = star (cv v) ⬝ᵥ (X *ᵥ cv w) := by
  rw [star_cv]
  rfl

theorem ketBra_eq (v : Finset (Mode 0 1 C) → ℝ) : ketBra v v = proj1 (cv v) := by
  rw [proj1, star_cv]
  rfl

end Cell

/-! ### One ring -/

section Ring

variable {ν : ℝ} (R : RingData ν)

/-- The Hamiltonian of a ring minus its lowest eigenvalue. -/
noncomputable def rh : Op RMode := cellMatrix (hubbard 1 0 2 ν) - (R.E₀ : ℂ) • 1

/-- The two ground states of a ring; `true` stands for the pair, that is for `φ_2`. -/
def rv (b : Bool) : Finset RMode → ℝ := if b then R.p else R.o

/-- The two ground states of a ring as complex vectors. -/
def ph (b : Bool) : Finset RMode → ℂ := cv (rv R b)

/-- The numbers of electrons of the two ground states. -/
def kn (b : Bool) : ℕ := if b then 2 else 4

theorem star_ph (b : Bool) : star (ph R b) = ph R b := star_cv _

theorem ph_num (b : Bool) : cellNum (HSite 1) *ᵥ ph R b = (kn b : ℂ) • ph R b := by
  cases b
  · exact_mod_cast R.o_num
  · exact_mod_cast R.p_num

theorem ph_unit (b : Bool) : star (ph R b) ⬝ᵥ ph R b = 1 := by
  rw [ph, cv_dot_self]
  cases b
  · simp [rv, R.o_unit]
  · simp [rv, R.p_unit]

theorem ph_orth {b c : Bool} (h : b ≠ c) : star (ph R b) ⬝ᵥ ph R c = 0 := by
  have hk : kn b ≠ kn c := by
    revert h
    cases b <;> cases c <;> simp [kn]
  have h1 := ph_num R b
  have h2 := ph_num R c
  rw [cellNum_eq] at h1 h2
  exact dot_eq_zero_of_num hk h1 h2

theorem ph_dot (b c : Bool) : star (ph R b) ⬝ᵥ ph R c = if b = c then 1 else 0 := by
  split_ifs with h
  · rw [h, ph_unit]
  · exact ph_orth R h

theorem ph_even (b : Bool) : parity RMode *ᵥ ph R b = ph R b := by
  refine parity_mulVec_of_num (k := kn b) ?_ (ph_num R b)
  cases b
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩

theorem rh_mulVec (b : Bool) : rh R *ᵥ ph R b = 0 := by
  rw [rh, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  cases b
  · exact R.o_eigen
  · exact R.p_eigen

theorem rh_isHermitian : (rh R).IsHermitian := by
  refine Matrix.IsHermitian.sub (hubbard 1 0 2 ν).ham_selfAdjoint ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp

theorem rh_real : (rh R).map (starRingEnd ℂ) = rh R := by
  rw [rh, Complex.coe_smul]
  exact real_sub (cellMatrix_real _) (real_smul' real_one _)

theorem rh_comm_num : rh R * cellNum (HSite 1) = cellNum (HSite 1) * rh R := by
  rw [rh, Matrix.sub_mul, Matrix.mul_sub, cellMatrix_comm, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]

/-- The projection onto the two ground states of a ring. -/
def rp : Op RMode := proj1 (ph R false) + proj1 (ph R true)

theorem rh_gap : R.g₀ • (1 - rp R) ≤ rh R := by
  have h := R.gap
  rw [ketBra_eq, ketBra_eq, sub_sub (1 : Op RMode), Complex.coe_smul R.g₀] at h
  exact Matrix.le_iff.2 h

theorem heat_ph (τ : ℝ) (b : Bool) : ht (rh R) τ *ᵥ ph R b = ph R b :=
  ht_mulVec_of_ker (rh_mulVec R b) τ

/-- The matrix elements of one ring. -/
noncomputable def me (r : Bool) (X : Op RMode) (s : Bool) : ℂ := star (ph R r) ⬝ᵥ (X *ᵥ ph R s)

theorem me_eq_matElt (r s : Bool) (X : Op RMode) : me R r X s = matElt (rv R r) X (rv R s) :=
  (matElt_eq _ _ _).symm

theorem hasDeg_ht (τ : ℝ) : HasDeg 0 (ht (rh R) τ) := by
  rw [hasDeg_zero_iff]
  exact (ht_commute (rh_comm_num R).symm τ).symm

theorem me_eq_zero {d e : ℤ} {X Y : Op RMode} (hX : HasDeg d X) (hY : HasDeg e Y) (τ : ℝ)
    {r s : Bool} (h : (kn r : ℤ) ≠ kn s + (d + 0 + e)) :
    me R r (X * ht (rh R) τ * Y) s = 0 :=
  dot_eq_zero_of_deg ((hX.mul (hasDeg_ht R τ)).mul hY) h (ph_num R r) (ph_num R s)

theorem me_real {X : Op RMode} (hX : X.map (starRingEnd ℂ) = X) (r s : Bool) :
    me R r X s = ((me R r X s).re : ℂ) :=
  dot_real hX (star_ph R r) (star_ph R s)

/-- The creation operator for `true`, the annihilation operator for `false`. -/
noncomputable def lx (j : RMode) (b : Bool) : Op RMode := if b then cre j else ann j

theorem lx_conjTranspose (j : RMode) (b : Bool) : (lx j b)ᴴ = lx j (!b) := by
  cases b
  · rfl
  · simp [lx, cre]

theorem lx_real (j : RMode) (b : Bool) : (lx j b).map (starRingEnd ℂ) = lx j b := by
  cases b
  · exact ann_map_conj j
  · exact cre_map_conj j

theorem lx_deg (j : RMode) (b : Bool) : HasDeg (if b then 1 else -1) (lx j b) := by
  cases b
  · exact hasDeg_ann j
  · exact hasDeg_cre j

theorem lx_odd (j : RMode) (b : Bool) : IsOddOp (lx j b) := by
  cases b
  · exact isOddOp_ann j
  · exact isOddOp_cre j

theorem lx_ph_odd (j : RMode) (b c : Bool) :
    parity RMode *ᵥ (lx j b *ᵥ ph R c) = -(lx j b *ᵥ ph R c) := by
  rw [Matrix.mulVec_mulVec, parity_mul_of_odd (lx_odd j b), Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec, ph_even]

/-- The matrix element `⟨r| x_j e^{-τh} x_k |s⟩`. -/
noncomputable def mx (τ : ℝ) (j k : RMode) (b c r s : Bool) : ℂ :=
  me R r (lx j b * ht (rh R) τ * lx k c) s

theorem mx_real (τ : ℝ) (j k : RMode) (b c r s : Bool) :
    mx R τ j k b c r s = ((mx R τ j k b c r s).re : ℂ) :=
  me_real R (real_mul (real_mul (lx_real j b) (ht_map_conj (rh_real R) τ)) (lx_real k c)) r s

theorem mx_eq_zero (τ : ℝ) (j k : RMode) {b c r s : Bool}
    (h : (kn r : ℤ) ≠ kn s + ((if b then 1 else -1) + 0 + if c then 1 else -1)) :
    mx R τ j k b c r s = 0 :=
  me_eq_zero R (lx_deg j b) (lx_deg k c) τ h

/-- The adjoint of a matrix element. -/
theorem mx_symm (τ : ℝ) (j k : RMode) (b c r s : Bool) :
    mx R τ j k b c r s = mx R τ k j (!c) (!b) s r := by
  rw [mx_real R τ k j (!c) (!b) s r, ← Complex.conj_ofReal, ← mx_real R τ k j (!c) (!b) s r]
  unfold mx me
  rw [← Complex.star_def, ← star_dot_comm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, lx_conjTranspose, lx_conjTranspose,
    (ht_isHermitian (rh_isHermitian R) τ).eq, Bool.not_not, Bool.not_not, Matrix.mul_assoc]

/-- The antisymmetry of the pair amplitude. -/
theorem mx_anti (τ : ℝ) (j k : RMode) :
    mx R τ j k false false true false = -mx R τ k j false false true false := by
  have h := R.anti τ k j
  unfold mx
  rw [me_eq_matElt, me_eq_matElt]
  exact h

/-- The amplitude of the creation of a pair. -/
theorem mx_pair (τ : ℝ) (j k : RMode) :
    mx R τ j k true true false true = -mx R τ j k false false true false := by
  rw [mx_symm]
  exact mx_anti R τ k j

/-- The integrand of `coupD`. -/
noncomputable def dI (r s : Bool) (τ : ℝ) : ℝ := ∑ k : RMode, ∑ j : RMode,
  ((mx R τ j k false true r r).re * (mx R τ j k true false s s).re +
    (mx R τ j k true false r r).re * (mx R τ j k false true s s).re)

/-- The integrand of `coupU`. -/
noncomputable def uI (τ : ℝ) : ℝ := ∑ k : RMode, ∑ j : RMode,
  (mx R τ j k false false true false).re ^ 2

theorem coupD_eq (r s : Bool) : coupD (rh R) (rv R r) (rv R s) =
    ∫ τ in Set.Ioi (0 : ℝ), dI R r s τ := by
  unfold coupD dI mx
  simp only [me_eq_matElt, lx, ite_true, Bool.false_eq_true, ite_false]
  rfl

theorem coupU_eq : coupU (rh R) R.o R.p = ∫ τ in Set.Ioi (0 : ℝ), uI R τ := by
  unfold coupU uI mx
  simp only [me_eq_matElt, lx, Bool.false_eq_true, ite_false]
  rfl

theorem dI_comm (r s : Bool) (τ : ℝ) : dI R r s τ = dI R s r τ := by
  unfold dI
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- The matrix elements of the hopping for two neighboring rings, summed over the modes. -/
theorem local_sum (τ : ℝ) (ra ra' sa sa' : Bool) :
    ∑ j : RMode, ∑ k : RMode, ∑ b : Bool, ∑ c : Bool,
      ((if b then 1 else -1 : ℂ) * (if c then 1 else -1)) *
        (mx R τ j k (!b) c ra sa * mx R τ j k b (!c) ra' sa') =
      ((if ra = sa ∧ ra' = sa' then dI R sa sa' τ else 0 : ℝ) : ℂ) +
        ((if sa ≠ sa' ∧ ra = sa' ∧ ra' = sa then uI R τ else 0 : ℝ) : ℂ) := by
  have hz : ∀ (j k : RMode) (b c r s : Bool), (kn r : ℤ) ≠ kn s +
      ((if b then 1 else -1) + 0 + if c then 1 else -1) → mx R τ j k b c r s = 0 :=
    fun j k b c r s h => mx_eq_zero R τ j k h
  have hdI : ∀ r s, ((dI R r s τ : ℝ) : ℂ) = ∑ j : RMode, ∑ k : RMode,
      (mx R τ j k false true r r * mx R τ j k true false s s +
        mx R τ j k true false r r * mx R τ j k false true s s) := by
    intro r s
    rw [Finset.sum_comm, dI]
    push_cast
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mx_real, ← mx_real, ← mx_real, ← mx_real]
  have huI : ((uI R τ : ℝ) : ℂ) = ∑ j : RMode, ∑ k : RMode,
      mx R τ j k false false true false ^ 2 := by
    rw [Finset.sum_comm, uI]
    push_cast
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mx_real]
  have hpair := mx_pair R τ
  have z1 := fun j k => hz j k false true true false (by decide)
  have z2 := fun j k => hz j k false true false true (by decide)
  have z3 := fun j k => hz j k true false true false (by decide)
  have z4 := fun j k => hz j k true false false true (by decide)
  have z5 := fun j k => hz j k false false false false (by decide)
  have z6 := fun j k => hz j k false false true true (by decide)
  have z7 := fun j k => hz j k false false false true (by decide)
  have z8 := fun j k => hz j k true true false false (by decide)
  have z9 := fun j k => hz j k true true true true (by decide)
  have z10 := fun j k => hz j k true true true false (by decide)
  cases ra <;> cases ra' <;> cases sa <;> cases sa' <;>
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Bool.not_true,
      Bool.not_false, ne_eq, not_true_eq_false, and_false, and_true,
      Bool.true_eq_false, not_false_eq_true, Complex.ofReal_zero, add_zero, zero_add, hdI, huI,
      z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, mul_zero, zero_mul, Finset.sum_const_zero, hpair]
  all_goals
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring

end Ring

end CellRing

end MeissnerFlux
