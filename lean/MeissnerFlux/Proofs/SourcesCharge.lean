-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SourcesPair

/-!
# The pair operators lower the number of electrons by two, and they are real
-/

@[expose] public section

namespace MeissnerFlux.Src

open scoped Matrix Matrix.Norms.L2Operator

section Number

variable {N : Type*} [Fintype N] [LinearOrder N]

/-- The number operator. -/
def numOp (N : Type*) [Fintype N] [LinearOrder N] : Op N := ∑ m : N, cre m * ann m

theorem numOp_isHermitian : (numOp N).IsHermitian := by
  unfold numOp
  exact isHermitian_finset_sum _ _ fun m _ => Matrix.isHermitian_conjTranspose_mul_self (ann m)

theorem numOp_ann (k : N) : numOp N * ann k - ann k * numOp N = -ann k := by
  classical
  have hterm : ∀ m : N, cre m * ann m * ann k - ann k * (cre m * ann m) =
      if k = m then -ann m else 0 := by
    intro m
    have h1 : (ann m * ann k : Op N) = -(ann k * ann m) :=
      eq_neg_of_add_eq_zero_left (isCar_ann.anti m k)
    have h2 : (ann k * cre m + cre m * ann k : Op N) = if k = m then 1 else 0 :=
      isCar_ann.mixed k m
    have h3 : cre m * ann m * ann k - ann k * (cre m * ann m) =
        -((ann k * cre m + cre m * ann k) * ann m) := by
      rw [mul_assoc, h1]
      noncomm_ring
    rw [h3, h2]
    split_ifs <;> simp
  unfold numOp
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun m _ => hterm m]
  simp

theorem numOp_cre (k : N) : numOp N * cre k - cre k * numOp N = cre k := by
  have h := congrArg Matrix.conjTranspose (numOp_ann k)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    numOp_isHermitian.eq, Matrix.conjTranspose_neg] at h
  have h2 : cre k * numOp N - numOp N * cre k = -cre k := h
  rw [← neg_sub, h2, neg_neg]

end Number

section Charge

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem list_charge {α : Type*} (N : Matrix n n ℂ) (l : List α) (X : α → Matrix n n ℂ)
    (χ : α → ℂ) (h : ∀ i, N * X i - X i * N = χ i • X i) :
    N * (l.map X).prod - (l.map X).prod * N = (l.map χ).sum • (l.map X).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    set P := (l.map X).prod
    have h1 : N * (X i * P) - X i * P * N = (N * X i - X i * N) * P + X i * (N * P - P * N) := by
      noncomm_ring
    rw [h1, h, ih, smul_mul_assoc, mul_smul_comm, ← add_smul]

theorem eval_charge {C : Type} (P : CellPoly C)
    (hbal : ∀ w ∈ P.support, w.countP (fun l => l.2.2) = w.countP (fun l => !l.2.2))
    (N : Matrix n n ℂ) (X : Letter C → Matrix n n ℂ) (u : ℂ)
    (h : ∀ l, N * X l - X l * N = (if l.2.2 then u else -u) • X l) :
    Commute N (P.eval X) := by
  unfold CellPoly.eval
  refine Commute.sum_right _ _ _ fun w hw => ?_
  refine Commute.smul_right ?_ _
  refine sub_eq_zero.1 ?_
  rw [list_charge N w X _ h]
  have hsum : ∀ w : List (Letter C), (w.map fun l => if l.2.2 then u else -u).sum =
      u * ((w.countP fun l => l.2.2 : ℕ) : ℂ) - u * ((w.countP fun l => !l.2.2 : ℕ) : ℂ) := by
    intro w
    induction w with
    | nil => simp
    | cons l w ih =>
      rw [List.map_cons, List.sum_cons, ih, List.countP_cons, List.countP_cons]
      cases l.2.2
      · simp
        ring
      · simp
        ring
  rw [hsum, hbal w hw, sub_self, zero_smul]

theorem evo_charge {N H O : Matrix n n ℂ} (hN : Commute N H) (hO : N * O - O * N = -O) (t : ℝ) :
    N * evo H t O - evo H t O * N = -evo H t O := by
  have h1 : ∀ z : ℂ, N * NormedSpace.exp (z • H) = NormedSpace.exp (z • H) * N := fun z =>
    ((hN.smul_right z).exp_right).eq
  have h2 : N * evo H t O = evo H t (N * O) := by
    unfold evo
    simp only [← mul_assoc]
    rw [h1]
  have h3 : evo H t O * N = evo H t (O * N) := by
    unfold evo
    simp only [mul_assoc]
    rw [h1]
  rw [h2, h3, ← evo_sub, hO, ← neg_one_smul ℂ, evo_smul, neg_one_smul]

theorem sum_f_charge {C : Type} [Fintype C] (S : CellData C) {N : Matrix n n ℂ}
    (X : C → C → Matrix n n ℂ) (h : ∀ i j, N * X i j - X i j * N = (-2 : ℂ) • X i j) :
    N * (∑ i : C, ∑ j : C, (S.f i j : ℂ) • X i j) -
      (∑ i : C, ∑ j : C, (S.f i j : ℂ) • X i j) * N =
        (-2 : ℂ) • ∑ i : C, ∑ j : C, (S.f i j : ℂ) • X i j := by
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h, smul_comm]

end Charge

section Model

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

theorem commute_num_cellMatrix (S : CellData C) : Commute (cellNum C) (cellMatrix S) := by
  refine eval_charge S.ham S.ham_balanced _ _ 1 fun l => ?_
  unfold singleCell
  split_ifs with h
  · rw [one_smul]
    exact numOp_cre _
  · rw [neg_smul, one_smul]
    exact numOp_ann _

omit [NeZero d] in
theorem commute_num_cellHam (S : CellData C) (x : Torus d L) :
    Commute (totalNum d L C) (cellHam S x) := by
  refine eval_charge S.ham S.ham_balanced _ _ (if eps x = 1 then 1 else -1) fun l => ?_
  unfold cellLetter
  have h1 : ∀ m : Mode d L C, totalNum d L C * cre m - cre m * totalNum d L C = cre m := numOp_cre
  have h2 : ∀ m : Mode d L C, totalNum d L C * ann m - ann m * totalNum d L C = -ann m := numOp_ann
  by_cases hx : eps x = 1
  · simp only [hx, ite_true]
    cases l.2.2
    · simpa using h2 _
    · simpa using h1 _
  · simp only [hx, ite_false, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    cases l.2.2
    · simp [h1]
    · simp [h2]

theorem commute_num_hop (S : CellData C) (x : Torus d L) (j : Fin d) (A : ℝ) :
    Commute (totalNum d L C) (hop S x j A) := by
  have h1 : ∀ m m' : Mode d L C, Commute (totalNum d L C) (cre m * ann m') := by
    intro m m'
    have h2 : totalNum d L C * cre m - cre m * totalNum d L C = cre m := numOp_cre m
    have h3 : totalNum d L C * ann m' - ann m' * totalNum d L C = -ann m' := numOp_ann m'
    refine sub_eq_zero.1 ?_
    have h4 : totalNum d L C * (cre m * ann m') - cre m * ann m' * totalNum d L C =
        (totalNum d L C * cre m - cre m * totalNum d L C) * ann m' +
          cre m * (totalNum d L C * ann m' - ann m' * totalNum d L C) := by noncomm_ring
    rw [h4, h2, h3]
    noncomm_ring
  unfold hop
  refine Commute.smul_right (Commute.sum_right _ _ _ fun i _ => Commute.smul_right
    (Commute.sum_right _ _ _ fun σ _ => Commute.add_right ?_ ?_) _) _
  · exact (h1 _ _).smul_right _
  · exact (h1 _ _).smul_right _

theorem commute_num_hamGen (S : CellData C) (t' : ℝ) (A : Bond d L → ℝ) :
    Commute (totalNum d L C) (hamGen S t' 0 A) := by
  unfold hamGen siteTerm
  refine Commute.add_right (Commute.sum_right _ _ _ fun x _ => ?_)
    ((Commute.sum_right _ _ _ fun b _ => commute_num_hop S _ _ _).smul_right _)
  simpa using commute_num_cellHam S x

theorem psum_charge (S : CellData C) {H : Op (Mode d L C)} (hH : Commute (totalNum d L C) H)
    (s : ℝ) (M : ℕ) (x : Torus d L) :
    totalNum d L C * psum S H s M x false - psum S H s M x false * totalNum d L C =
      (-2 : ℂ) • psum S H s M x false :=
  sum_f_charge S _ fun _ _ => osum_comm s
    (fun τ => evo_charge hH (numOp_ann _) (tm s τ)) fun τ => evo_charge hH (numOp_ann _) (tm s τ)

theorem qM_charge (S : CellData C) (s : ℝ) (M : ℕ) :
    cellNum C * qM S s M - qM S s M * cellNum C = (-2 : ℂ) • qM S s M :=
  sum_f_charge S _ fun _ _ => osum_comm s
    (fun τ => evo_charge (commute_num_cellMatrix S) (numOp_ann _) (tm s τ))
    fun τ => evo_charge (commute_num_cellMatrix S) (numOp_ann _) (tm s τ)

/-! ### Real matrices -/

section Real

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix with real entries. -/
def IsReal (X : Matrix n n ℂ) : Prop := X.map (starRingEnd ℂ) = X

theorem IsReal.mul {X Y : Matrix n n ℂ} (hX : IsReal X) (hY : IsReal Y) : IsReal (X * Y) := by
  unfold IsReal at *
  rw [Matrix.map_mul, hX, hY]

theorem IsReal.add {X Y : Matrix n n ℂ} (hX : IsReal X) (hY : IsReal Y) : IsReal (X + Y) := by
  unfold IsReal at *
  rw [Matrix.map_add _ (map_add _), hX, hY]

theorem IsReal.smul (r : ℝ) {X : Matrix n n ℂ} (hX : IsReal X) : IsReal ((r : ℂ) • X) := by
  unfold IsReal at *
  ext i k
  have := congrFun (congrFun hX i) k
  simp only [Matrix.map_apply] at this
  simp [this]

theorem IsReal.neg {X : Matrix n n ℂ} (hX : IsReal X) : IsReal (-X) := by
  have := hX.smul (-1)
  simpa using this

theorem isReal_zero : IsReal (0 : Matrix n n ℂ) := by
  ext i k
  simp

theorem isReal_one : IsReal (1 : Matrix n n ℂ) := by
  unfold IsReal
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem IsReal.sum {ι : Type*} (I : Finset ι) {X : ι → Matrix n n ℂ} (h : ∀ i ∈ I, IsReal (X i)) :
    IsReal (∑ i ∈ I, X i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using isReal_zero
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i I)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem IsReal.conjTranspose {X : Matrix n n ℂ} (hX : IsReal X) : IsReal Xᴴ := by
  unfold IsReal at *
  ext i k
  have := congrFun (congrFun hX k) i
  simp only [Matrix.map_apply] at this
  simp [this]

theorem IsReal.exp {X : Matrix n n ℂ} (hX : IsReal X) : IsReal (NormedSpace.exp X) := by
  have hmap : ∀ Y : Matrix n n ℂ, Y.map (starRingEnd ℂ) = Yᴴᵀ := fun Y => rfl
  unfold IsReal at *
  rw [hmap, ← Matrix.exp_conjTranspose, ← Matrix.exp_transpose, ← hmap, hX]

theorem IsReal.evo {H O : Matrix n n ℂ} (hH : IsReal H) (hO : IsReal O) (t : ℝ) :
    IsReal (evo H t O) := by
  rw [evo_eq]
  exact ((hH.smul t).exp.mul hO).mul (hH.smul (-t)).exp

theorem IsReal.osum {M : ℕ} {A B : Fin M → Matrix n n ℂ} (hA : ∀ τ, IsReal (A τ))
    (hB : ∀ τ, IsReal (B τ)) (s : ℝ) : IsReal (osum s A B) := by
  unfold MeissnerFlux.Src.osum
  refine IsReal.smul _ (IsReal.sum _ fun τ₁ _ => IsReal.sum _ fun τ₂ _ => ?_)
  unfold opair
  split_ifs
  · exact (hA _).mul (hB _)
  · exact ((hB _).mul (hA _)).neg
  · exact isReal_zero

theorem isReal_cellMatrix (S : CellData C) : IsReal (cellMatrix S) := by
  have hletter : ∀ l : Letter C, IsReal (singleCell l) := by
    intro l
    unfold singleCell
    split_ifs
    · exact IsReal.conjTranspose (ann_map_conj _)
    · exact ann_map_conj _
  unfold cellMatrix CellPoly.eval
  refine IsReal.sum _ fun w hw => ?_
  clear hw
  dsimp only
  rw [real_smul_op]
  refine IsReal.smul _ ?_
  induction w with
  | nil => simpa using isReal_one
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons]
    exact (hletter l).mul ih

theorem isReal_qM (S : CellData C) (s : ℝ) (M : ℕ) : IsReal (qM S s M) :=
  IsReal.sum _ fun _ _ => IsReal.sum _ fun _ _ => IsReal.smul _ (IsReal.osum
    (fun τ => IsReal.evo (isReal_cellMatrix S) (ann_map_conj _) (tm s τ))
    (fun τ => IsReal.evo (isReal_cellMatrix S) (ann_map_conj _) (tm s τ)) s)

end Real

end Model

end MeissnerFlux.Src
