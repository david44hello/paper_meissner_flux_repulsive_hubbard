-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.CellMap

/-!
# The doublet of one cell

Matrix units of the doublet, the spectral decomposition of `𝔥 - E₀`, and the numbers of electrons.
-/

@[expose] public section

namespace MeissnerFlux.OneScale

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {C : Type} [Fintype C] {S : CellData C} (G : GoodCell S)

/-! ### The number operator is diagonal -/

theorem cellNum_eq : cellNum C = Matrix.diagonal fun s => (s.card : ℂ) := by
  have h1 : ∀ m : Mode 0 1 C, (cre m * ann m : CellOp C) =
      Matrix.diagonal fun s => if m ∈ s then (1 : ℂ) else 0 := by
    intro m
    have key := number_eq_diagonal m
    have h2 : (cre m * ann m : CellOp C) =
        (1 / 2 : ℂ) • ((1 : CellOp C) - (1 - (2 : ℂ) • (cre m * ann m))) := by module
    rw [h2, key]
    ext s t
    by_cases hst : s = t
    · subst hst
      by_cases hm : m ∈ s <;> simp [hm]
      norm_num
    · simp [hst]
  unfold cellNum
  rw [Finset.sum_congr rfl fun m _ => h1 m]
  ext s t
  rw [Matrix.sum_apply]
  by_cases hst : s = t
  · subst hst
    simp
  · simp [hst]

/-! ### The two states -/

/-- The state `o` for `true`, `p` for `false`. -/
def vec (r : Bool) : Finset (Mode 0 1 C) → ℝ := if r then G.o else G.p

/-- The number of electrons in the two states. -/
def num (C : Type) [Fintype C] (r : Bool) : ℂ :=
  if r then (Fintype.card C : ℂ) else (Fintype.card C : ℂ) - 2

/-- The matrix units `|r⟩⟨s|` of the doublet. -/
def munit (r s : Bool) : CellOp C := ketBra (vec G r) (vec G s)

theorem vec_num (r : Bool) : cellNum C *ᵥ cvec (vec G r) = num C r • cvec (vec G r) := by
  cases r
  · simpa [vec, num] using G.p_num
  · simpa [vec, num] using G.o_num

theorem vec_eigen (r : Bool) : G.h₀ *ᵥ cvec (vec G r) = 0 := by
  unfold GoodCell.h₀
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  cases r
  · simpa [vec] using G.p_eigen
  · simpa [vec] using G.o_eigen

theorem vec_card {r : Bool} {s : Finset (Mode 0 1 C)} (h : vec G r s ≠ 0) :
    (s.card : ℂ) = num C r := by
  have h1 := congrFun (vec_num G r) s
  rw [cellNum_eq, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : cvec (vec G r) s ≠ 0 := by
    simpa [cvec] using h
  exact mul_right_cancel₀ h2 h1

theorem num_ne : num C true ≠ num C false := by
  intro h
  have h1 : (2 : ℂ) = 0 := by
    simp only [num, ite_true, Bool.false_eq_true, ite_false] at h
    linear_combination h
  exact two_ne_zero h1

theorem vec_even {r : Bool} {s : Finset (Mode 0 1 C)} (h : vec G r s ≠ 0) : Even s.card := by
  have h1 := vec_card G h
  cases r
  · have h2 : s.card + 2 = Fintype.card C := by
      have : ((s.card + 2 : ℕ) : ℂ) = (Fintype.card C : ℕ) := by
        push_cast
        rw [h1]
        simp [num]
      exact_mod_cast this
    have h3 := G.even_card
    rw [← h2] at h3
    exact (Nat.even_add.1 h3).2 even_two
  · have h2 : s.card = Fintype.card C := by
      have : ((s.card : ℕ) : ℂ) = (Fintype.card C : ℕ) := by
        rw [h1]
        simp [num]
      exact_mod_cast this
    rw [h2]
    exact G.even_card

theorem vec_dot (r s : Bool) : cvec (vec G r) ⬝ᵥ cvec (vec G s) = if r = s then 1 else 0 := by
  by_cases hrs : r = s
  · subst hrs
    have h1 : ∑ t, vec G r t ^ 2 = 1 := by
      cases r
      · exact G.p_unit
      · exact G.o_unit
    have h2 : cvec (vec G r) ⬝ᵥ cvec (vec G r) = ((∑ t, vec G r t ^ 2 : ℝ) : ℂ) := by
      simp [dotProduct, cvec, sq]
    rw [h2, h1]
    simp
  · rw [ite_eq_right hrs]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases h1 : vec G r t = 0
    · simp [cvec, h1]
    · by_cases h2 : vec G s t = 0
      · simp [cvec, h2]
      · have h3 := (vec_card G h1).symm.trans (vec_card G h2)
        exfalso
        cases r <;> cases s
        · exact hrs rfl
        · exact num_ne h3.symm
        · exact num_ne h3
        · exact hrs rfl

theorem star_cvec (v : Finset (Mode 0 1 C) → ℝ) : star (cvec v) = cvec v := by
  ext s
  simp [cvec]

/-! ### The matrix units -/

theorem munit_mul (r s r' s' : Bool) :
    munit G r s * munit G r' s' = if s = r' then munit G r s' else 0 := by
  unfold munit ketBra
  rw [Matrix.vecMulVec_mul_vecMulVec, vec_dot]
  split_ifs <;> simp

theorem munit_adjoint (r s : Bool) : (munit G r s)ᴴ = munit G s r := by
  unfold munit ketBra
  rw [Matrix.conjTranspose_vecMulVec, star_cvec, star_cvec]

theorem munit_trace (r s : Bool) : (munit G r s).trace = if r = s then 1 else 0 := by
  unfold munit ketBra
  rw [Matrix.trace_vecMulVec, vec_dot]

theorem parity_mulVec (r : Bool) : parity (Mode 0 1 C) *ᵥ cvec (vec G r) = cvec (vec G r) := by
  ext s
  unfold parity
  rw [Matrix.mulVec_diagonal]
  by_cases h : vec G r s = 0
  · simp [cvec, h]
  · rw [(vec_even G h).neg_one_pow, one_mul]

theorem parity_adjoint {M : Type*} [Fintype M] [LinearOrder M] : (parity M)ᴴ = parity M := by
  unfold parity
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  simp

theorem parity_munit (r s : Bool) : parity (Mode 0 1 C) * munit G r s = munit G r s := by
  unfold munit ketBra
  rw [Matrix.mul_vecMulVec, parity_mulVec]

theorem munit_parity (r s : Bool) : munit G r s * parity (Mode 0 1 C) = munit G r s := by
  have h := congrArg Matrix.conjTranspose (parity_munit G s r)
  rwa [Matrix.conjTranspose_mul, munit_adjoint, parity_adjoint] at h

theorem munit_even (r s : Bool) : IsEvenOp (munit G r s) := by
  unfold IsEvenOp
  rw [parity_munit, munit_parity]

theorem proj_eq : G.proj = munit G true true + munit G false false := by
  simp [GoodCell.proj, munit, vec]

theorem flip_eq : G.flip = munit G false true + munit G true false := by
  simp [GoodCell.flip, munit, vec]

theorem proj_mul_munit (r s : Bool) : G.proj * munit G r s = munit G r s := by
  rw [proj_eq, Matrix.add_mul, munit_mul, munit_mul]
  cases r <;> simp

theorem munit_mul_proj (r s : Bool) : munit G r s * G.proj = munit G r s := by
  rw [proj_eq, Matrix.mul_add, munit_mul, munit_mul]
  cases s <;> simp

theorem proj_mul_proj : G.proj * G.proj = G.proj := by
  conv_lhs => rw [proj_eq G, Matrix.mul_add, ← proj_eq G, proj_mul_munit, proj_mul_munit]
  exact (proj_eq G).symm

theorem proj_adjoint : G.projᴴ = G.proj := by
  rw [proj_eq, Matrix.conjTranspose_add, munit_adjoint, munit_adjoint]

theorem parity_proj : parity (Mode 0 1 C) * G.proj = G.proj := by
  rw [proj_eq, Matrix.mul_add, parity_munit, parity_munit]

theorem proj_parity : G.proj * parity (Mode 0 1 C) = G.proj := by
  rw [proj_eq, Matrix.add_mul, munit_parity, munit_parity]

theorem proj_even : IsEvenOp G.proj := by
  unfold IsEvenOp
  rw [parity_proj, proj_parity]

/-- An operator between two projections onto the doublet is a combination of matrix units. -/
theorem proj_mul_mul_proj (X : CellOp C) :
    G.proj * X * G.proj = ∑ r, ∑ s, matElt (vec G r) X (vec G s) • munit G r s := by
  have key : ∀ r s : Bool, munit G r r * X * munit G s s =
      matElt (vec G r) X (vec G s) • munit G r s := by
    intro r s
    unfold munit ketBra matElt
    rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, ← Matrix.dotProduct_mulVec,
      Matrix.vecMulVec_smul]
  rw [proj_eq]
  simp only [Matrix.add_mul, Matrix.mul_add, key, Fintype.sum_bool]
  abel

/-- An odd operator has no matrix elements in the doublet. -/
theorem proj_odd_proj {X : CellOp C} (hX : IsOddOp X) : G.proj * X * G.proj = 0 := by
  have h1 : G.proj * X * G.proj = -(G.proj * X * G.proj) := by
    calc G.proj * X * G.proj
        = G.proj * parity (Mode 0 1 C) * X * (parity (Mode 0 1 C) * G.proj) := by
          rw [parity_proj, proj_parity]
      _ = G.proj * (parity (Mode 0 1 C) * X * parity (Mode 0 1 C)) * G.proj := by
          simp only [Matrix.mul_assoc]
      _ = -(G.proj * X * G.proj) := by rw [hX]; simp
  have h2 : (2 : ℂ) • (G.proj * X * G.proj) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

theorem matElt_mul_munit (X : CellOp C) (r s : Bool) :
    matElt (vec G r) X (vec G s) = (munit G s r * X).trace := by
  unfold munit ketBra matElt
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, Matrix.dotProduct_mulVec,
    dotProduct_comm]

/-! ### The Hamiltonian of the cell -/

theorem h₀_isHermitian : (G.h₀).IsHermitian := by
  unfold GoodCell.h₀
  refine S.ham_selfAdjoint.sub ?_
  exact IsHermitian.real_smul_complex Matrix.isHermitian_one _

theorem h₀_mul_munit (r s : Bool) : G.h₀ * munit G r s = 0 := by
  unfold munit ketBra
  rw [Matrix.mul_vecMulVec, vec_eigen, Matrix.zero_vecMulVec]

theorem munit_mul_h₀ (r s : Bool) : munit G r s * G.h₀ = 0 := by
  have h := congrArg Matrix.conjTranspose (h₀_mul_munit G s r)
  rwa [Matrix.conjTranspose_mul, munit_adjoint, (h₀_isHermitian G).eq,
    Matrix.conjTranspose_zero] at h

theorem h₀_mul_proj : G.h₀ * G.proj = 0 := by
  rw [proj_eq, Matrix.mul_add, h₀_mul_munit, h₀_mul_munit, add_zero]

theorem proj_mul_h₀ : G.proj * G.h₀ = 0 := by
  rw [proj_eq, Matrix.add_mul, munit_mul_h₀, munit_mul_h₀, add_zero]

theorem h₀_gap : (G.h₀ - (G.g₀ : ℂ) • (1 - G.proj)).PosSemidef := by
  have h := G.gap
  unfold GoodCell.h₀ GoodCell.proj
  rwa [← sub_sub]

theorem one_sub_proj_adjoint : (1 - G.proj)ᴴ = 1 - G.proj := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, proj_adjoint]

theorem one_sub_proj_sq : (1 - G.proj) * (1 - G.proj) = 1 - G.proj := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, proj_mul_proj]
  simp

theorem one_sub_proj_posSemidef : (1 - G.proj).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1 - G.proj)
  rwa [one_sub_proj_adjoint, one_sub_proj_sq] at h

theorem h₀_posSemidef : (G.h₀).PosSemidef := by
  have h1 := (h₀_gap G).add ((one_sub_proj_posSemidef G).smul
    (show (0 : ℂ) ≤ (G.g₀ : ℂ) by exact_mod_cast G.g₀_pos.le))
  rwa [sub_add_cancel] at h1

theorem cellMatrix_even : IsEvenOp (cellMatrix S) := by
  have h1 : ∀ l : Letter C, IsOddOp (singleCell l) := by
    intro l
    unfold singleCell
    split_ifs
    · exact isOddOp_cre _
    · exact isOddOp_ann _
  unfold cellMatrix CellPoly.eval Finsupp.sum
  refine IsEvenOp.sum _ _ fun w hw => ?_
  refine IsEvenOp.real_smul _ ?_
  unfold IsEvenOp
  rw [parity_conj_list _ fun X hX => by
    obtain ⟨l, _, rfl⟩ := List.mem_map.1 hX
    exact h1 l]
  have hb := S.ham_balanced w hw
  have hlen : w.length = 2 * w.countP fun l => l.2.2 := by
    have := List.length_eq_countP_add_countP (fun l : Letter C => l.2.2) (l := w)
    simp only [Bool.not_eq_true, Bool.decide_eq_false] at this
    omega
  rw [List.length_map, hlen, pow_mul]
  simp

theorem isEvenOp_one {M : Type*} [Fintype M] [LinearOrder M] : IsEvenOp (1 : Op M) := by
  unfold IsEvenOp
  rw [Matrix.mul_one, parity_mul_parity]

theorem IsEvenOp.sub {M : Type*} [Fintype M] [LinearOrder M] {X Y : Op M} (hX : IsEvenOp X)
    (hY : IsEvenOp Y) : IsEvenOp (X - Y) := by
  unfold IsEvenOp at *
  rw [Matrix.mul_sub, Matrix.sub_mul, hX, hY]

theorem h₀_even : IsEvenOp G.h₀ := by
  unfold GoodCell.h₀
  exact IsEvenOp.sub (cellMatrix_even) (isEvenOp_one.smul _)

/-! ### The number of electrons is conserved -/

theorem num_comm_ann (m : Mode 0 1 C) : cellNum C * ann m = ann m * cellNum C + (-1 : ℂ) • ann m := by
  rw [cellNum_eq]
  ext s t
  rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  unfold ann
  split_ifs with h
  · obtain ⟨hm, rfl⟩ := h
    have h1 := Finset.card_erase_add_one hm
    have h2 : (t.card : ℂ) = ((t.erase m).card : ℂ) + 1 := by exact_mod_cast h1.symm
    rw [h2]
    ring
  · simp

theorem cellNum_adjoint : (cellNum C)ᴴ = cellNum C := by
  rw [cellNum_eq, Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  simp

theorem num_comm_cre (m : Mode 0 1 C) : cellNum C * cre m = cre m * cellNum C + (1 : ℂ) • cre m := by
  have h := congrArg Matrix.conjTranspose (num_comm_ann m)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_smul, cellNum_adjoint] at h
  change cre m * cellNum C = cellNum C * cre m + star (-1 : ℂ) • cre m at h
  rw [h]
  simp

theorem num_comm_singleCell (l : Letter C) : cellNum C * singleCell l =
    singleCell l * cellNum C + (if l.2.2 then (1 : ℂ) else -1) • singleCell l := by
  unfold singleCell
  split_ifs
  · exact num_comm_cre _
  · exact num_comm_ann _

theorem cellNum_commute : Commute (cellNum C) (cellMatrix S) := by
  unfold cellMatrix CellPoly.eval Finsupp.sum
  refine Commute.sum_right _ _ _ fun w hw => ?_
  refine Commute.smul_right ?_ _
  have key : ∀ w : List (Letter C), cellNum C * (w.map singleCell).prod =
      (w.map singleCell).prod * cellNum C +
        ((w.countP (fun l => l.2.2) : ℂ) - w.countP (fun l => !l.2.2)) •
          (w.map singleCell).prod := by
    intro w
    induction w with
    | nil => simp
    | cons l w ih =>
      simp only [List.map_cons, List.prod_cons, List.countP_cons]
      rw [← Matrix.mul_assoc, num_comm_singleCell, Matrix.add_mul, Matrix.mul_assoc, ih,
        Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      cases l.2.2 <;> simp <;> module
  change _ = _
  rw [key, S.ham_balanced w hw, sub_self, zero_smul, add_zero]

theorem cellNum_commute_h₀ : Commute (cellNum C) G.h₀ := by
  unfold GoodCell.h₀
  exact cellNum_commute.sub_right ((Commute.one_right _).smul_right _)

theorem num_mul_munit (r s : Bool) : cellNum C * munit G r s = num C r • munit G r s := by
  unfold munit ketBra
  rw [Matrix.mul_vecMulVec, vec_num, Matrix.smul_vecMulVec]

theorem num_conj (r : Bool) : star (num C r) = num C r := by
  cases r <;> simp [num]

theorem munit_mul_num (r s : Bool) : munit G r s * cellNum C = num C s • munit G r s := by
  have h := congrArg Matrix.conjTranspose (num_mul_munit G s r)
  rwa [Matrix.conjTranspose_mul, munit_adjoint, cellNum_adjoint, Matrix.conjTranspose_smul,
    munit_adjoint, num_conj] at h

/-- The selection rule. -/
theorem matElt_eq_zero {X : CellOp C} {z : ℂ} (hX : cellNum C * X = X * cellNum C + z • X)
    {r s : Bool} (h : num C r - num C s ≠ z) : matElt (vec G r) X (vec G s) = 0 := by
  have h1 := congrArg (fun Y => (munit G s r * Y).trace) hX
  simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h1
  rw [← Matrix.mul_assoc, munit_mul_num, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ (cellNum C),
    ← Matrix.mul_assoc, num_mul_munit, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← matElt_mul_munit] at h1
  have h2 : (num C r - num C s - z) * matElt (vec G r) X (vec G s) = 0 := by
    linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h)

end MeissnerFlux.OneScale
