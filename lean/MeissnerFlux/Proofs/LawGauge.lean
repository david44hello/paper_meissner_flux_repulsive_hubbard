-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.RPFinal

/-!
# Gauge transformations of the lattice model
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux.Law

open scoped Matrix

section General

variable {M : Type*} [Fintype M] [LinearOrder M]

/-- The gauge transformation with the phase `φ m` for each electron in the mode `m`. -/
noncomputable def gaugeOp (φ : M → ℝ) : Op M :=
  Matrix.diagonal fun s => Complex.exp (Complex.I * (∑ m ∈ s, φ m : ℝ))

private theorem star_exp_I (r : ℝ) :
    star (Complex.exp (Complex.I * r)) = Complex.exp (-(Complex.I * r)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

private theorem gaugeOp_conjTranspose (φ : M → ℝ) : (gaugeOp φ)ᴴ =
    Matrix.diagonal fun s => Complex.exp (-(Complex.I * (∑ m ∈ s, φ m : ℝ))) := by
  unfold gaugeOp
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  exact star_exp_I _

theorem gaugeOp_unitary (φ : M → ℝ) : (gaugeOp φ)ᴴ * gaugeOp φ = 1 := by
  rw [gaugeOp_conjTranspose, gaugeOp, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext s
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

theorem gaugeOp_ann (φ : M → ℝ) (m : M) : gaugeOp φ * ann m * (gaugeOp φ)ᴴ =
    Complex.exp (-(Complex.I * (φ m : ℝ))) • ann m := by
  ext s t
  rw [gaugeOp_conjTranspose, gaugeOp, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul]
  unfold ann
  split_ifs with h
  · obtain ⟨hm, rfl⟩ := h
    rw [mul_right_comm, ← Complex.exp_add]
    congr 2
    rw [← Finset.add_sum_erase t φ hm]
    push_cast
    ring
  · simp

theorem gaugeOp_cre (φ : M → ℝ) (m : M) : gaugeOp φ * cre m * (gaugeOp φ)ᴴ =
    Complex.exp (Complex.I * (φ m : ℝ)) • cre m := by
  have h := congrArg Matrix.conjTranspose (gaugeOp_ann φ m)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul, ← Matrix.mul_assoc, ← star_exp_I, star_star] at h
  exact h

/-- The map `X ↦ U X Uᴴ` of a gauge transformation as a homomorphism. -/
private noncomputable def gaugeHom (φ : M → ℝ) : Op M →ₐ[ℂ] Op M :=
  AlgHom.ofLinearMap
    { toFun := fun X => gaugeOp φ * X * (gaugeOp φ)ᴴ
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X => by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    (by
      change gaugeOp φ * 1 * (gaugeOp φ)ᴴ = 1
      rw [Matrix.mul_one, mul_eq_one_comm.1 (gaugeOp_unitary φ)])
    (fun X Y => by
      change gaugeOp φ * (X * Y) * (gaugeOp φ)ᴴ =
        gaugeOp φ * X * (gaugeOp φ)ᴴ * (gaugeOp φ * Y * (gaugeOp φ)ᴴ)
      calc gaugeOp φ * (X * Y) * (gaugeOp φ)ᴴ
          = gaugeOp φ * X * 1 * Y * (gaugeOp φ)ᴴ := by
            simp only [Matrix.mul_assoc, Matrix.one_mul]
        _ = _ := by rw [← gaugeOp_unitary φ]; simp only [Matrix.mul_assoc])

private theorem gaugeHom_apply (φ : M → ℝ) (X : Op M) :
    gaugeHom φ X = gaugeOp φ * X * (gaugeOp φ)ᴴ := rfl

end General

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

private theorem gaugeHom_cellLetter (S : CellData C) (φ : Torus d L → ℝ) (x : Torus d L) :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ l : Letter C, gaugeHom (fun m : Mode d L C => φ m.cell) (cellLetter S x l) =
      (if l.2.2 then u else u⁻¹) • cellLetter S x l := by
  have ha : ∀ i σ, gaugeHom (fun m : Mode d L C => φ m.cell) (c x i σ) =
      Complex.exp (-(Complex.I * φ x)) • c x i σ := fun i σ => gaugeOp_ann _ _
  have hc : ∀ i σ, gaugeHom (fun m : Mode d L C => φ m.cell) (cd x i σ) =
      Complex.exp (Complex.I * φ x) • cd x i σ := fun i σ => gaugeOp_cre _ _
  by_cases hx : eps x = 1
  · refine ⟨Complex.exp (Complex.I * φ x), Complex.exp_ne_zero _, fun l => ?_⟩
    unfold cellLetter
    rw [ite_eq_left hx]
    split_ifs
    · exact hc _ _
    · rw [ha, Complex.exp_neg]
  · refine ⟨Complex.exp (-(Complex.I * φ x)), Complex.exp_ne_zero _, fun l => ?_⟩
    unfold cellLetter
    rw [ite_eq_right hx]
    split_ifs
    · rw [map_smul, ha, smul_comm]
    · rw [map_smul, hc, smul_comm, Complex.exp_neg, inv_inv]

private theorem prod_letter_sign (u : ℂ) (w : List (Letter C)) :
    (w.map fun l => if l.2.2 then u else u⁻¹).prod =
      u ^ (w.countP fun l => l.2.2) * u⁻¹ ^ (w.countP fun l => !l.2.2) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.countP_cons, List.countP_cons]
    cases b.2.2 <;> simp [pow_succ] <;> ring

private theorem gaugeHom_cellHam (S : CellData C) (φ : Torus d L → ℝ) (x : Torus d L) :
    gaugeHom (fun m : Mode d L C => φ m.cell) (cellHam S x) = cellHam S x := by
  obtain ⟨u, hu, hl⟩ := gaugeHom_cellLetter S φ x
  unfold cellHam CellPoly.eval
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [real_smul_op, map_smul, map_list_prod, List.map_map]
  congr 1
  have e : (gaugeHom (fun m : Mode d L C => φ m.cell) ∘ cellLetter S x) =
      fun l => (if l.2.2 then u else u⁻¹) • cellLetter S x l := funext hl
  rw [e, list_smul_prod, prod_letter_sign, S.ham_balanced w hw, ← mul_pow, mul_inv_cancel₀ hu,
    one_pow, one_smul]

private theorem gaugeHom_hop (S : CellData C) (φ : Torus d L → ℝ) (x : Torus d L) (j : Fin d)
    (A : ℝ) : gaugeHom (fun m : Mode d L C => φ m.cell) (hop S x j A) =
      hop S x j (A + φ x - φ (x + unitVec j)) := by
  have ha : ∀ (y : Torus d L) i σ, gaugeHom (fun m : Mode d L C => φ m.cell) (c y i σ) =
      Complex.exp (-(Complex.I * φ y)) • c y i σ := fun y i σ => gaugeOp_ann _ _
  have hc : ∀ (y : Torus d L) i σ, gaugeHom (fun m : Mode d L C => φ m.cell) (cd y i σ) =
      Complex.exp (Complex.I * φ y) • cd y i σ := fun y i σ => gaugeOp_cre _ _
  unfold hop
  simp only [map_smul, map_sum, map_add, map_mul, ha, hc, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← Complex.exp_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 3 <;> push_cast <;> ring

/-- Without a pair field a gauge transformation of the cells changes only the vector
potential. -/
theorem gaugeOp_hamGen (S : CellData C) (t' : ℝ) (φ : Torus d L → ℝ) (A : Bond d L → ℝ) :
    gaugeOp (fun m : Mode d L C => φ m.cell) * hamGen S t' 0 A *
        (gaugeOp fun m : Mode d L C => φ m.cell)ᴴ =
      hamGen S t' 0 fun b => A b + φ b.1 - φ (bondEnd b) := by
  rw [← gaugeHom_apply]
  unfold hamGen siteTerm
  simp only [Complex.ofReal_zero, zero_smul, sub_zero, map_add, map_sum, map_smul,
    gaugeHom_cellHam, gaugeHom_hop, bondEnd]

/-- The partition function is invariant under a unitary transformation. -/
theorem trace_exp_conj {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : Uᴴ * U = 1) (X : Matrix n n ℂ) :
    (NormedSpace.exp (U * X * Uᴴ)).trace = (NormedSpace.exp X).trace := by
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv hU
  rw [← hinv, Matrix.exp_conj U _ (IsUnit.of_mul_eq_one_right Uᴴ hU), hinv,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

end MeissnerFlux.Law
