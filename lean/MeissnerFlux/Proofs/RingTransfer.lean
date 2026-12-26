-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Car
public import MeissnerFlux.Proofs.GoodCell
public import MeissnerFlux.Proofs.RingMatrix
public import MeissnerFlux.Proofs.RingHeat

/-!
# The transfer from the computable Fock space to the Fock space of one cell

The order of the modes of a cell is not known, so the signs in the matrices `ann` are not known.
But two families with the canonical anticommutation relations are unitarily equivalent, and here
the unitary matrix can be chosen real.
-/

@[expose] public section

namespace MeissnerFlux.RingModel

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

/-- The modes of a cell with one ring. -/
abbrev RMode : Type := Mode 0 1 (HSite 1)

/-! ### The numbers of the modes -/

/-- The mode with the number `k`. -/
def mode (k : Fin 8) : RMode :=
  ⟨0, ((⟨k.val % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4), (0 : Fin 1)),
    if k.val < 4 then Spin.up else Spin.down⟩

/-- The number of a mode. -/
def code (m : RMode) : Fin 8 :=
  match m.spin with
  | Spin.up => ⟨m.site.1.val, (ZMod.val_lt m.site.1).trans (by norm_num)⟩
  | Spin.down => ⟨m.site.1.val + 4, Nat.add_lt_add_right (ZMod.val_lt m.site.1) 4⟩

theorem code_mode : ∀ k, code (mode k) = k := by decide

theorem mode_code (m : RMode) : mode (code m) = m := by
  obtain ⟨x, ⟨r, a⟩, σ⟩ := m
  obtain rfl : x = 0 := Subsingleton.elim _ _
  obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
  change Fin 4 at r
  cases σ <;> fin_cases r <;> rfl

/-- The numbers of the modes as an equivalence. -/
def codeEquiv : RMode ≃ Fin 8 := ⟨code, mode, mode_code, code_mode⟩

theorem card_rmode : Fintype.card RMode = 8 := by
  rw [Fintype.card_congr codeEquiv, Fintype.card_fin]

/-! ### Real unitary equivalence -/

/-- A real matrix as a complex matrix. -/
abbrev cpx {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℂ := A.map Complex.ofRealHom

theorem cpx_transpose {m n : Type*} (A : Matrix m n ℝ) : cpx Aᵀ = (cpx A)ᴴ := by
  ext i j
  simp [cpx]

theorem isCar_annM : IsCar fun m : RMode => cpx (annM (code m)) := by
  constructor
  · intro i j
    rw [cpx, cpx, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), annM_anti]
    exact Matrix.map_zero _ (map_zero _)
  · intro i j
    rw [← cpx_transpose, cpx, cpx, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_add _ (map_add _), annM_mixed]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left (congrArg code hij)]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    · rw [ite_eq_right hij, ite_eq_right fun h : code i = code j => hij (codeEquiv.injective h)]
      exact Matrix.map_zero _ (map_zero _)

theorem exists_occ : ∀ s : Conf, s ≠ 0 → ∃ k, occ k s = true := by decide +kernel

/-- A real unitary matrix that maps the annihilation operators of the cell to the computable
ones. -/
theorem exists_transfer : ∃ V : Matrix Conf (Finset RMode) ℝ, Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
    ∀ m, cpx V * ann m = cpx (annM (code m)) * cpx V := by
  obtain ⟨W, hW, hW', hann⟩ := isCar_annM.exists_isometry_ann
    (by rw [card_rmode, Fintype.card_fin]; norm_num)
  have hcomm : ∀ m, W * ann m = cpx (annM (code m)) * W := by
    intro m
    rw [← hann m, Matrix.mul_assoc _ Wᴴ, hW, Matrix.mul_one]
  have hcommH : ∀ m, W * (ann m)ᴴ = cpx (annM (code m))ᵀ * W := by
    intro m
    rw [cpx_transpose, ← hann m, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, hW, Matrix.mul_one]
  have hvac : ∀ s, s ≠ 0 → W s ∅ = 0 := by
    intro s hs
    obtain ⟨k, hk⟩ := exists_occ s hs
    have key := congrFun (congrFun (hcomm (mode k)) (tog k s)) ∅
    rw [Matrix.mul_apply, Matrix.mul_apply, code_mode, Finset.sum_eq_single (f := fun t =>
      cpx (annM k) (tog k s) t * W t ∅) s] at key
    · have hzero : ∑ S, W (tog k s) S * ann (mode k) S ∅ = 0 :=
        Finset.sum_eq_zero fun S _ => by simp [ann]
      rw [hzero] at key
      have hentry : cpx (annM k) (tog k s) s = ((sg k s : ℤ) : ℂ) := by
        rw [cpx, Matrix.map_apply, annM, occ_tog_self, hk, tog_tog, sg_tog_self]
        simp
      have hsg : ((sg k s : ℤ) : ℂ) * ((sg k s : ℤ) : ℂ) = 1 := mod_cast sg_mul_self k s
      rw [hentry] at key
      calc W s ∅ = ((sg k s : ℤ) : ℂ) * (((sg k s : ℤ) : ℂ) * W s ∅) := by
            rw [← mul_assoc, hsg, one_mul]
        _ = 0 := by rw [← key, mul_zero]
    · intro t _ ht
      rw [cpx, Matrix.map_apply, annM, tog_tog, ite_eq_right fun h => ht h.2, map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hreal : ∀ S : Finset RMode, ∀ s, ∃ r : ℝ, W s S = r * W 0 ∅ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro s
      by_cases hs : s = 0
      · exact ⟨1, by rw [hs, Complex.ofReal_one, one_mul]⟩
      · exact ⟨0, by rw [hvac s hs, Complex.ofReal_zero, zero_mul]⟩
    | insert k T hk ih =>
      intro s
      choose r hr using ih
      have key := congrFun (congrFun (hcommH k) s) T
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (insert k T)] at key
      · have hentry : (ann k)ᴴ (insert k T) T = (((-1) ^ ((insert k T).filter (· < k)).card : ℝ) : ℂ) := by
          rw [Matrix.conjTranspose_apply, ann, ite_eq_left ⟨Finset.mem_insert_self k T,
            (Finset.erase_insert hk).symm⟩, jwSign]
          simp
        have hsq : (((-1) ^ ((insert k T).filter (· < k)).card : ℝ) : ℂ) *
            (((-1) ^ ((insert k T).filter (· < k)).card : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← mul_pow]
          norm_num
        have hsum : ∑ t, cpx (annM (code k))ᵀ s t * W t T =
            ((∑ t, (annM (code k))ᵀ s t * r t : ℝ) : ℂ) * W 0 ∅ := by
          rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hr t, Complex.ofReal_mul, mul_assoc]
          rfl
        rw [hentry, hsum] at key
        refine ⟨(∑ t, (annM (code k))ᵀ s t * r t) *
          (-1) ^ ((insert k T).filter (· < k)).card, ?_⟩
        rw [Complex.ofReal_mul, mul_right_comm, ← key, mul_assoc, hsq, mul_one]
      · intro S' _ hS'
        rw [Matrix.conjTranspose_apply, ann, ite_eq_right, star_zero, mul_zero]
        rintro ⟨hmem, herase⟩
        exact hS' (by rw [herase, Finset.insert_erase hmem])
      · intro h
        exact absurd (Finset.mem_univ _) h
  choose v hv using hreal
  let V : Matrix Conf (Finset RMode) ℝ := fun s S => v S s
  have hWV : W = (W 0 ∅) • cpx V := by
    ext s S
    rw [hv S s, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hnorm : star (W 0 ∅) * W 0 ∅ = 1 := by
    have key := congrFun (congrFun hW ∅) ∅
    rw [Matrix.mul_apply, Finset.sum_eq_single 0, Matrix.one_apply_eq,
      Matrix.conjTranspose_apply] at key
    · exact key
    · intro s _ hs
      rw [hvac s hs, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hne : W 0 ∅ ≠ 0 := right_ne_zero_of_mul_eq_one hnorm
  have hinj : ∀ {m n : Type} {A B : Matrix m n ℝ}, cpx A = cpx B → A = B := fun h =>
    Matrix.map_injective Complex.ofReal_injective h
  refine ⟨V, hinj ?_, hinj ?_, fun m => ?_⟩
  · rw [hWV, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hnorm,
      one_smul, ← cpx_transpose] at hW
    rw [cpx, Matrix.map_mul, hW]
    exact (Matrix.map_one _ (map_zero _) (map_one _)).symm
  · rw [hWV, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm,
      hnorm, one_smul, ← cpx_transpose] at hW'
    rw [cpx, Matrix.map_mul, hW']
    exact (Matrix.map_one _ (map_zero _) (map_one _)).symm
  · have key := hcomm m
    rw [hWV, Matrix.smul_mul, Matrix.mul_smul] at key
    exact smul_right_injective _ hne key

/-! ### The map between the operators -/

section Theta

variable {V : Matrix Conf (Finset RMode) ℝ}

/-- The operators of the model as operators on the Fock space of the cell. -/
noncomputable def theta (hV : V * Vᵀ = 1) (hV' : Vᵀ * V = 1) :
    Matrix Conf Conf ℝ →ₐ[ℝ] CellOp (HSite 1) :=
  Complex.ofRealAm.mapMatrix.comp
    { toFun := fun X => Vᵀ * X * V
      map_one' := by rw [Matrix.mul_one, hV']
      map_mul' := fun X Y => by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc (Vᵀ * X) V, ← Matrix.mul_assoc V, ← Matrix.mul_assoc V,
          hV, Matrix.one_mul, ← Matrix.mul_assoc]
      map_zero' := by rw [Matrix.mul_zero, Matrix.zero_mul]
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, hV'] }

theorem theta_apply (hV : V * Vᵀ = 1) (hV' : Vᵀ * V = 1) (X : Matrix Conf Conf ℝ) :
    theta hV hV' X = cpx (Vᵀ * X * V) := rfl

/-- A vector of the model as a vector of the Fock space of the cell. -/
def back (V : Matrix Conf (Finset RMode) ℝ) (x : Conf → ℝ) : Finset RMode → ℝ := Vᵀ *ᵥ x

theorem back_dot (hV : V * Vᵀ = 1) (x y : Conf → ℝ) : back V x ⬝ᵥ back V y = x ⬝ᵥ y := by
  rw [back, back, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]

theorem cvec_eq (v : Finset RMode → ℝ) : cvec v = Complex.ofRealHom ∘ v := rfl

theorem theta_mulVec (hV : V * Vᵀ = 1) (hV' : Vᵀ * V = 1) (X : Matrix Conf Conf ℝ)
    (x : Conf → ℝ) : theta hV hV' X *ᵥ cvec (back V x) = cvec (back V (X *ᵥ x)) := by
  have key : (Vᵀ * X * V) *ᵥ back V x = back V (X *ᵥ x) := by
    rw [back, back, Matrix.mulVec_mulVec, Matrix.mul_assoc, hV, Matrix.mul_one,
      Matrix.mulVec_mulVec]
  funext s
  rw [theta_apply, cvec_eq, cvec_eq, ← key, Function.comp_apply, RingHom.map_mulVec]

theorem matElt_theta (hV : V * Vᵀ = 1) (hV' : Vᵀ * V = 1) (X : Matrix Conf Conf ℝ)
    (x y : Conf → ℝ) : matElt (back V x) (theta hV hV' X) (back V y) = ((x ⬝ᵥ X *ᵥ y : ℝ) : ℂ) := by
  rw [matElt, theta_mulVec, cvec_eq, cvec_eq, ← back_dot hV]
  exact (RingHom.map_dotProduct Complex.ofRealHom _ _).symm

theorem ketBra_back (hV : V * Vᵀ = 1) (hV' : Vᵀ * V = 1) (x y : Conf → ℝ) :
    ketBra (back V x) (back V y) = theta hV hV' (Matrix.vecMulVec x y) := by
  rw [theta_apply, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose]
  ext s t
  simp [ketBra, cvec, back, cpx, Matrix.vecMulVec_apply]

theorem theta_transpose (hV : V * Vᵀ = 1) (hV' : Vᵀ * V = 1) (X : Matrix Conf Conf ℝ) :
    theta hV hV' Xᵀ = (theta hV hV' X)ᴴ := by
  rw [theta_apply, theta_apply, ← cpx_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

theorem theta_ann (hV : V * Vᵀ = 1) (hV' : Vᵀ * V = 1)
    (hann : ∀ m, cpx V * ann m = cpx (annM (code m)) * cpx V) (m : RMode) :
    theta hV hV' (annM (code m)) = ann m := by
  rw [theta_apply, cpx, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]
  have key := hann m
  rw [cpx, cpx] at key
  rw [← key, ← Matrix.mul_assoc, ← Matrix.map_mul, hV',
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]

theorem theta_cre (hV : V * Vᵀ = 1) (hV' : Vᵀ * V = 1)
    (hann : ∀ m, cpx V * ann m = cpx (annM (code m)) * cpx V) (m : RMode) :
    theta hV hV' (annM (code m))ᵀ = cre m := by
  rw [theta_transpose, theta_ann hV hV' hann, cre]

theorem theta_rheat (hV : V * Vᵀ = 1) (hV' : Vᵀ * V = 1) (K : Matrix Conf Conf ℝ) (τ : ℝ) :
    theta hV hV' (rheat K τ) = heat (theta hV hV' K) τ := by
  have hcont : Continuous (theta hV hV') :=
    LinearMap.continuous_of_finiteDimensional (theta hV hV').toLinearMap
  have hexp : theta hV hV' (NormedSpace.exp ((-τ) • K)) =
      NormedSpace.exp (theta hV hV' ((-τ) • K)) := by
    let _ : NormedAlgebra ℚ (Matrix Conf Conf ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
    let _ : NormedAlgebra ℚ (CellOp (HSite 1)) := NormedAlgebra.restrictScalars ℚ ℂ _
    exact NormedSpace.map_exp (theta hV hV') hcont _
  rw [rheat, heat, hexp, map_smul, real_smul_op, Complex.ofReal_neg]

/-- A positive real matrix is mapped to a positive matrix. -/
theorem theta_posSemidef (hV : V * Vᵀ = 1) (hV' : Vᵀ * V = 1) {X : Matrix Conf Conf ℝ}
    (hX : Xᵀ = X) (hpos : ∀ x, 0 ≤ x ⬝ᵥ X *ᵥ x) : (theta hV hV' X).PosSemidef := by
  obtain ⟨Q, ε, hQ, -, hdiag⟩ := exists_diag hX
  have hε : ∀ j, 0 ≤ ε j := by
    intro j
    have key := hpos (Q *ᵥ Pi.single j 1)
    have hcol : Qᵀ *ᵥ (Q *ᵥ Pi.single j 1) = Pi.single j 1 := by
      rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
    rw [hdiag, dot_diag, hcol, Finset.sum_eq_single j] at key
    · simpa using key
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsq : X = (Matrix.diagonal (fun j => √(ε j)) * Qᵀ)ᵀ *
      (Matrix.diagonal (fun j => √(ε j)) * Qᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Qᵀ, Matrix.diagonal_mul_diagonal,
      ← Matrix.mul_assoc]
    simp only [Real.mul_self_sqrt (hε _)]
    exact hdiag
  rw [hsq, map_mul, theta_transpose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

end Theta

end MeissnerFlux.RingModel
