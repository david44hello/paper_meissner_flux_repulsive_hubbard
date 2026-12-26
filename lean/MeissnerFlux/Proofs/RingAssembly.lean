-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.RingEval
public import MeissnerFlux.Proofs.RingAnti
public import MeissnerFlux.Proofs.RingMixed

/-!
# The facts about one ring, for the Fock space of the cell
-/

@[expose] public section

namespace MeissnerFlux.RingModel

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V : Matrix Conf (Finset RMode) ℝ} (hV : V * Vᵀ = 1)

include hV

theorem back_unit {x : Conf → ℝ} (hx : x ⬝ᵥ x = 1) : ∑ s, back V x s ^ 2 = 1 := by
  rw [← hx, ← back_dot hV, dotProduct]
  exact Finset.sum_congr rfl fun s _ => pow_two _

variable (hV' : Vᵀ * V = 1)

include hV'

/-- The lowest eigenvalue of the Hamiltonian of the cell. -/
noncomputable def ringEnergy : ℝ := E₂ - 2 * mu + (2 + 4 * (mu - 1))

theorem cellMatrix_sub (hann : ∀ m, cpx V * ann m = cpx (annM (code m)) * cpx V) :
    cellMatrix (hubbard 1 0 2 (mu - 1)) - (ringEnergy : ℂ) • 1 = theta hV hV' hamK := by
  rw [cellMatrix_eq hV hV' hann, ← real_smul_op, ← map_one (theta hV hV'), ← map_smul, ← map_sub]
  congr 1
  rw [hamK, ringEnergy]
  module

/-- An eigenvector of `hamK` with the eigenvalue zero. -/
theorem cellMatrix_back (hann : ∀ m, cpx V * ann m = cpx (annM (code m)) * cpx V)
    {x : Conf → ℝ} (hx : hamK *ᵥ x = 0) : cellMatrix (hubbard 1 0 2 (mu - 1)) *ᵥ cvec (back V x) =
      (ringEnergy : ℂ) • cvec (back V x) := by
  have key := theta_mulVec hV hV' hamK x
  rw [← cellMatrix_sub hV hV' hann, hx, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec] at key
  rw [sub_eq_iff_eq_add.1 key]
  funext s
  simp [back, cvec]

theorem cellNum_back (hann : ∀ m, cpx V * ann m = cpx (annM (code m)) * cpx V) {k : ℕ}
    {x : Conf → ℝ} (hx : Supp num k x) :
    cellNum (HSite 1) *ᵥ cvec (back V x) = (k : ℂ) • cvec (back V x) := by
  have hnum : numM *ᵥ x = (k : ℝ) • x := by
    funext s
    rw [numM_mulVec, Pi.smul_apply, smul_eq_mul]
    by_cases hs : num s = k
    · rw [hs]
    · rw [hx s hs, mul_zero, mul_zero]
  rw [cellNum_eq hV hV' hann, theta_mulVec, hnum]
  funext s
  simp [back, cvec, Matrix.mulVec_smul]

/-- The gap as an inequality between matrices. -/
theorem gap_cell (hann : ∀ m, cpx V * ann m = cpx (annM (code m)) * cpx V) :
    (cellMatrix (hubbard 1 0 2 (mu - 1)) - (ringEnergy : ℂ) • 1 - ((1 / 200 : ℝ) : ℂ) •
      (1 - ketBra (back V phi₄) (back V phi₄) - ketBra (back V phi₂) (back V phi₂))).PosSemidef := by
  have hX : cellMatrix (hubbard 1 0 2 (mu - 1)) - (ringEnergy : ℂ) • 1 - ((1 / 200 : ℝ) : ℂ) •
      (1 - ketBra (back V phi₄) (back V phi₄) - ketBra (back V phi₂) (back V phi₂)) =
      theta hV hV' (hamK - (1 / 200 : ℝ) • (1 - Matrix.vecMulVec phi₄ phi₄ -
        Matrix.vecMulVec phi₂ phi₂)) := by
    rw [cellMatrix_sub hV hV' hann, ketBra_back hV hV', ketBra_back hV hV', ← real_smul_op, map_sub,
      map_smul, map_sub, map_sub, map_one]
  rw [hX]
  refine theta_posSemidef hV hV' ?_ fun x => ?_
  · simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hamK_transpose,
      Matrix.transpose_vecMulVec]
  · have key := gap_form x
    have hform : ∀ v : Conf → ℝ, x ⬝ᵥ Matrix.vecMulVec v v *ᵥ x = (x ⬝ᵥ v) ^ 2 := by
      intro v
      rw [Matrix.vecMulVec_mulVec, dotProduct_comm v x]
      simp [dotProduct_smul, pow_two]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_sub, dotProduct_sub, hform,
      hform, smul_eq_mul]
    linarith

theorem pair_cell (hann : ∀ m, cpx V * ann m = cpx (annM (code m)) * cpx V) :
    matElt (back V phi₂) (cellPair (hubbard 1 0 2 (mu - 1))) (back V phi₄) ≠ 0 := by
  rw [cellPair_eq hV hV' hann, matElt_theta, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact Complex.ofReal_ne_zero.2 (mul_ne_zero (by norm_num) phi_pair_ne_zero)

/-! ### Matrix elements with `e^{-τK}` -/

section Elements

variable (hann : ∀ m, cpx V * ann m = cpx (annM (code m)) * cpx V) (τ : ℝ) (x y : Conf → ℝ)
  (a a' : RMode)

include hann

theorem elt_ann_ann : matElt (back V x) (ann a' * heat (cellMatrix (hubbard 1 0 2 (mu - 1)) -
    (ringEnergy : ℂ) • 1) τ * ann a) (back V y) =
      ((x ⬝ᵥ (annM (code a') * rheat hamK τ * annM (code a)) *ᵥ y : ℝ) : ℂ) := by
  rw [cellMatrix_sub hV hV' hann, ← theta_rheat, ← theta_ann hV hV' hann, ← theta_ann hV hV' hann,
    ← map_mul, ← map_mul, matElt_theta]

theorem elt_ann_cre : matElt (back V x) (ann a' * heat (cellMatrix (hubbard 1 0 2 (mu - 1)) -
    (ringEnergy : ℂ) • 1) τ * cre a) (back V y) =
      ((x ⬝ᵥ (annM (code a') * rheat hamK τ * (annM (code a))ᵀ) *ᵥ y : ℝ) : ℂ) := by
  rw [cellMatrix_sub hV hV' hann, ← theta_rheat, ← theta_ann hV hV' hann, ← theta_cre hV hV' hann,
    ← map_mul, ← map_mul, matElt_theta]

theorem elt_cre_ann : matElt (back V x) (cre a' * heat (cellMatrix (hubbard 1 0 2 (mu - 1)) -
    (ringEnergy : ℂ) • 1) τ * ann a) (back V y) =
      ((x ⬝ᵥ ((annM (code a'))ᵀ * rheat hamK τ * annM (code a)) *ᵥ y : ℝ) : ℂ) := by
  rw [cellMatrix_sub hV hV' hann, ← theta_rheat, ← theta_ann hV hV' hann, ← theta_cre hV hV' hann,
    ← map_mul, ← map_mul, matElt_theta]

/-- The integrand of the coupling of two rings. -/
theorem pairing_cell : ∑ a : RMode, ∑ a' : RMode,
    ((matElt (back V x) (ann a' * heat (cellMatrix (hubbard 1 0 2 (mu - 1)) -
        (ringEnergy : ℂ) • 1) τ * cre a) (back V x)).re *
      (matElt (back V y) (cre a' * heat (cellMatrix (hubbard 1 0 2 (mu - 1)) -
        (ringEnergy : ℂ) • 1) τ * ann a) (back V y)).re +
      (matElt (back V x) (cre a' * heat (cellMatrix (hubbard 1 0 2 (mu - 1)) -
        (ringEnergy : ℂ) • 1) τ * ann a) (back V x)).re *
      (matElt (back V y) (ann a' * heat (cellMatrix (hubbard 1 0 2 (mu - 1)) -
        (ringEnergy : ℂ) • 1) τ * cre a) (back V y)).re) = pairing x y τ := by
  simp only [elt_ann_cre hV hV' hann, elt_cre_ann hV hV' hann, Complex.ofReal_re, ← ups_dot,
    ← lows_dot]
  rw [sum_rmode]
  simp only [sum_rmode (M := ℝ), code_mode]
  unfold pairing gramSum
  simp only [← Finset.sum_add_distrib]

end Elements

end MeissnerFlux.RingModel
