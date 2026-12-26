-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Ring

/-!
# Projections onto two orthonormal vectors
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace CellRing

section TwoProj

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem vecMulVec_mulVec' (a b x : n → ℂ) :
    Matrix.vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mul_vecMulVec' (A : Matrix n n ℂ) (a b : n → ℂ) :
    A * Matrix.vecMulVec a b = Matrix.vecMulVec (A *ᵥ a) b := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `|a⟩⟨a|`. -/
def proj1 (a : n → ℂ) : Matrix n n ℂ := Matrix.vecMulVec a (star a)

theorem proj1_isHermitian (a : n → ℂ) : (proj1 a).IsHermitian := by
  ext i j
  simp [proj1, Matrix.vecMulVec_apply, mul_comm]

theorem proj1_mulVec (a x : n → ℂ) : proj1 a *ᵥ x = (star a ⬝ᵥ x) • a := vecMulVec_mulVec' _ _ _

theorem mul_proj1 (A : Matrix n n ℂ) (a : n → ℂ) (h : A *ᵥ a = 0) : A * proj1 a = 0 := by
  rw [proj1, mul_vecMulVec', h]
  ext i j
  simp [Matrix.vecMulVec_apply]

theorem proj1_mul_proj1 (a b : n → ℂ) :
    proj1 a * proj1 b = (star a ⬝ᵥ b) • Matrix.vecMulVec a (star b) := by
  rw [proj1, proj1, mul_vecMulVec', vecMulVec_mulVec']
  ext i j
  simp [Matrix.vecMulVec_apply, mul_assoc]

theorem star_dot_comm (a b : n → ℂ) : star b ⬝ᵥ a = star (star a ⬝ᵥ b) := by
  rw [Matrix.star_dotProduct]

variable {a b : n → ℂ}

theorem two_mul_two (ha : star a ⬝ᵥ a = 1) (hb : star b ⬝ᵥ b = 1) (hab : star a ⬝ᵥ b = 0) :
    (proj1 a + proj1 b) * (proj1 a + proj1 b) = proj1 a + proj1 b := by
  have hba : star b ⬝ᵥ a = 0 := by rw [star_dot_comm, hab, star_zero]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, proj1_mul_proj1, proj1_mul_proj1,
    proj1_mul_proj1, proj1_mul_proj1, ha, hb, hab, hba, one_smul, one_smul, zero_smul, zero_smul,
    add_zero, zero_add]
  rfl

theorem two_isHermitian (a b : n → ℂ) : (proj1 a + proj1 b).IsHermitian :=
  (proj1_isHermitian a).add (proj1_isHermitian b)

theorem proj1_posSemidef (a : n → ℂ) : (proj1 a).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star a

theorem two_mulVec (a b x : n → ℂ) :
    (proj1 a + proj1 b) *ᵥ x = (star a ⬝ᵥ x) • a + (star b ⬝ᵥ x) • b := by
  rw [Matrix.add_mulVec, proj1_mulVec, proj1_mulVec]

theorem two_mulVec_self (ha : star a ⬝ᵥ a = 1) (hb : star b ⬝ᵥ b = 1) (hab : star a ⬝ᵥ b = 0)
    (y z : ℂ) : (proj1 a + proj1 b) *ᵥ (y • a + z • b) = y • a + z • b := by
  have hba : star b ⬝ᵥ a = 0 := by rw [star_dot_comm, hab, star_zero]
  rw [two_mulVec]
  simp [dotProduct_add, dotProduct_smul, ha, hb, hab, hba]

/-- The square of a norm of a complex vector. -/
theorem star_dot_self (x : n → ℂ) : star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

/-- Two unit vectors with a large overlap have close projections. -/
theorem norm_proj1_sub_sq_le (ha : star a ⬝ᵥ a = 1) (hb : star b ⬝ᵥ b = 1) :
    ‖proj1 a - proj1 b‖ ^ 2 ≤ 2 - 2 * ‖star a ⬝ᵥ b‖ ^ 2 := by
  have hentry : ∀ i j, ((proj1 a - proj1 b) j i * (proj1 a - proj1 b) i j).re =
      ‖(proj1 a - proj1 b) i j‖ ^ 2 := fun i j => by
    have hh := ((proj1_isHermitian a).sub (proj1_isHermitian b)).apply j i
    rw [← hh, Complex.star_def, Complex.conj_mul']
    norm_cast
  have hfrob : ∑ i, ∑ j, ‖(proj1 a - proj1 b) i j‖ ^ 2 = 2 - 2 * ‖star a ⬝ᵥ b‖ ^ 2 := by
    have htr : ((proj1 a - proj1 b) * (proj1 a - proj1 b)).trace =
        (2 - 2 * ‖star a ⬝ᵥ b‖ ^ 2 : ℝ) := by
      have hba : star b ⬝ᵥ a = star (star a ⬝ᵥ b) := star_dot_comm a b
      have ht : ∀ x y : n → ℂ, (Matrix.vecMulVec x (star y)).trace = star y ⬝ᵥ x := fun x y => by
        rw [Matrix.trace_vecMulVec, dotProduct_comm]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, proj1_mul_proj1, proj1_mul_proj1,
        proj1_mul_proj1, proj1_mul_proj1, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
      simp only [Matrix.trace_smul, ht, ha, hb, hba, smul_eq_mul]
      have h1 : star a ⬝ᵥ b * star (star a ⬝ᵥ b) = ((‖star a ⬝ᵥ b‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj']
        norm_cast
      rw [h1, mul_comm (star (star a ⬝ᵥ b)), h1]
      push_cast
      ring
    have hre := congrArg Complex.re htr
    rw [Complex.ofReal_re, Matrix.trace] at hre
    rw [← hre, Finset.sum_comm]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hentry j i).symm
  rw [← hfrob]
  have hle := Matrix.l2_opNorm_le_frobenius_norm (proj1 a - proj1 b)
  rw [Matrix.frobenius_norm_def] at hle
  simp only [Real.rpow_two] at hle
  have hnn : 0 ≤ ∑ i, ∑ j, ‖(proj1 a - proj1 b) i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  calc ‖proj1 a - proj1 b‖ ^ 2
      ≤ ((∑ i, ∑ j, ‖(proj1 a - proj1 b) i j‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]

end TwoProj

end CellRing

end MeissnerFlux
