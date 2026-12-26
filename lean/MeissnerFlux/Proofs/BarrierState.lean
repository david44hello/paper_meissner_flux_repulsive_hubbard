-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.ThermalLimit

/-!
# States of finite matrices for Section 12

The state at the temperature `T` as a linear functional, the inequality of Cauchy and Schwarz, and
operators that change the number of particles by a fixed amount.
-/

@[expose] public section

namespace MeissnerFlux.Barrier

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- The state at the temperature `T` as a linear functional. -/
noncomputable def thLin (T : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] ℂ :=
  Matrix.traceLinearMap n ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (thermalDensity T H)

theorem thermal_eq_thLin (T : ℝ) (H X : Matrix n n ℂ) : thermal T H X = thLin T H X :=
  thermal_eq_trace H X T

theorem thermal_add (T : ℝ) (H X Y : Matrix n n ℂ) :
    thermal T H (X + Y) = thermal T H X + thermal T H Y := by
  simp only [thermal_eq_thLin, map_add]

theorem thermal_sub (T : ℝ) (H X Y : Matrix n n ℂ) :
    thermal T H (X - Y) = thermal T H X - thermal T H Y := by
  simp only [thermal_eq_thLin, map_sub]

theorem thermal_neg (T : ℝ) (H X : Matrix n n ℂ) : thermal T H (-X) = -thermal T H X := by
  simp only [thermal_eq_thLin, map_neg]

theorem thermal_smul (T : ℝ) (H X : Matrix n n ℂ) (z : ℂ) :
    thermal T H (z • X) = z * thermal T H X := by
  simp only [thermal_eq_thLin, map_smul, smul_eq_mul]

theorem thermal_sum {ι : Type*} (T : ℝ) (H : Matrix n n ℂ) (s : Finset ι) (X : ι → Matrix n n ℂ) :
    thermal T H (∑ i ∈ s, X i) = ∑ i ∈ s, thermal T H (X i) := by
  simp only [thermal_eq_thLin, map_sum]

/-- The sum of the squares of the entries. -/
noncomputable def frob (A : Matrix n n ℂ) : ℝ := ∑ i, ∑ k, ‖A i k‖ ^ 2

omit [DecidableEq n] [Nonempty n] in
theorem frob_nonneg (A : Matrix n n ℂ) : 0 ≤ frob A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Nonempty n] in
theorem frob_mul_le (A M : Matrix n n ℂ) : frob (A * M) ≤ ‖A‖ ^ 2 * frob M := by
  have hcol : ∀ k, ∑ i, ‖(A * M) i k‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖M i k‖ ^ 2 := by
    intro k
    have key := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 (fun i => M i k))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) key 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    exact hsq
  unfold frob
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i k => ‖M i k‖ ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => hcol k

/-- The state as an inner product of matrices. -/
theorem exists_gram {H : Matrix n n ℂ} (hH : H.IsHermitian) (T : ℝ) :
    ∃ B : Matrix n n ℂ, ∀ X Y : Matrix n n ℂ, thermal T H (Xᴴ * Y) =
      ∑ i, ∑ k, starRingEnd ℂ ((X * B) i k) * (Y * B) i k := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix n n ℂ, thermalDensity T H = star B * B := by
    open scoped MatrixOrder in
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (thermalDensity_posSemidef hH T).nonneg
  refine ⟨Bᴴ, fun X Y => ?_⟩
  have h1 : (thermalDensity T H * (Xᴴ * Y)).trace = ((X * Bᴴ)ᴴ * (Y * Bᴴ)).trace := by
    rw [hB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [thermal_eq_trace, h1, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  rfl

theorem thermal_sq {H : Matrix n n ℂ} (hH : H.IsHermitian) (T : ℝ) :
    ∃ B : Matrix n n ℂ, (∀ X : Matrix n n ℂ, (thermal T H (Xᴴ * X)).re = frob (X * B)) ∧
      ∀ X Y : Matrix n n ℂ, ‖thermal T H (Xᴴ * Y)‖ ^ 2 ≤ frob (X * B) * frob (Y * B) := by
  obtain ⟨B, hB⟩ := exists_gram hH T
  refine ⟨B, fun X => ?_, fun X Y => ?_⟩
  · rw [hB, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · rw [hB]
    simp only [frob, ← Fintype.sum_prod_type']
    have h1 : ‖∑ x : n × n, starRingEnd ℂ ((X * B) x.1 x.2) * (Y * B) x.1 x.2‖ ≤
        ∑ x : n × n, ‖(X * B) x.1 x.2‖ * ‖(Y * B) x.1 x.2‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
      rw [norm_mul, RCLike.norm_conj]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

theorem thermal_sq_nonneg {H : Matrix n n ℂ} (hH : H.IsHermitian) (T : ℝ) (X : Matrix n n ℂ) :
    0 ≤ (thermal T H (Xᴴ * X)).re := by
  obtain ⟨B, hB, -⟩ := thermal_sq hH T
  rw [hB]
  exact frob_nonneg _

/-- The inequality of Cauchy and Schwarz. -/
theorem thermal_cauchy {H : Matrix n n ℂ} (hH : H.IsHermitian) (T : ℝ) (X Y : Matrix n n ℂ) :
    ‖thermal T H (Xᴴ * Y)‖ ≤
      Real.sqrt (thermal T H (Xᴴ * X)).re * Real.sqrt (thermal T H (Yᴴ * Y)).re := by
  obtain ⟨B, hB, hB2⟩ := thermal_sq hH T
  rw [hB, hB, ← Real.sqrt_mul (frob_nonneg _)]
  exact Real.le_sqrt_of_sq_le (hB2 X Y)

theorem thermal_sq_mul_le {H : Matrix n n ℂ} (hH : H.IsHermitian) (T : ℝ) (W X : Matrix n n ℂ) :
    (thermal T H ((W * X)ᴴ * (W * X))).re ≤ ‖W‖ ^ 2 * (thermal T H (Xᴴ * X)).re := by
  obtain ⟨B, hB, -⟩ := thermal_sq hH T
  rw [hB, hB, Matrix.mul_assoc]
  exact frob_mul_le _ _

theorem thermal_sq_le_norm {H : Matrix n n ℂ} (hH : H.IsHermitian) (T : ℝ) (X : Matrix n n ℂ) :
    (thermal T H (Xᴴ * X)).re ≤ ‖X‖ ^ 2 := by
  refine (Complex.re_le_norm _).trans ((norm_thermal_le hH _ T).trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]

theorem thermal_conjTranspose {H : Matrix n n ℂ} (hH : H.IsHermitian) (T : ℝ) (X : Matrix n n ℂ) :
    thermal T H Xᴴ = starRingEnd ℂ (thermal T H X) := by
  obtain ⟨B, hB⟩ := exists_gram hH T
  have h1 := hB X 1
  have h2 := hB 1 X
  rw [Matrix.mul_one] at h1
  rw [Matrix.conjTranspose_one, Matrix.one_mul] at h2
  rw [h1, h2]
  simp only [map_sum, map_mul, Complex.conj_conj, mul_comm]

/-! ### Operators that change the number of particles by `z` -/

/-- `[N, X] = z X`. -/
def IsGr (Nn : Matrix n n ℂ) (z : ℝ) (X : Matrix n n ℂ) : Prop := Nn * X - X * Nn = (z : ℂ) • X

section Graded

variable {Nn : Matrix n n ℂ} {z w : ℝ} {X Y : Matrix n n ℂ}

omit [DecidableEq n] [Nonempty n]

theorem IsGr.mul (hX : IsGr Nn z X) (hY : IsGr Nn w Y) : IsGr Nn (z + w) (X * Y) := by
  unfold IsGr at *
  calc Nn * (X * Y) - X * Y * Nn = (Nn * X - X * Nn) * Y + X * (Nn * Y - Y * Nn) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel
    _ = _ := by
        rw [hX, hY, Matrix.smul_mul, Matrix.mul_smul, Complex.ofReal_add, add_smul]

theorem IsGr.add (hX : IsGr Nn z X) (hY : IsGr Nn z Y) : IsGr Nn z (X + Y) := by
  unfold IsGr at *
  rw [smul_add, ← hX, ← hY, Matrix.mul_add, Matrix.add_mul]
  abel

theorem IsGr.smul (u : ℂ) (hX : IsGr Nn z X) : IsGr Nn z (u • X) := by
  unfold IsGr at *
  rw [smul_comm, ← hX, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

theorem IsGr.neg (hX : IsGr Nn z X) : IsGr Nn z (-X) := by
  have := hX.smul (-1)
  rwa [neg_one_smul] at this

theorem IsGr.sub (hX : IsGr Nn z X) (hY : IsGr Nn z Y) : IsGr Nn z (X - Y) := by
  rw [sub_eq_add_neg]
  exact hX.add hY.neg

theorem IsGr.zero : IsGr Nn z 0 := by
  unfold IsGr
  simp

theorem IsGr.sum {ι : Type*} (s : Finset ι) (g : ι → Matrix n n ℂ) (h : ∀ i ∈ s, IsGr Nn z (g i)) :
    IsGr Nn z (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsGr.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsGr.adjoint (hN : Nn.IsHermitian) (hX : IsGr Nn z X) : IsGr Nn (-z) Xᴴ := by
  unfold IsGr at *
  have h := congrArg Matrix.conjTranspose hX
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hN.eq,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] at h
  rw [Complex.ofReal_neg, neg_smul, ← h]
  abel

theorem isGr_zero_iff : IsGr Nn 0 X ↔ Commute Nn X := by
  unfold IsGr
  rw [Complex.ofReal_zero, zero_smul, sub_eq_zero]
  rfl

end Graded

/-- The mean value of an operator that changes the number of particles vanishes. -/
theorem IsGr.thermal_eq_zero {H Nn X : Matrix n n ℂ} (hH : H.IsHermitian) (hN : Commute Nn H)
    {z : ℝ} (hz : z ≠ 0) (hX : IsGr Nn z X) (T : ℝ) : thermal T H X = 0 := by
  have hc : Nn * thermalDensity T H = thermalDensity T H * Nn := thermalDensity_commute hH hN T
  have h1 : (thermalDensity T H * (Nn * X - X * Nn)).trace = 0 := by
    rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hc,
      Matrix.trace_mul_comm _ Nn, Matrix.mul_assoc, sub_self]
  rw [hX, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h1
  rw [thermal_eq_trace]
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hz)

end MeissnerFlux.Barrier
