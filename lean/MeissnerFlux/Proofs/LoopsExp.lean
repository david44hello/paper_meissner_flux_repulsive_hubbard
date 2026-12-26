-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.LoopsTrace

/-!
# Exponentials of hermitian matrices

The product formula of Trotter is copied from `MeissnerFlux/Proofs/Engine.lean` of this project,
where it is private.
-/

@[expose] public section

namespace MeissnerFlux.Loops

open scoped Matrix ComplexOrder

/-! ### The product formula of Trotter -/

section Trotter

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]

private theorem norm_exp_le_exp_norm [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (x : 𝔸) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  rw [NormedSpace.exp_eq_tsum ℂ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) x)).trans ?_
  refine Summable.tsum_le_tsum (fun k => ?_) (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) x)
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖x‖)
  rw [norm_smul, smul_eq_mul]
  gcongr
  · simp
  · exact norm_pow_le x k

-- Adapted from the Apache-2.0 Lean formalization of arXiv:2205.00835 in google-deepmind/formal-papers-2022.
private theorem norm_pow_sub_pow_le (x y : 𝔸) {b : ℝ} (hb : 1 ≤ b) (hx : ‖x‖ ≤ b)
    (hy : ‖y‖ ≤ b) (k : ℕ) : ‖x ^ k - y ^ k‖ ≤ k * b ^ k * ‖x - y‖ := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  induction k with
  | zero => simp
  | succ k ih =>
    have hxk : ‖x ^ k‖ ≤ b ^ (k + 1) :=
      ((norm_pow_le x k).trans (pow_le_pow_left₀ (norm_nonneg x) hx k)).trans
        (pow_le_pow_right₀ hb k.le_succ)
    have hsplit : x ^ (k + 1) - y ^ (k + 1) = x ^ k * (x - y) + (x ^ k - y ^ k) * y := by
      simp only [pow_succ, mul_sub, sub_mul]; abel
    calc ‖x ^ (k + 1) - y ^ (k + 1)‖
        ≤ ‖x ^ k‖ * ‖x - y‖ + ‖x ^ k - y ^ k‖ * ‖y‖ := by
          rw [hsplit]
          exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ b ^ (k + 1) * ‖x - y‖ + (k * b ^ k * ‖x - y‖) * b := by gcongr
      _ = ((k + 1 : ℕ) : ℝ) * b ^ (k + 1) * ‖x - y‖ := by push_cast; ring

-- Adapted from the Apache-2.0 Lean formalization of arXiv:2205.00835 in google-deepmind/formal-papers-2022.
private theorem tendsto_trotter_pow_of_normedRing [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (C A B : 𝔸) :
    Filter.Tendsto (fun k : ℕ => ((1 + (k : ℂ)⁻¹ • C) * (NormedSpace.exp ((k : ℂ)⁻¹ • A) *
      NormedSpace.exp ((k : ℂ)⁻¹ • B))) ^ k) Filter.atTop (nhds (NormedSpace.exp (C + A + B))) := by
  set f : ℂ → 𝔸 := fun t => (1 + t • C) * (NormedSpace.exp (t • A) * NormedSpace.exp (t • B))
    with hf
  set g : ℂ → 𝔸 := fun t => NormedSpace.exp (t • (C + A + B)) with hg
  set c : ℝ := ‖C‖ + ‖A‖ + ‖B‖ with hc
  have hderiv : HasDerivAt (fun t : ℂ => f t - g t) 0 0 := by
    have hlin : HasDerivAt (fun t : ℂ => 1 + t • C) C 0 :=
      HasDerivAt.const_add (1 : 𝔸) (by simpa using (hasDerivAt_id (0 : ℂ)).smul_const C)
    have hexp : ∀ X : 𝔸, HasDerivAt (fun t : ℂ => NormedSpace.exp (t • X)) X 0 := fun X => by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℂ) X (0 : ℂ)
    have h := (hlin.mul ((hexp A).mul (hexp B))).sub (hexp (C + A + B))
    simp only [Pi.mul_apply, zero_smul, NormedSpace.exp_zero, add_zero, mul_one, one_mul] at h
    convert h using 1
    abel
  have hdiff : Filter.Tendsto (fun k : ℕ => (k : ℝ) * ‖f (k : ℂ)⁻¹ - g (k : ℂ)⁻¹‖)
      Filter.atTop (nhds 0) := by
    refine ((hasDerivAt_iff_tendsto.mp hderiv).comp
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ))).congr fun k => ?_
    simp [hf, hg]
  have hnorm : ∀ (k : ℕ) (X : 𝔸), ‖(k : ℂ)⁻¹ • X‖ = (k : ℝ)⁻¹ * ‖X‖ := fun k X => by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
  have hfb : ∀ k : ℕ, ‖f (k : ℂ)⁻¹‖ ≤ Real.exp ((k : ℝ)⁻¹ * c) := fun k => by
    have h1 : ‖1 + (k : ℂ)⁻¹ • C‖ ≤ Real.exp ((k : ℝ)⁻¹ * ‖C‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, hnorm, add_comm]
      exact Real.add_one_le_exp _
    have h2 : ∀ X : 𝔸, ‖NormedSpace.exp ((k : ℂ)⁻¹ • X)‖ ≤ Real.exp ((k : ℝ)⁻¹ * ‖X‖) :=
      fun X => (norm_exp_le_exp_norm _).trans_eq (by rw [hnorm])
    calc ‖f (k : ℂ)⁻¹‖ ≤ ‖1 + (k : ℂ)⁻¹ • C‖ *
          (‖NormedSpace.exp ((k : ℂ)⁻¹ • A)‖ * ‖NormedSpace.exp ((k : ℂ)⁻¹ • B)‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp ((k : ℝ)⁻¹ * ‖C‖) *
          (Real.exp ((k : ℝ)⁻¹ * ‖A‖) * Real.exp ((k : ℝ)⁻¹ * ‖B‖)) := by
          gcongr
          · exact h2 A
          · exact h2 B
      _ = Real.exp ((k : ℝ)⁻¹ * c) := by
          rw [← Real.exp_add, ← Real.exp_add, hc]; congr 1; ring
  have hgb : ∀ k : ℕ, ‖g (k : ℂ)⁻¹‖ ≤ Real.exp ((k : ℝ)⁻¹ * c) := fun k => by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [hnorm]
    gcongr
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using hdiff.const_mul (Real.exp c))
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgk : g (k : ℂ)⁻¹ ^ k = NormedSpace.exp (C + A + B) := by
    let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
    simp only [hg]
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hk0',
      one_smul]
  rw [← hgk]
  refine (norm_pow_sub_pow_le _ _ (Real.one_le_exp (by positivity)) (hfb k) (hgb k) k).trans_eq ?_
  rw [← Real.exp_natCast_mul, mul_inv_cancel_left₀ hk0]
  ring

/-- The product formula of Trotter for matrices, with a linear factor for `C`. -/
theorem tendsto_trotter_pow {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (C A B : Matrix n n ℂ) :
    Filter.Tendsto (fun k : ℕ => ((1 + (k : ℂ)⁻¹ • C) * (NormedSpace.exp ((k : ℂ)⁻¹ • A) *
      NormedSpace.exp ((k : ℂ)⁻¹ • B))) ^ k) Filter.atTop (nhds (NormedSpace.exp (C + A + B))) :=
  open scoped Matrix.Norms.Operator in tendsto_trotter_pow_of_normedRing C A B

end Trotter

open scoped Matrix.Norms.L2Operator Pointwise

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem hasSum_exp_matrix (A : Matrix n n ℂ) :
    HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) (NormedSpace.exp A) :=
  NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A

theorem mul_exp_congr {P A C : Matrix n n ℂ} (hC : Commute P C)
    (h : P * A = P * C) : P * NormedSpace.exp A = P * NormedSpace.exp C := by
  have hpow : ∀ k : ℕ, P * A ^ k = P * C ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc P * A ^ (k + 1) = P * A ^ k * A := by rw [pow_succ, mul_assoc]
        _ = C ^ k * (P * A) := by rw [ih, (hC.pow_right k).eq, mul_assoc]
        _ = P * C ^ (k + 1) := by rw [h, ← mul_assoc, ← (hC.pow_right k).eq, mul_assoc, pow_succ]
  have h1 := (hasSum_exp_matrix A).mul_left P
  have h2 := (hasSum_exp_matrix C).mul_left P
  simp only [Matrix.mul_smul, hpow] at h1 h2
  exact h1.unique h2

theorem exp_mul_of_eigen {A F : Matrix n n ℂ} {a : ℂ} (h : A * F = a • F) :
    NormedSpace.exp A * F = Complex.exp a • F := by
  have hpow : ∀ k : ℕ, A ^ k * F = a ^ k • F := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, h, Matrix.mul_smul, ih, smul_smul, pow_succ']
  have h1 := (hasSum_exp_matrix A).mul_right F
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).smul_const F
  simp only [Matrix.smul_mul, hpow, smul_smul] at h1
  simp only [smul_eq_mul] at h2
  rw [Complex.exp_eq_exp_ℂ]
  exact h1.unique h2

theorem isHermitian_real_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) (r : ℝ) :
    ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

/-- The exponential of a hermitian matrix is a square. -/
theorem exp_eq_sq {A : Matrix n n ℂ} (hA : A.IsHermitian) (r : ℝ) :
    NormedSpace.exp ((r : ℂ) • A) =
      (NormedSpace.exp (((r / 2 : ℝ) : ℂ) • A))ᴴ * NormedSpace.exp (((r / 2 : ℝ) : ℂ) • A) := by
  rw [(isHermitian_real_smul hA (r / 2)).exp.eq, ← Matrix.exp_add_of_commute _ _ (Commute.refl _),
    ← add_smul]
  congr 2
  push_cast
  ring

theorem exp_pow (A : Matrix n n ℂ) (a : ℂ) (k : ℕ) :
    NormedSpace.exp (a • A) ^ k = NormedSpace.exp ((k * a) • A) := by
  rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

open scoped MatrixOrder in
theorem one_sub_exp_neg {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (1 - NormedSpace.exp (-A)).PosSemidef := by
  have h1 : IsSelfAdjoint (-A) := hA.1.neg
  rw [← Matrix.le_iff, ← CFC.real_exp_eq_normedSpace_exp h1]
  refine cfc_le_one _ _ fun x hx => ?_
  rw [Real.exp_le_one_iff]
  have h2 : spectrum ℝ (-A) = -spectrum ℝ A := (spectrum.neg_eq A).symm
  rw [h2, Set.mem_neg] at hx
  have h3 := spectrum_nonneg_of_nonneg hA.nonneg hx
  linarith

theorem frobenius_mul_le (C F : Matrix n n ℂ) :
    ((C * F) * (C * F)ᴴ).trace.re ≤ (C * Cᴴ).trace.re * (F * Fᴴ).trace.re := by
  simp only [trace_mul_conjTranspose_re, Fintype.sum_prod_type]
  have h1 : ∀ i j, ‖(C * F) i j‖ ^ 2 ≤ (∑ k, ‖C i k‖ ^ 2) * ∑ k, ‖F k j‖ ^ 2 := by
    intro i j
    rw [Matrix.mul_apply]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [norm_mul]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j).trans (le_of_eq ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]

/-- A real eigenvalue of `Cᴴ C` is at most the trace. -/
theorem eigen_le_trace {C F : Matrix n n ℂ} {μ : ℝ} (hF : F ≠ 0)
    (h : Cᴴ * C * F = (μ : ℂ) • F) : μ ≤ (Cᴴ * C).trace.re := by
  have hpos : 0 < (F * Fᴴ).trace.re := by
    refine lt_of_le_of_ne (Complex.le_def.1
      (Matrix.posSemidef_self_mul_conjTranspose F).trace_nonneg).1 fun h0 => hF ?_
    refine Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 (Complex.ext h0.symm ?_)
    exact (Complex.le_def.1 (Matrix.posSemidef_self_mul_conjTranspose F).trace_nonneg).2.symm
  have h1 := frobenius_mul_le C F
  have h2 : ((C * F) * (C * F)ᴴ).trace = μ * (F * Fᴴ).trace := by
    rw [Matrix.trace_mul_comm, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ,
      h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
  rw [h2, Complex.re_ofReal_mul, Matrix.trace_mul_comm C] at h1
  exact le_of_mul_le_mul_right h1 hpos

theorem sInf_spectrum_mem [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    sInf (spectrum ℝ A) ∈ spectrum ℝ A := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact (Set.range_nonempty _).csInf_mem (Set.finite_range _)

/-- For each eigenvalue there is a polynomial of the matrix which consists of eigenvectors. -/
theorem exists_eigen_polynomial [Nonempty n] {A : Matrix n n ℂ} {e : ℝ} (he : e ∈ spectrum ℝ A) :
    ∃ f : Polynomial ℂ, Polynomial.aeval A f ≠ 0 ∧
      A * Polynomial.aeval A f = (e : ℂ) • Polynomial.aeval A f := by
  have hint : IsIntegral ℂ A := Algebra.IsIntegral.isIntegral A
  have he' : (e : ℂ) ∈ spectrum ℂ A := (spectrum.algebraMap_mem_iff ℂ (R := ℝ)).2 he
  have hroot : (minpoly ℂ A).IsRoot (e : ℂ) := by
    have h1 := spectrum.subset_polynomial_aeval A (minpoly ℂ A) ⟨(e : ℂ), he', rfl⟩
    rw [minpoly.aeval, spectrum.zero_eq] at h1
    exact h1
  obtain ⟨f, hf⟩ := Polynomial.dvd_iff_isRoot.2 hroot
  have hne := minpoly.ne_zero hint
  have hf0 : f ≠ 0 := fun h => hne (by rw [hf, h, mul_zero])
  refine ⟨f, fun h => ?_, ?_⟩
  · have h1 := minpoly.degree_le_of_ne_zero ℂ A hf0 h
    rw [hf, Polynomial.degree_mul, Polynomial.degree_X_sub_C,
      Polynomial.degree_eq_natDegree hf0] at h1
    norm_cast at h1
    omega
  · have h1 := congrArg (Polynomial.aeval A) hf
    rw [minpoly.aeval, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_mul,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul] at h1
    exact sub_eq_zero.1 h1.symm

theorem posSemidef_sub_sInf [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (A - ((sInf (spectrum ℝ A) : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  have h1 : (A - ((sInf (spectrum ℝ A) : ℝ) : ℂ) • (1 : Matrix n n ℂ)).IsHermitian :=
    hA.sub (isHermitian_real_smul Matrix.isHermitian_one _)
  rw [h1.posSemidef_iff_eigenvalues_nonneg]
  intro i
  have h2 : h1.eigenvalues i ∈ spectrum ℝ
      (A - ((sInf (spectrum ℝ A) : ℝ) : ℂ) • (1 : Matrix n n ℂ)) := by
    rw [h1.spectrum_real_eq_range_eigenvalues]
    exact ⟨i, rfl⟩
  have h3 : ((sInf (spectrum ℝ A) : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
      algebraMap ℝ (Matrix n n ℂ) (sInf (spectrum ℝ A)) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    simp
  change (0 : ℝ) ≤ h1.eigenvalues i
  generalize h1.eigenvalues i = ev at h2 ⊢
  rw [h3, ← spectrum.sub_singleton_eq, Set.mem_sub] at h2
  obtain ⟨y, hy, w, hw, h4⟩ := h2
  rw [Set.mem_singleton_iff] at hw
  have h5 : sInf (spectrum ℝ A) ≤ y := by
    refine csInf_le ?_ hy
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).bddBelow
  linarith

/-- The trace of the exponential compared with a lower bound `c` of `A` on the range of `P`. -/
theorem trace_proj_exp_le {A P : Matrix n n ℂ} (hP : P.PosSemidef)
    (hPP : P * P = P) (hcomm : Commute P A) {c β : ℝ} (hβ : 0 ≤ β)
    (h : (P * A * P - (c : ℂ) • P).PosSemidef) :
    (P * NormedSpace.exp ((-β : ℂ) • A)).trace.re ≤ Real.exp (-β * c) * P.trace.re := by
  set Y := P * A * P - (c : ℂ) • P with hY
  have hPAP : P * A * P = P * A := by rw [mul_assoc, ← hcomm.eq, ← mul_assoc, hPP]
  have hPY : P * Y = Y := by
    rw [hY, mul_sub, Matrix.mul_smul, hPP, hPAP, ← mul_assoc, hPP]
  have hYP : Y * P = Y := by
    rw [hY, sub_mul, Matrix.smul_mul, hPP, mul_assoc, hPP]
  have h1 : P * NormedSpace.exp ((-β : ℂ) • A) =
      P * NormedSpace.exp ((-β * c : ℂ) • (1 : Matrix n n ℂ) + -((β : ℂ) • Y)) := by
    refine mul_exp_congr ?_ ?_
    · refine ((Commute.one_right P).smul_right _).add_right (Commute.neg_right ?_)
      exact Commute.smul_right (show P * Y = Y * P by rw [hPY, hYP]) _
    · rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, mul_neg, Matrix.mul_smul, hPY, hY,
        hPAP]
      module
  have h2 : NormedSpace.exp ((-β * c : ℂ) • (1 : Matrix n n ℂ) + -((β : ℂ) • Y)) =
      ((Real.exp (-β * c) : ℝ) : ℂ) • NormedSpace.exp (-((β : ℂ) • Y)) := by
    rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _)]
    have h3 := exp_mul_of_eigen (A := (-β * c : ℂ) • (1 : Matrix n n ℂ)) (F := 1)
      (a := (-β * c : ℂ)) (mul_one _)
    rw [mul_one] at h3
    rw [h3, Matrix.smul_mul, one_mul]
    push_cast
    rfl
  have hY' : ((β : ℂ) • Y).PosSemidef :=
    h.smul (show (0 : ℂ) ≤ (β : ℂ) by exact_mod_cast hβ)
  have h4 := trace_mul_re_nonneg hP (one_sub_exp_neg hY')
  rw [mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re] at h4
  rw [h1, h2, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

theorem trace_exp_bounds [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-β * sInf (spectrum ℝ H)) ≤ (NormedSpace.exp ((-β : ℂ) • H)).trace.re ∧
      (NormedSpace.exp ((-β : ℂ) • H)).trace.re ≤
        Fintype.card n * Real.exp (-β * sInf (spectrum ℝ H)) := by
  constructor
  · obtain ⟨f, hf0, hf⟩ := exists_eigen_polynomial (sInf_spectrum_mem hH)
    have h1 := exp_mul_of_eigen (A := (-β : ℂ) • H) (F := Polynomial.aeval H f)
      (a := (-β * sInf (spectrum ℝ H) : ℂ)) (by rw [Matrix.smul_mul, hf, smul_smul])
    have h2 := exp_eq_sq hH (-β)
    push_cast at h2
    rw [h2] at h1 ⊢
    refine eigen_le_trace hf0 (h1.trans ?_)
    push_cast
    rfl
  · have h1 := trace_proj_exp_le (P := (1 : Matrix n n ℂ)) (A := H) Matrix.PosSemidef.one
      (mul_one _) (Commute.one_left H) hβ (c := sInf (spectrum ℝ H))
      (by simpa using posSemidef_sub_sInf hH)
    rw [one_mul, Matrix.trace_one] at h1
    rw [mul_comm]
    simpa using h1

end MeissnerFlux.Loops
