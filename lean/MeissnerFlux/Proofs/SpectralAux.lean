-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Defs

/-!
# Traces and exponentials of Hermitian matrices in their eigenbases
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Matrices given by a unitary matrix and real eigenvalues -/

section Aux

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The Hermitian matrix with the eigenvectors `U` and the eigenvalues `e`. -/
noncomputable def sd (U : Matrix m m ℂ) (e : m → ℝ) : Matrix m m ℂ :=
  U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ

theorem exists_sd {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    ∃ (U : Matrix m m ℂ) (e : m → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ H = sd U e ∧
      hH.eigenvalues = e ∧ ∀ f : ℝ → ℝ, cfc f H = sd U (fun i => f (e i)) := by
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_, ?_, rfl, ?_⟩
  · exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  · exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  · conv_lhs => rw [hH.spectral_theorem]
    rfl
  · intro f
    rw [hH.cfc_eq f]
    rfl

theorem sd_isHermitian (U : Matrix m m ℂ) (e : m → ℝ) : (sd U e)ᴴ = sd U e := by
  unfold sd
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3
  funext i
  simp

theorem sd_mul {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) (a b : m → ℝ) :
    sd U a * sd U b = sd U (fun i => a i * b i) := by
  unfold sd
  calc U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i => (b i : ℂ)) * Uᴴ)
      = U * Matrix.diagonal (fun i => (a i : ℂ)) * (Uᴴ * U) *
        Matrix.diagonal (fun i => (b i : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
      simp only [Complex.ofReal_mul]

theorem sd_one {U : Matrix m m ℂ} (hU : U * Uᴴ = 1) : sd U (fun _ => 1) = 1 := by
  unfold sd
  simp [hU]

theorem sd_smul (U : Matrix m m ℂ) (e : m → ℝ) (c : ℝ) :
    (c : ℂ) • sd U e = sd U (fun i => c * e i) := by
  unfold sd
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  congr 3
  funext i
  simp

theorem sd_exp {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) (e : m → ℝ) :
    NormedSpace.exp (sd U e) = sd U (fun i => Real.exp (e i)) := by
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv hU
  have hunit : IsUnit U := ⟨⟨U, Uᴴ, mul_eq_one_comm.1 hU, hU⟩, rfl⟩
  unfold sd
  rw [← hinv, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal]
  congr 3
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

theorem trace_mul_sd (X U : Matrix m m ℂ) (p : m → ℝ) :
    (X * sd U p).trace = ∑ j, (Uᴴ * X * U) j j * p j := by
  unfold sd
  have hcyc : (X * (U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ)).trace =
      (Uᴴ * X * U * Matrix.diagonal (fun i => (p i : ℂ))).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hcyc, Matrix.trace]
  simp [Matrix.mul_diagonal]

theorem trace_sd {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) (p : m → ℝ) :
    (sd U p).trace = ((∑ j, p j : ℝ) : ℂ) := by
  have key := trace_mul_sd 1 U p
  rw [Matrix.one_mul, Matrix.mul_one, hU] at key
  rw [key]
  simp

/-- The trace of a product of two matrices in different eigenbases. -/
theorem trace_sd_mul_sd (U W : Matrix m m ℂ) (q g : m → ℝ) :
    (sd W q * sd U g).trace =
      ((∑ k, ∑ l, Complex.normSq ((Wᴴ * U) k l) * (q k * g l) : ℝ) : ℂ) := by
  have hcyc : (sd W q * sd U g).trace = (Matrix.diagonal (fun i => (q i : ℂ)) *
      ((Wᴴ * U) * Matrix.diagonal (fun i => (g i : ℂ)) * (Wᴴ * U)ᴴ)).trace := by
    unfold sd
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc W,
      Matrix.mul_assoc W, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hcyc, Matrix.trace]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, ← Complex.mul_conj]
  simp only [RCLike.star_def]
  ring

theorem row_sum {S : Matrix m m ℂ} (hS : S * Sᴴ = 1) (k : m) :
    ∑ l, Complex.normSq (S k l) = 1 := by
  have key := congrFun (congrFun hS k) k
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at key
  have hre := congrArg Complex.re key
  rw [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]

theorem col_sum {S : Matrix m m ℂ} (hS : Sᴴ * S = 1) (l : m) :
    ∑ k, Complex.normSq (S k l) = 1 := by
  have key := row_sum (S := Sᴴ) (by rwa [Matrix.conjTranspose_conjTranspose]) l
  rw [← key]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.normSq_conj]

theorem overlap_unitary {U W : Matrix m m ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1) :
    (Wᴴ * U) * (Wᴴ * U)ᴴ = 1 ∧ (Wᴴ * U)ᴴ * (Wᴴ * U) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hU', Matrix.one_mul, hW]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc W, hW', Matrix.one_mul, hU]

/-! ### The norm -/

omit [DecidableEq m] in
theorem diag_conjTranspose_mul_self (B : Matrix m m ℂ) (k : m) :
    ((Bᴴ * B) k k).re = ∑ i, Complex.normSq (B i k) := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

theorem col_norm_le (A B : Matrix m m ℂ) (k : m) :
    ∑ i, Complex.normSq ((A * B) i k) ≤ ‖A‖ ^ 2 * ∑ i, Complex.normSq (B i k) := by
  have key := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 (fun i => B i k))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) key 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  simp only [Complex.normSq_eq_norm_sq]
  exact hsq

theorem norm_entry_le (A : Matrix m m ℂ) (i j : m) : ‖A i j‖ ≤ ‖A‖ := by
  have key := col_norm_le A 1 j
  have hone : ∑ i, Complex.normSq ((1 : Matrix m m ℂ) i j) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Matrix.one_apply_ne hb]
    · simp
  rw [Matrix.mul_one, hone, mul_one] at key
  have hle : Complex.normSq (A i j) ≤ ∑ i, Complex.normSq (A i j) :=
    Finset.single_le_sum (f := fun i => Complex.normSq (A i j))
      (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  rw [Complex.normSq_eq_norm_sq] at hle
  exact le_of_sq_le_sq (hle.trans key) (norm_nonneg _)

theorem re_trace_mul_sd_le {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (X : Matrix m m ℂ) {p : m → ℝ} (hp : ∀ j, 0 ≤ p j) :
    (X * sd U p).trace.re ≤ ‖X‖ * ∑ j, p j := by
  have hmem : U ∈ unitary (Matrix m m ℂ) := ⟨hU, hU'⟩
  have hmem' : Uᴴ ∈ unitary (Matrix m m ℂ) := Unitary.star_mem hmem
  have hnorm : ‖Uᴴ * X * U‖ = ‖X‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ hmem, CStarRing.norm_mem_unitary_mul _ hmem']
  rw [trace_mul_sd, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Complex.re_mul_ofReal]
  refine mul_le_mul_of_nonneg_right ?_ (hp j)
  calc ((Uᴴ * X * U) j j).re ≤ ‖(Uᴴ * X * U) j j‖ := Complex.re_le_norm _
    _ ≤ ‖Uᴴ * X * U‖ := norm_entry_le _ _ _
    _ = ‖X‖ := hnorm

/-! ### The double commutator -/

/-- The trace `tr (O p(H) O q(H))` in the eigenbasis of `H`. -/
theorem trace_four {O : Matrix m m ℂ} (hO : O.IsHermitian) (U : Matrix m m ℂ)
    (p q : m → ℝ) :
    (O * sd U p * O * sd U q).trace =
      ((∑ j, ∑ l, Complex.normSq ((Uᴴ * O * U) j l) * (p l * q j) : ℝ) : ℂ) := by
  have hherm : (Uᴴ * O * U)ᴴ = Uᴴ * O * U := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hO.eq, Matrix.mul_assoc]
  rw [trace_mul_sd]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsplit : Uᴴ * (O * sd U p * O) * U =
      (Uᴴ * O * U) * Matrix.diagonal (fun i => (p i : ℂ)) * (Uᴴ * O * U)ᴴ := by
    rw [hherm]
    unfold sd
    simp only [Matrix.mul_assoc]
  rw [hsplit, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, ← Complex.mul_conj]
  simp only [RCLike.star_def]
  ring

omit [DecidableEq m] in
theorem normSq_symm {O : Matrix m m ℂ} (hO : O.IsHermitian) (U : Matrix m m ℂ) (j l : m) :
    Complex.normSq ((Uᴴ * O * U) j l) = Complex.normSq ((Uᴴ * O * U) l j) := by
  have hherm : (Uᴴ * O * U)ᴴ = Uᴴ * O * U := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hO.eq, Matrix.mul_assoc]
  conv_lhs => rw [← hherm]
  rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.normSq_conj]

theorem trace_double_comm {O U : Matrix m m ℂ} (hO : O.IsHermitian) (hU : Uᴴ * U = 1)
    (hU' : U * Uᴴ = 1) (e p : m → ℝ) :
    ((O * (sd U e * O - O * sd U e) - (sd U e * O - O * sd U e) * O) * sd U p).trace.re =
      ∑ j, ∑ l, Complex.normSq ((Uᴴ * O * U) j l) * (2 * (p j * (e l - e j))) := by
  have hexp : ((O * (sd U e * O - O * sd U e) - (sd U e * O - O * sd U e) * O) * sd U p).trace =
      2 * (O * sd U e * O * sd U p).trace
        - 2 * (O * sd U (fun _ => 1) * O * sd U (fun i => e i * p i)).trace := by
    have h1 : (O * O * sd U e * sd U p).trace =
        (O * sd U (fun _ => 1) * O * sd U (fun i => e i * p i)).trace := by
      rw [sd_one hU', Matrix.mul_one, Matrix.mul_assoc (O * O), sd_mul hU]
    have h2 : (sd U e * O * O * sd U p).trace =
        (O * sd U (fun _ => 1) * O * sd U (fun i => e i * p i)).trace := by
      rw [sd_one hU', Matrix.mul_one, Matrix.mul_assoc (sd U e), Matrix.mul_assoc (sd U e),
        Matrix.trace_mul_comm, Matrix.mul_assoc (O * O), sd_mul hU]
      simp only [mul_comm]
    calc _ = (O * sd U e * O * sd U p).trace - (O * O * sd U e * sd U p).trace
          - (sd U e * O * O * sd U p).trace + (O * sd U e * O * sd U p).trace := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
          ring
      _ = _ := by
          rw [h1, h2]
          ring
  rw [hexp, trace_four hO, trace_four hO]
  norm_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

omit [DecidableEq m] in
theorem symm_sum_le {w f g : m → m → ℝ} (hw : ∀ j l, 0 ≤ w j l) (hs : ∀ j l, w j l = w l j)
    (hfg : ∀ j l, f j l + f l j ≤ g j l + g l j) :
    ∑ j, ∑ l, w j l * f j l ≤ ∑ j, ∑ l, w j l * g j l := by
  have hswap : ∀ f : m → m → ℝ, 2 * ∑ j, ∑ l, w j l * f j l =
      ∑ j, ∑ l, w j l * (f j l + f l j) := by
    intro f
    have hcomm : ∑ j, ∑ l, w j l * f j l = ∑ j, ∑ l, w j l * f l j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      rw [hs l j]
    rw [two_mul]
    nth_rewrite 2 [hcomm]
    simp only [mul_add, Finset.sum_add_distrib]
  have key : ∑ j, ∑ l, w j l * (f j l + f l j) ≤ ∑ j, ∑ l, w j l * (g j l + g l j) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (hfg j l) (hw j l)
  rw [← hswap, ← hswap] at key
  linarith

/-! ### The variational principle -/

theorem gibbs_variational {U W : Matrix m m ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1) [Nonempty m] (g : m → ℝ) {q : m → ℝ}
    (hq : ∀ k, 0 ≤ q k) (hq1 : ∑ k, q k = 1) :
    (sd W q * sd U g).trace.re - ∑ k, q k * Real.log (q k) ≤
      Real.log (∑ l, Real.exp (g l)) := by
  obtain ⟨hS, hS'⟩ := overlap_unitary hU hU' hW hW'
  set Z := ∑ l, Real.exp (g l) with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun l _ => Real.exp_pos _) Finset.univ_nonempty
  set s : m → m → ℝ := fun k l => Complex.normSq ((Wᴴ * U) k l) with hs
  have hrow : ∀ k, ∑ l, s k l = 1 := fun k => row_sum hS k
  have hcol : ∀ l, ∑ k, s k l = 1 := fun l => col_sum hS' l
  have hterm : ∀ k l, s k l * (q k * (g l - Real.log (q k) - Real.log Z)) ≤
      s k l * (Real.exp (g l) / Z - q k) := by
    intro k l
    refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
    rcases (hq k).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp only [zero_mul, sub_zero]
      positivity
    · have hlog := Real.log_le_sub_one_of_pos (x := Real.exp (g l) / Z / q k) (by positivity)
      rw [Real.log_div (by positivity) hpos.ne', Real.log_div (Real.exp_pos _).ne' hZpos.ne',
        Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have heq : q k * (Real.exp (g l) / Z / q k - 1) = Real.exp (g l) / Z - q k := by
        field_simp
      rw [heq] at hmul
      linarith
  have hsum : ∑ k, ∑ l, s k l * (q k * (g l - Real.log (q k) - Real.log Z)) ≤
      ∑ k, ∑ l, s k l * (Real.exp (g l) / Z - q k) :=
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm k l
  have hright : ∑ k, ∑ l, s k l * (Real.exp (g l) / Z - q k) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ k, ∑ l, s k l * (Real.exp (g l) / Z) = 1 := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hcol, one_mul]
      rw [← Finset.sum_div, ← hZ, div_self hZpos.ne']
    have h2 : ∑ k, ∑ l, s k l * q k = 1 := by
      simp only [← Finset.sum_mul, hrow, one_mul, hq1]
    rw [h1, h2, sub_self]
  have hleft : ∑ k, ∑ l, s k l * (q k * (g l - Real.log (q k) - Real.log Z)) =
      ∑ k, ∑ l, s k l * (q k * g l) - ∑ k, q k * Real.log (q k) - Real.log Z := by
    have h1 : ∀ k, ∑ l, s k l * (q k * (g l - Real.log (q k) - Real.log Z)) =
        ∑ l, s k l * (q k * g l) - q k * Real.log (q k) - q k * Real.log Z := by
      intro k
      calc _ = ∑ l, (s k l * (q k * g l) - s k l * (q k * Real.log (q k))
              - s k l * (q k * Real.log Z)) :=
            Finset.sum_congr rfl fun l _ => by ring
        _ = _ := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
              ← Finset.sum_mul, hrow, one_mul, one_mul]
    simp only [h1, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hq1, one_mul]
  rw [trace_sd_mul_sd, Complex.ofReal_re]
  linarith

/-- The convexity of the free energy (Peierls-Bogoliubov). -/
theorem log_partition_sub_le {U W : Matrix m m ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1) [Nonempty m] (a g : m → ℝ) :
    Real.log (∑ l, Real.exp (g l)) - Real.log (∑ l, Real.exp (a l)) ≤
      ((sd W g - sd U a) * sd W (fun l => Real.exp (g l))).trace.re / ∑ l, Real.exp (g l) := by
  set Z := ∑ l, Real.exp (g l) with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun l _ => Real.exp_pos _) Finset.univ_nonempty
  have key := gibbs_variational hU hU' hW hW' a (q := fun l => Z⁻¹ * Real.exp (g l))
    (fun l => by positivity) (by rw [← Finset.mul_sum, ← hZ, inv_mul_cancel₀ hZpos.ne'])
  have hent : ∑ k, Z⁻¹ * Real.exp (g k) * Real.log (Z⁻¹ * Real.exp (g k)) =
      (∑ k, g k * Real.exp (g k)) / Z - Real.log Z := by
    have h1 : ∀ k, Z⁻¹ * Real.exp (g k) * Real.log (Z⁻¹ * Real.exp (g k)) =
        Z⁻¹ * (g k * Real.exp (g k)) - Z⁻¹ * Real.log Z * Real.exp (g k) := by
      intro k
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
      ring
    simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hZ]
    field_simp
  have htr : (sd W g * sd W (fun l => Real.exp (g l))).trace.re = ∑ k, g k * Real.exp (g k) := by
    rw [sd_mul hW, trace_sd hW, Complex.ofReal_re]
  have htr' : (sd W (fun l => Z⁻¹ * Real.exp (g l)) * sd U a).trace.re =
      (sd U a * sd W (fun l => Real.exp (g l))).trace.re / Z := by
    rw [← sd_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      Matrix.trace_mul_comm]
    ring
  rw [hent, htr'] at key
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, htr, sub_div]
  linarith

/-- The entropy of the trial state `R Y² R`, where `R = e^{a/2}`: its logarithm is at most
`log ‖Y‖² + a` in the mean. -/
theorem entropy_le {U W Y : Matrix m m ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1) (hY : Yᴴ = Y) (a : m → ℝ) {q : m → ℝ} {c : ℝ}
    (hc : 0 < c) (hYc : ‖Y‖ ^ 2 ≤ c)
    (hρ : sd U (fun j => Real.exp (a j / 2)) * Y * Y * sd U (fun j => Real.exp (a j / 2)) =
      sd W q) (hq1 : ∑ k, q k = 1) :
    (∀ k, 0 ≤ q k) ∧
    ∑ k, q k * Real.log (q k) ≤ Real.log c + (sd W q * sd U a).trace.re := by
  obtain ⟨hS, -⟩ := overlap_unitary hU hU' hW hW'
  set R := sd U (fun j => Real.exp (a j / 2)) with hR
  set Ri := sd U (fun j => Real.exp (-(a j / 2))) with hRi
  have hRR : Ri * R = 1 := by
    rw [hR, hRi, sd_mul hU, ← sd_one hU']
    congr 1
    funext j
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hRh : Rᴴ = R := sd_isHermitian _ _
  set s : m → m → ℝ := fun k l => Complex.normSq ((Wᴴ * U) k l) with hs
  have hrow : ∀ k, ∑ l, s k l = 1 := fun k => row_sum hS k
  set B := Y * R * W with hB
  have hBB : Bᴴ * B = Matrix.diagonal (fun k => (q k : ℂ)) := by
    calc Bᴴ * B = Wᴴ * (R * Y * Y * R) * W := by
          rw [hB, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hY, hRh]
          simp only [Matrix.mul_assoc]
      _ = (Wᴴ * W) * Matrix.diagonal (fun k => (q k : ℂ)) * (Wᴴ * W) := by
          rw [hρ]
          unfold sd
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.one_mul, Matrix.mul_one]
  have hYB : Y * B = Ri * W * Matrix.diagonal (fun k => (q k : ℂ)) := by
    calc Y * B = (Ri * R) * (Y * Y * R * W) := by
          rw [hRR, Matrix.one_mul, hB]
          simp only [Matrix.mul_assoc]
      _ = Ri * (R * Y * Y * R) * W := by simp only [Matrix.mul_assoc]
      _ = Ri * W * Matrix.diagonal (fun k => (q k : ℂ)) * (Wᴴ * W) := by
          rw [hρ]
          unfold sd
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.mul_one]
  have hqk : ∀ k, q k = ∑ i, Complex.normSq (B i k) := by
    intro k
    rw [← diag_conjTranspose_mul_self, hBB, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  have hq : ∀ k, 0 ≤ q k := fun k => by
    rw [hqk k]
    exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hYBk : ∀ k, ∑ i, Complex.normSq ((Y * B) i k) =
      q k ^ 2 * ∑ l, s k l * Real.exp (-a l) := by
    intro k
    have hRiRi : (Ri * W)ᴴ * (Ri * W) = sd (Wᴴ * U) (fun j => Real.exp (-a j)) := by
      rw [Matrix.conjTranspose_mul, hRi, sd_isHermitian, Matrix.mul_assoc,
        ← Matrix.mul_assoc _ _ W, sd_mul hU]
      have hfun : (fun i => Real.exp (-(a i / 2)) * Real.exp (-(a i / 2))) =
          fun j => Real.exp (-a j) := by
        funext i
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hfun]
      unfold sd
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    have hdiag : (sd (Wᴴ * U) (fun j => Real.exp (-a j)) k k) =
        ((∑ l, s k l * Real.exp (-a l) : ℝ) : ℂ) := by
      unfold sd
      rw [Matrix.mul_apply]
      push_cast
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, hs]
      simp only [RCLike.star_def]
      rw [← Complex.mul_conj]
      ring
    have hcol : ∀ i, Complex.normSq ((Y * B) i k) =
        q k ^ 2 * Complex.normSq ((Ri * W) i k) := by
      intro i
      rw [hYB, Matrix.mul_diagonal, Complex.normSq_mul, Complex.normSq_ofReal]
      ring
    simp only [hcol]
    rw [← Finset.mul_sum, ← diag_conjTranspose_mul_self, hRiRi, hdiag, Complex.ofReal_re]
  have hkey : ∀ k, q k * ∑ l, s k l * Real.exp (-a l) ≤ c ∨ q k = 0 := by
    intro k
    rcases (hq k).eq_or_lt with h0 | hpos
    · exact Or.inr h0.symm
    · left
      have h1 := col_norm_le Y B k
      rw [hYBk, ← hqk k] at h1
      have h2 : q k * (q k * ∑ l, s k l * Real.exp (-a l)) ≤ q k * c := by
        have h3 := mul_le_mul_of_nonneg_right hYc hpos.le
        nlinarith
      exact le_of_mul_le_mul_left h2 hpos
  refine ⟨hq, ?_⟩
  have hterm : ∀ k, q k * Real.log (q k) ≤ q k * Real.log c + ∑ l, s k l * (q k * a l) := by
    intro k
    rcases hkey k with hle | h0
    · rcases (hq k).eq_or_lt with h0 | hpos
      · simp [← h0]
      · have hl : ∀ l, s k l * (Real.log (q k) - Real.log c - a l) ≤
            s k l * (q k / c * Real.exp (-a l) - 1) := by
          intro l
          refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
          have hlog := Real.log_le_sub_one_of_pos (x := q k / c * Real.exp (-a l)) (by positivity)
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_div hpos.ne' hc.ne',
            Real.log_exp] at hlog
          linarith
        have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hl l
        have hL : ∑ l, s k l * (Real.log (q k) - Real.log c - a l) =
            Real.log (q k) - Real.log c - ∑ l, s k l * a l := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          rw [← Finset.sum_mul, ← Finset.sum_mul, hrow, one_mul, one_mul]
        have hRt : ∑ l, s k l * (q k / c * Real.exp (-a l) - 1) =
            (q k * ∑ l, s k l * Real.exp (-a l)) / c - 1 := by
          simp only [mul_sub, Finset.sum_sub_distrib, mul_one, hrow]
          rw [Finset.mul_sum, Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
        rw [hL, hRt] at hsum
        have hle1 : (q k * ∑ l, s k l * Real.exp (-a l)) / c ≤ 1 := (div_le_one hc).2 hle
        have hfin : Real.log (q k) ≤ Real.log c + ∑ l, s k l * a l := by linarith
        have hmul := mul_le_mul_of_nonneg_left hfin hpos.le
        rw [mul_add, Finset.mul_sum] at hmul
        refine hmul.trans (le_of_eq ?_)
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    · simp [h0]
  calc ∑ k, q k * Real.log (q k) ≤ ∑ k, (q k * Real.log c + ∑ l, s k l * (q k * a l)) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hq1, one_mul, trace_sd_mul_sd,
          Complex.ofReal_re]

/-- `(e^x - e^y)² ≤ (e^{2x} - e^{2y}) (x - y) / 2`, that is `tanh v ≤ v`. -/
theorem exp_sub_sq_le (x y : ℝ) :
    (Real.exp x - Real.exp y) ^ 2 ≤
      (Real.exp x ^ 2 - Real.exp y ^ 2) * (x - y) / 2 := by
  have hbase : ∀ u : ℝ, 0 ≤ u → 2 * (Real.exp u - 1) ≤ (Real.exp u + 1) * u := by
    intro u hu
    have hmono : MonotoneOn (fun u : ℝ => (Real.exp u + 1) * u - 2 * (Real.exp u - 1))
        (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
      intro v _
      have hd : HasDerivAt (fun u : ℝ => (Real.exp u + 1) * u - 2 * (Real.exp u - 1))
          (Real.exp v * v + (Real.exp v + 1) * 1 - 2 * Real.exp v) v :=
        ((((Real.hasDerivAt_exp v).add_const 1).mul (hasDerivAt_id' v)).sub
          (((Real.hasDerivAt_exp v).sub_const 1).const_mul 2))
      rw [hd.deriv]
      have h1 : -v + 1 ≤ Real.exp (-v) := Real.add_one_le_exp (-v)
      have h2 : Real.exp v * Real.exp (-v) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos v]
    have h0 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
    simp only [Real.exp_zero, mul_zero, sub_self] at h0
    linarith
  have hcase : ∀ x y : ℝ, y ≤ x → (Real.exp x - Real.exp y) ^ 2 ≤
      (Real.exp x ^ 2 - Real.exp y ^ 2) * (x - y) / 2 := by
    intro x y hxy
    have h1 := hbase (x - y) (sub_nonneg.2 hxy)
    have h2 : Real.exp x = Real.exp y * Real.exp (x - y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 : 1 ≤ Real.exp (x - y) := Real.one_le_exp (sub_nonneg.2 hxy)
    rw [h2]
    set t := Real.exp (x - y)
    have hy := Real.exp_pos y
    have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg (Real.exp y)) (sub_nonneg.2 h3))
    nlinarith
  rcases le_total y x with h | h
  · exact hcase x y h
  · have := hcase y x h
    nlinarith

/-! ### The symmetry `V` -/

theorem conj_mul {V : Matrix m m ℂ} (hV : Vᴴ * V = 1) (A B : Matrix m m ℂ) :
    V * (A * B) * Vᴴ = (V * A * Vᴴ) * (V * B * Vᴴ) := by
  calc V * (A * B) * Vᴴ = V * A * (Vᴴ * V) * B * Vᴴ := by
        rw [hV, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem trace_eq_zero_of_odd {V X : Matrix m m ℂ} (hV : Vᴴ * V = 1)
    (hX : V * X * Vᴴ = -X) : X.trace = 0 := by
  have key : (V * X * Vᴴ).trace = X.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  rw [hX, Matrix.trace_neg] at key
  exact neg_eq_self.1 key

theorem conj_cfc {V H : Matrix m m ℂ} (hV : Vᴴ * V = 1) (hVH : V * H * Vᴴ = H)
    (f : ℝ → ℝ) : V * cfc f H * Vᴴ = cfc f H := by
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  have hcomm : Commute H V := by
    change H * V = V * H
    calc H * V = V * H * Vᴴ * V := by rw [hVH]
      _ = V * H := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have key : cfc f H * V = V * cfc f H := (hcomm.cfc_real f).eq
  rw [← key, Matrix.mul_assoc, hV', Matrix.mul_one]

/-! ### Gibbs states and ground states in the eigenbasis -/

theorem gibbs_sd {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) (e : m → ℝ) (β : ℝ)
    (X : Matrix m m ℂ) :
    (gibbs β (sd U e) X).re =
      (X * sd U (fun j => Real.exp (-β * e j))).trace.re / ∑ j, Real.exp (-β * e j) := by
  unfold gibbs
  have hcast : (-β : ℂ) = ((-β : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, sd_smul, sd_exp hU, trace_sd hU, Complex.div_ofReal_re]

/-- The lowest eigenvalue `E` and the projection `p` onto its eigenvectors. -/
theorem exists_ground [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    ∃ (U : Matrix m m ℂ) (e p : m → ℝ) (E : ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ H = sd U e ∧
      groundProj H = sd U p ∧ (∀ j, 0 ≤ p j) ∧ 0 < ∑ j, p j ∧ (∀ j, E ≤ e j) ∧
      (∀ j, e j * p j = E * p j) ∧ (∀ j, p j * p j = p j) ∧
      ∀ X, (thermal 0 H X).re = (X * sd U p).trace.re / ∑ j, p j := by
  obtain ⟨U, e, hU, hU', hHe, hev, hcfc⟩ := exists_sd hH
  set E := sInf (spectrum ℝ H) with hE
  have hspec : spectrum ℝ H = Set.range e := by
    rw [hH.spectrum_real_eq_range_eigenvalues, hev]
  have hfin : (Set.range e).Finite := Set.finite_range e
  have hmem : E ∈ Set.range e := by
    rw [hE, hspec]
    exact (Set.range_nonempty e).csInf_mem hfin
  obtain ⟨j₀, hj₀⟩ := hmem
  have hle : ∀ j, E ≤ e j := by
    intro j
    rw [hE, hspec]
    exact csInf_le hfin.bddBelow (Set.mem_range_self j)
  have hproj : groundProj H = sd U (fun j => if e j = E then (1 : ℝ) else 0) := hcfc _
  have hp0 : ∀ j, (0 : ℝ) ≤ if e j = E then (1 : ℝ) else 0 := by
    intro j
    split_ifs <;> norm_num
  refine ⟨U, e, fun j => if e j = E then (1 : ℝ) else 0, E, hU, hU', hHe, hproj, hp0, ?_, hle,
    ?_, ?_, ?_⟩
  · refine Finset.sum_pos' (fun j _ => hp0 j) ⟨j₀, Finset.mem_univ _, ?_⟩
    rw [ite_eq_left hj₀]
    exact one_pos
  · intro j
    dsimp only
    split_ifs with h
    · rw [h]
    · simp
  · intro j
    dsimp only
    split_ifs <;> simp
  · intro X
    unfold thermal
    rw [ite_eq_left rfl, hproj, trace_sd hU, Complex.div_ofReal_re]

/-- The lowest eigenvalue is the minimum of the energy. -/
theorem ground_le {W : Matrix m m ℂ} (hW' : W * Wᴴ = 1) {g : m → ℝ} {E : ℝ}
    (hE : ∀ j, E ≤ g j) (M : Matrix m m ℂ) :
    E * (M * Mᴴ).trace.re ≤ (M * Mᴴ * sd W g).trace.re := by
  have h1 : (M * Mᴴ).trace.re = ∑ j, ((Wᴴ * (M * Mᴴ) * W) j j).re := by
    have key := trace_mul_sd (M * Mᴴ) W (fun _ => 1)
    rw [sd_one hW', Matrix.mul_one] at key
    rw [key, Complex.re_sum]
    simp
  have hnn : ∀ j, 0 ≤ ((Wᴴ * (M * Mᴴ) * W) j j).re := by
    intro j
    have h2 : Wᴴ * (M * Mᴴ) * W = (Mᴴ * W)ᴴ * (Mᴴ * W) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [h2, diag_conjTranspose_mul_self]
    exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  rw [trace_mul_sd, Complex.re_sum, h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Complex.re_mul_ofReal, mul_comm]
  exact mul_le_mul_of_nonneg_left (hE j) (hnn j)

end Aux

end MeissnerFlux
