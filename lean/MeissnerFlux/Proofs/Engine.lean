-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.ModeAlg

/-!
# Reflection positivity of fermionic hopping

The inequality of Cauchy and Schwarz for a cut through a system of fermions, with a phase on
every hop through the cut.
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix

variable {M : Type*} [Fintype M] [LinearOrder M]

/-- The antilinear multiplicative map `X ↦ W X̄ Wᴴ`. -/
def mirror (W X : Op M) : Op M := W * X.map (starRingEnd ℂ) * Wᴴ

/-- The hopping through the cut, with the phases `φ`. -/
noncomputable def cutTerm {ι : Type*} [Fintype ι] (W : Op M) (w : ℝ) (O : ι → Op M)
    (φ : ι → ℝ) : Op M :=
  ∑ r, ((-Complex.I * w) * Complex.exp (Complex.I * φ r)) • (O r * mirror W (O r))

/-! ### The product formula of Trotter -/

section Trotter

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]

theorem norm_exp_le_exp_norm [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (x : 𝔸) :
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
private theorem tendsto_trotter_pow {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (C A B : Matrix n n ℂ) :
    Filter.Tendsto (fun k : ℕ => ((1 + (k : ℂ)⁻¹ • C) * (NormedSpace.exp ((k : ℂ)⁻¹ • A) *
      NormedSpace.exp ((k : ℂ)⁻¹ • B))) ^ k) Filter.atTop (nhds (NormedSpace.exp (C + A + B))) :=
  open scoped Matrix.Norms.Operator in tendsto_trotter_pow_of_normedRing C A B

end Trotter

/-! ### The antilinear map -/

section Mirror

variable {W : Op M}

omit [LinearOrder M] in
theorem mirror_smul (a : ℂ) (X : Op M) :
    mirror W (a • X) = starRingEnd ℂ a • mirror W X := by
  have h : (a • X).map (starRingEnd ℂ) = starRingEnd ℂ a • X.map (starRingEnd ℂ) := by
    ext; simp
  rw [mirror, h, Matrix.mul_smul, Matrix.smul_mul, mirror]

theorem mirror_mul (hW : Wᴴ * W = 1) (X Y : Op M) :
    mirror W (X * Y) = mirror W X * mirror W Y := by
  calc mirror W (X * Y) = W * X.map (starRingEnd ℂ) * (Wᴴ * W) * Y.map (starRingEnd ℂ) * Wᴴ := by
        rw [hW, Matrix.mul_one, mirror, Matrix.map_mul, ← Matrix.mul_assoc]
    _ = mirror W X * mirror W Y := by simp only [mirror, Matrix.mul_assoc]

theorem mirror_one (hW : Wᴴ * W = 1) : mirror W 1 = 1 := by
  rw [mirror, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
    mul_eq_one_comm.mp hW]

theorem mirror_exp (hW : Wᴴ * W = 1) (X : Op M) :
    mirror W (NormedSpace.exp X) = NormedSpace.exp (mirror W X) := by
  have hinv : W⁻¹ = Wᴴ := Matrix.inv_eq_left_inv hW
  have hmap : ∀ Y : Op M, Y.map (starRingEnd ℂ) = Yᴴᵀ := fun Y => rfl
  rw [mirror, mirror, ← hinv, Matrix.exp_conj W _ (IsUnit.of_mul_eq_one_right Wᴴ hW), hmap, hmap,
    Matrix.exp_transpose, Matrix.exp_conjTranspose]

theorem trace_mirror (hW : Wᴴ * W = 1) (X : Op M) :
    (mirror W X).trace = starRingEnd ℂ X.trace := by
  rw [mirror, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  simp [Matrix.trace]

end Mirror

/-! ### Exponentials of operators of a set of modes -/

theorem exp_mem_modeAlg {S : Set M} {X : Op M} (hX : X ∈ modeAlg S) :
    NormedSpace.exp X ∈ modeAlg S :=
  NormedSpace.exp_mem (R := ℂ) (s := modeAlg S)
    (Subalgebra.toSubmodule (modeAlg S)).isClosed_of_finiteDimensional hX

/-- `X` is even for even `n` and odd for odd `n`. -/
def IsGraded (n : ℕ) (X : Op M) : Prop :=
  parity M * X * parity M = ((-1 : ℂ) ^ n) • X

theorem IsGraded.isEvenOp {n : ℕ} {X : Op M} (hX : IsGraded n X) (hn : Even n) :
    IsEvenOp X := by
  rw [IsEvenOp, hX, hn.neg_one_pow, one_smul]

theorem IsGraded.isOddOp {n : ℕ} {X : Op M} (hX : IsGraded n X) (hn : Odd n) :
    IsOddOp X := by
  rw [IsOddOp, hX, hn.neg_one_pow, neg_one_smul]

theorem IsEvenOp.isGraded {X : Op M} (hX : IsEvenOp X) : IsGraded 0 X := by
  rw [IsGraded, hX, pow_zero, one_smul]

theorem IsOddOp.isGraded {X : Op M} (hX : IsOddOp X) : IsGraded 1 X := by
  rw [IsGraded, hX, pow_one, neg_one_smul]

theorem IsGraded.mul {n k : ℕ} {X Y : Op M} (hX : IsGraded n X) (hY : IsGraded k Y) :
    IsGraded (n + k) (X * Y) := by
  calc parity M * (X * Y) * parity M
      = parity M * X * (parity M * parity M) * Y * parity M := by
        rw [parity_mul_parity, Matrix.mul_one, Matrix.mul_assoc (parity M) X Y]
    _ = (parity M * X * parity M) * (parity M * Y * parity M) := by
        simp only [Matrix.mul_assoc]
    _ = ((-1 : ℂ) ^ (n + k)) • (X * Y) := by
        rw [hX, hY, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add]

theorem IsGraded.mirror {W : Op M} (hW : Wᴴ * W = 1)
    (hpar : mirror W (parity M) = parity M) {n : ℕ} {X : Op M} (hX : IsGraded n X) :
    IsGraded n (mirror W X) := by
  rw [IsGraded]
  nth_rewrite 1 2 [← hpar]
  rw [← mirror_mul hW, ← mirror_mul hW, hX, mirror_smul]
  simp

theorem isEvenOp_one : IsEvenOp (1 : Op M) := by
  rw [IsEvenOp, Matrix.mul_one, parity_mul_parity]

theorem isEvenOp_exp_smul {X : Op M} (hX : IsEvenOp X) (a : ℂ) :
    IsEvenOp (NormedSpace.exp (a • X)) := by
  have hcomm : Commute (parity M) X := by
    have h : parity M * X = X * parity M := by
      have h' := congrArg (· * parity M) hX
      simpa only [Matrix.mul_assoc, parity_mul_parity, Matrix.mul_one] using h'
    exact h
  have h : parity M * NormedSpace.exp (a • X) = NormedSpace.exp (a • X) * parity M :=
    (hcomm.smul_right a).exp_right
  rw [IsEvenOp, h, Matrix.mul_assoc, parity_mul_parity, Matrix.mul_one]

/-- Operators of disjoint sets of modes commute up to a sign. -/
theorem mul_comm_of_isGraded {S : Set M} {X Y : Op M} {n k : ℕ} (hX : X ∈ modeAlg S)
    (hY : Y ∈ modeAlg Sᶜ) (hXn : IsGraded n X) (hYk : IsGraded k Y) :
    Y * X = ((-1 : ℂ) ^ (k * n)) • (X * Y) := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [(hn.mul_left k).neg_one_pow, one_smul, commute_of_even hX hY (hXn.isEvenOp hn)]
  rcases Nat.even_or_odd k with hk | hk
  · rw [(hk.mul_right n).neg_one_pow, one_smul]
    exact commute_of_even hY (by rwa [compl_compl]) (hYk.isEvenOp hk)
  · rw [(hk.mul hn).neg_one_pow, neg_one_smul,
      anticommute_of_odd hX hY (hXn.isOddOp hn) (hYk.isOddOp hk), neg_neg]

/-! ### The factor of a product of hops -/

/-- The factor of a product of `n` hops through the cut after the two halves are separated. -/
private noncomputable def hopFactor (w : ℝ) (n : ℕ) : ℂ :=
  (-Complex.I * w) ^ n * (-1) ^ n.choose 2

theorem choose_two_add (n k : ℕ) :
    (n + k).choose 2 = n.choose 2 + k.choose 2 + n * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ' _ 1, Nat.choose_succ_succ' k 1, ih,
      Nat.choose_one_right, Nat.choose_one_right]
    ring

private theorem hopFactor_add (w : ℝ) (n k : ℕ) :
    hopFactor w (n + k) = hopFactor w n * hopFactor w k * (-1) ^ (n * k) := by
  rw [hopFactor, choose_two_add, hopFactor, hopFactor]
  ring

private theorem hopFactor_one (w : ℝ) : hopFactor w 1 = -Complex.I * w := by
  simp [hopFactor]

private theorem hopFactor_of_even (w : ℝ) {n : ℕ} (hn : Even n) :
    hopFactor w n = ((w ^ n : ℝ) : ℂ) := by
  obtain ⟨k, rfl⟩ := hn
  induction k with
  | zero => simp [hopFactor]
  | succ k ih =>
    have h2 : hopFactor w 2 = (w : ℂ) ^ 2 := by
      simp [hopFactor, mul_pow]
    rw [show k + 1 + (k + 1) = k + k + 2 by ring, hopFactor_add, ih, h2,
      (even_two.mul_left (k + k)).neg_one_pow]
    push_cast
    ring

/-! ### Sums of products of the two halves -/

/-- One term `u p (A · mirror B)` with `n` hops, together with its two reflected terms
`p (A · mirror A)` and `p (B · mirror B)`. -/
private structure CutProduct (S : Set M) where
  hops : ℕ
  weight : ℝ
  phase : ℂ
  left : Op M
  right : Op M
  weight_nonneg : 0 ≤ weight
  norm_phase : ‖phase‖ = 1
  left_mem : left ∈ modeAlg S
  right_mem : right ∈ modeAlg S
  left_graded : IsGraded hops left
  right_graded : IsGraded hops right

/-- The operators `T`, `T₁`, `T₂` are sums over the same family of terms: `T` of the terms
themselves, `T₁` and `T₂` of the reflected terms of the left and of the right factors. -/
private def IsCutSum.{v, u} {M : Type u} [Fintype M] [LinearOrder M] (S : Set M) (W : Op M) (w : ℝ)
    (T T₁ T₂ : Op M) : Prop :=
  ∃ (κ : Type v) (_ : Fintype κ) (t : κ → CutProduct S),
    T = ∑ j, ((t j).phase * (t j).weight * hopFactor w (t j).hops) •
      ((t j).left * mirror W (t j).right) ∧
    T₁ = ∑ j, ((t j).weight * hopFactor w (t j).hops) •
      ((t j).left * mirror W (t j).left) ∧
    T₂ = ∑ j, ((t j).weight * hopFactor w (t j).hops) •
      ((t j).right * mirror W (t j).right)

section CutSum

variable {S : Set M} {W : Op M} {w : ℝ}

private theorem cut_mul_cut (hW : Wᴴ * W = 1)
    (hmap : ∀ A ∈ modeAlg S, mirror W A ∈ modeAlg Sᶜ)
    (hpar : mirror W (parity M) = parity M) {n k : ℕ} (a b : ℂ) (A : Op M) {B A' : Op M}
    (B' : Op M) (hB : B ∈ modeAlg S) (hBn : IsGraded n B) (hA' : A' ∈ modeAlg S)
    (hAk : IsGraded k A') :
    ((a * hopFactor w n) • (A * mirror W B)) * ((b * hopFactor w k) • (A' * mirror W B')) =
      (a * b * hopFactor w (n + k)) • (A * A' * mirror W (B * B')) := by
  have hswap := mul_comm_of_isGraded hA' (hmap B hB) hAk (hBn.mirror hW hpar)
  have hprod : A * mirror W B * (A' * mirror W B') =
      ((-1 : ℂ) ^ (n * k)) • (A * A' * mirror W (B * B')) := by
    calc A * mirror W B * (A' * mirror W B') = A * (mirror W B * A') * mirror W B' := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hswap, mirror_mul hW, Matrix.mul_smul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
  rw [Matrix.smul_mul, Matrix.mul_smul, hprod, smul_smul, smul_smul, hopFactor_add]
  congr 1
  ring

private theorem IsCutSum.mul.{v, u} {M : Type u} [Fintype M] [LinearOrder M] {S : Set M}
    {W : Op M} {w : ℝ} (hW : Wᴴ * W = 1)
    (hmap : ∀ A ∈ modeAlg S, mirror W A ∈ modeAlg Sᶜ)
    (hpar : mirror W (parity M) = parity M) {T T₁ T₂ R R₁ R₂ : Op M}
    (hT : IsCutSum.{v} S W w T T₁ T₂) (hR : IsCutSum.{v} S W w R R₁ R₂) :
    IsCutSum.{v} S W w (T * R) (T₁ * R₁) (T₂ * R₂) := by
  obtain ⟨κ, _, t, rfl, rfl, rfl⟩ := hT
  obtain ⟨κ', _, r, rfl, rfl, rfl⟩ := hR
  refine ⟨κ × κ', inferInstance, fun j =>
    { hops := (t j.1).hops + (r j.2).hops
      weight := (t j.1).weight * (r j.2).weight
      phase := (t j.1).phase * (r j.2).phase
      left := (t j.1).left * (r j.2).left
      right := (t j.1).right * (r j.2).right
      weight_nonneg := mul_nonneg (t j.1).weight_nonneg (r j.2).weight_nonneg
      norm_phase := by rw [norm_mul, (t j.1).norm_phase, (r j.2).norm_phase, one_mul]
      left_mem := mul_mem (t j.1).left_mem (r j.2).left_mem
      right_mem := mul_mem (t j.1).right_mem (r j.2).right_mem
      left_graded := (t j.1).left_graded.mul (r j.2).left_graded
      right_graded := (t j.1).right_graded.mul (r j.2).right_graded }, ?_, ?_, ?_⟩
  · rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [cut_mul_cut hW hmap hpar _ _ _ _ (t i).right_mem (t i).right_graded (r j).left_mem
      (r j).left_graded]
    congr 1
    push_cast
    ring
  · rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [cut_mul_cut hW hmap hpar _ _ _ _ (t i).left_mem (t i).left_graded (r j).left_mem
      (r j).left_graded, Complex.ofReal_mul]
  · rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [cut_mul_cut hW hmap hpar _ _ _ _ (t i).right_mem (t i).right_graded (r j).right_mem
      (r j).right_graded, Complex.ofReal_mul]

/-- A product `A · mirror B` of even operators without hops. -/
private theorem isCutSum_of_even.{v, u} {M : Type u} [Fintype M] [LinearOrder M] {S : Set M}
    {W : Op M} {w : ℝ} {A B : Op M} (hA : A ∈ modeAlg S) (hB : B ∈ modeAlg S)
    (hAe : IsEvenOp A) (hBe : IsEvenOp B) :
    IsCutSum.{v} S W w (A * mirror W B) (A * mirror W A) (B * mirror W B) := by
  refine ⟨PUnit, inferInstance, fun _ =>
    { hops := 0, weight := 1, phase := 1, left := A, right := B, weight_nonneg := zero_le_one
      norm_phase := norm_one, left_mem := hA, right_mem := hB, left_graded := hAe.isGraded
      right_graded := hBe.isGraded }, ?_, ?_, ?_⟩ <;> simp [hopFactor]

private theorem IsCutSum.pow.{v, u} {M : Type u} [Fintype M] [LinearOrder M] {S : Set M}
    {W : Op M} {w : ℝ} (hW : Wᴴ * W = 1)
    (hmap : ∀ A ∈ modeAlg S, mirror W A ∈ modeAlg Sᶜ)
    (hpar : mirror W (parity M) = parity M) {T T₁ T₂ : Op M}
    (hT : IsCutSum.{v} S W w T T₁ T₂) (k : ℕ) :
    IsCutSum.{v} S W w (T ^ k) (T₁ ^ k) (T₂ ^ k) := by
  induction k with
  | zero =>
    have h := isCutSum_of_even.{v} (W := W) (w := w) (one_mem (modeAlg S)) (one_mem (modeAlg S))
      isEvenOp_one isEvenOp_one
    simpa only [pow_zero, mirror_one hW, Matrix.mul_one] using h
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul hW hmap hpar hT

/-- The linear factor of the product formula. -/
private theorem isCutSum_one_add_cutTerm.{v, u} {M : Type u} [Fintype M] [LinearOrder M]
    {S : Set M} {W : Op M} (hW : Wᴴ * W = 1) {ι : Type v} [Fintype ι] (w : ℝ) (O : ι → Op M)
    (hO : ∀ r, O r ∈ modeAlg S) (hOo : ∀ r, IsOddOp (O r)) (φ : ι → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    IsCutSum.{v} S W w (1 + (h : ℂ) • cutTerm W w O φ) (1 + (h : ℂ) • cutTerm W w O 0)
      (1 + (h : ℂ) • cutTerm W w O 0) := by
  refine ⟨Option ι, inferInstance, fun j => j.elim
    { hops := 0, weight := 1, phase := 1, left := 1, right := 1, weight_nonneg := zero_le_one
      norm_phase := norm_one, left_mem := one_mem _, right_mem := one_mem _
      left_graded := isEvenOp_one.isGraded, right_graded := isEvenOp_one.isGraded }
    fun r =>
      { hops := 1, weight := h, phase := Complex.exp (Complex.I * φ r), left := O r, right := O r
        weight_nonneg := hh
        norm_phase := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
        left_mem := hO r, right_mem := hO r
        left_graded := (hOo r).isGraded, right_graded := (hOo r).isGraded }, ?_, ?_, ?_⟩
  all_goals
    rw [Fintype.sum_option, cutTerm, Finset.smul_sum]
    congr 1
    · simp [hopFactor, mirror_one hW]
    · refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Option.elim_some, smul_smul]
      congr 1
      simp only [hopFactor_one, Pi.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      ring

/-! ### The inequality of Cauchy and Schwarz -/

theorem trace_mul_mirror (hW : Wᴴ * W = 1)
    (hmap : ∀ A ∈ modeAlg S, mirror W A ∈ modeAlg Sᶜ) {A B : Op M} (hA : A ∈ modeAlg S)
    (hB : B ∈ modeAlg S) :
    (A * mirror W B).trace =
      (((2 : ℝ) ^ Fintype.card M)⁻¹ : ℝ) * (A.trace * starRingEnd ℂ B.trace) := by
  have h := trace_mul_of_disjoint hA (hmap B hB)
  rw [trace_mirror hW] at h
  rw [← h]
  push_cast
  field_simp

/-- The weight of a term in the trace is nonnegative, since only an even number of hops
contributes. -/
private theorem CutProduct.exists_weight (hW : Wᴴ * W = 1)
    (hmap : ∀ A ∈ modeAlg S, mirror W A ∈ modeAlg Sᶜ) (w : ℝ) (t : CutProduct S) :
    ∃ q : ℝ, 0 ≤ q ∧
      t.weight * hopFactor w t.hops * (t.left * mirror W t.right).trace =
        q * (t.left.trace * starRingEnd ℂ t.right.trace) ∧
      t.weight * hopFactor w t.hops * (t.left * mirror W t.left).trace =
        q * (t.left.trace * starRingEnd ℂ t.left.trace) ∧
      t.weight * hopFactor w t.hops * (t.right * mirror W t.right).trace =
        q * (t.right.trace * starRingEnd ℂ t.right.trace) := by
  rw [trace_mul_mirror hW hmap t.left_mem t.right_mem,
    trace_mul_mirror hW hmap t.left_mem t.left_mem,
    trace_mul_mirror hW hmap t.right_mem t.right_mem]
  rcases Nat.even_or_odd t.hops with hn | hn
  · refine ⟨t.weight * w ^ t.hops * ((2 : ℝ) ^ Fintype.card M)⁻¹,
      mul_nonneg (mul_nonneg t.weight_nonneg (hn.pow_nonneg w)) (by positivity), ?_⟩
    rw [hopFactor_of_even w hn]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · refine ⟨0, le_rfl, ?_⟩
    rw [(t.left_graded.isOddOp hn).trace_eq_zero, (t.right_graded.isOddOp hn).trace_eq_zero]
    simp

private theorem IsCutSum.norm_trace_sq_le.{v, u} {M : Type u} [Fintype M] [LinearOrder M]
    {S : Set M} {W : Op M} {w : ℝ} (hW : Wᴴ * W = 1)
    (hmap : ∀ A ∈ modeAlg S, mirror W A ∈ modeAlg Sᶜ) {T T₁ T₂ : Op M}
    (hT : IsCutSum.{v} S W w T T₁ T₂) :
    ‖T.trace‖ ^ 2 ≤ T₁.trace.re * T₂.trace.re := by
  obtain ⟨κ, _, t, rfl, rfl, rfl⟩ := hT
  choose q hq hLR hLL hRR using fun j => (t j).exists_weight hW hmap w
  have hself : ∀ (a : ℝ) (z : ℂ), (a * (z * starRingEnd ℂ z) : ℂ).re = a * ‖z‖ ^ 2 := fun a z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnorm : ‖(∑ j, ((t j).phase * (t j).weight * hopFactor w (t j).hops) •
      ((t j).left * mirror W (t j).right)).trace‖ ≤
        ∑ j, q j * (‖(t j).left.trace‖ * ‖(t j).right.trace‖) := by
    rw [Matrix.trace_sum]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [Matrix.trace_smul, smul_eq_mul, mul_assoc (t j).phase, mul_assoc (t j).phase, hLR j,
      norm_mul, (t j).norm_phase, one_mul, norm_mul, norm_mul, RCLike.norm_conj,
      Complex.norm_of_nonneg (hq j)]
  have hleft : (∑ j, ((t j).weight * hopFactor w (t j).hops) •
      ((t j).left * mirror W (t j).left)).trace.re = ∑ j, q j * ‖(t j).left.trace‖ ^ 2 := by
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, hLL j, hself]
  have hright : (∑ j, ((t j).weight * hopFactor w (t j).hops) •
      ((t j).right * mirror W (t j).right)).trace.re = ∑ j, q j * ‖(t j).right.trace‖ ^ 2 := by
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, hRR j, hself]
  rw [hleft, hright]
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun j _ => mul_nonneg (hq j) (sq_nonneg _)) (fun j _ => mul_nonneg (hq j) (sq_nonneg _))
    fun j _ => le_of_eq (by ring)

end CutSum

/-- **Reflection positivity.** Let `X`, `Y` be even operators and `O r` odd operators of the
modes in `S`, and let the antilinear map `mirror W` send operators of `S` to operators of the
other modes. Then the phases on the cut and the difference of the two halves can only lower the
partition function. -/
theorem reflection_bound {S : Set M} {W : Op M} (hW : Wᴴ * W = 1)
    (hmap : ∀ A ∈ modeAlg S, mirror W A ∈ modeAlg Sᶜ)
    (hpar : mirror W (parity M) = parity M) {X Y : Op M} (hX : X ∈ modeAlg S)
    (hXe : IsEvenOp X) (hY : Y ∈ modeAlg S) (hYe : IsEvenOp Y) {ι : Type*} [Fintype ι] (w : ℝ)
    (O : ι → Op M) (hO : ∀ r, O r ∈ modeAlg S) (hOo : ∀ r, IsOddOp (O r)) (φ : ι → ℝ) :
    ‖(NormedSpace.exp (X + mirror W Y + cutTerm W w O φ)).trace‖ ^ 2 ≤
      (NormedSpace.exp (X + mirror W X + cutTerm W w O 0)).trace.re *
        (NormedSpace.exp (Y + mirror W Y + cutTerm W w O 0)).trace.re := by
  let step (k : ℕ) (A B : Op M) (θ : ι → ℝ) : Op M :=
    (1 + (k : ℂ)⁻¹ • cutTerm W w O θ) *
      (NormedSpace.exp ((k : ℂ)⁻¹ • A) * NormedSpace.exp ((k : ℂ)⁻¹ • mirror W B))
  have hlim : ∀ (A B : Op M) (θ : ι → ℝ), Filter.Tendsto (fun k : ℕ => (step k A B θ ^ k).trace)
      Filter.atTop (nhds (NormedSpace.exp (A + mirror W B + cutTerm W w O θ)).trace) := by
    intro A B θ
    rw [show A + mirror W B + cutTerm W w O θ = cutTerm W w O θ + A + mirror W B by abel]
    have hcont : Continuous fun Z : Op M => Z.trace := continuous_id.matrix_trace
    exact (hcont.tendsto _).comp (tendsto_trotter_pow (cutTerm W w O θ) A (mirror W B))
  have hexp : ∀ (k : ℕ) (B : Op M), NormedSpace.exp ((k : ℂ)⁻¹ • mirror W B) =
      mirror W (NormedSpace.exp ((k : ℂ)⁻¹ • B)) := fun k B => by
    rw [mirror_exp hW, mirror_smul]
    simp
  have hbound : ∀ k : ℕ, ‖(step k X Y φ ^ k).trace‖ ^ 2 ≤
      (step k X X 0 ^ k).trace.re * (step k Y Y 0 ^ k).trace.re := fun k => by
    have hcut := isCutSum_one_add_cutTerm hW w O hO hOo φ (h := (k : ℝ)⁻¹) (by positivity)
    rw [Complex.ofReal_inv, Complex.ofReal_natCast] at hcut
    have hhalf := isCutSum_of_even (W := W) (w := w)
      (exp_mem_modeAlg (Subalgebra.smul_mem _ hX (k : ℂ)⁻¹))
      (exp_mem_modeAlg (Subalgebra.smul_mem _ hY (k : ℂ)⁻¹))
      (isEvenOp_exp_smul hXe _) (isEvenOp_exp_smul hYe _)
    simp only [← hexp] at hhalf
    exact ((hcut.mul hW hmap hpar hhalf).pow hW hmap hpar k).norm_trace_sq_le hW hmap
  have hre : ∀ A : Op M, Filter.Tendsto (fun k : ℕ => (step k A A 0 ^ k).trace.re) Filter.atTop
      (nhds (NormedSpace.exp (A + mirror W A + cutTerm W w O 0)).trace.re) := fun A =>
    (Complex.continuous_re.tendsto _).comp (hlim A A 0)
  exact le_of_tendsto_of_tendsto' ((hlim X Y φ).norm.pow 2) ((hre X).mul (hre Y)) hbound

end MeissnerFlux
