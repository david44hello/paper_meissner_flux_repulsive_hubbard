-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SourcesTrace
public import MeissnerFlux.Proofs.SourcesSecond

/-!
# From the product of the windows to a Gibbs state (proof of Lemma 12.4 of the paper)
-/

@[expose] public section

namespace MeissnerFlux.Src

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

omit [Nonempty n] in
theorem posSemidef_norm_sub {Y : Matrix n n ℂ} (hY : Y.IsHermitian) {r : ℝ} (hr : ‖Y‖ ≤ r) :
    ((r : ℂ) • (1 : Matrix n n ℂ) - Y).PosSemidef := by
  have h1 : Y ≤ algebraMap ℝ (Matrix n n ℂ) ‖Y‖ := IsSelfAdjoint.le_algebraMap_norm_self Y hY
  have h2 : algebraMap ℝ (Matrix n n ℂ) ‖Y‖ ≤ algebraMap ℝ (Matrix n n ℂ) r :=
    algebraMap_mono _ hr
  have h3 := Matrix.le_iff.1 (h1.trans h2)
  have h4 : algebraMap ℝ (Matrix n n ℂ) r = (r : ℂ) • (1 : Matrix n n ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    simp
  rwa [h4] at h3

theorem reTr_exp_mono {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : (B - A).PosSemidef) : reTr (NormedSpace.exp A) ≤ reTr (NormedSpace.exp B) := by
  have h1 := freeEnergyAt_mono hB.neg hA.neg (by rwa [neg_sub_neg]) (T := 1) zero_le_one
  have h2 : ∀ X : Matrix n n ℂ, freeEnergyAt 1 (-X) = -Real.log (reTr (NormedSpace.exp X)) := by
    intro X
    unfold freeEnergyAt
    rw [ite_eq_right one_ne_zero]
    simp [reTr_apply]
  rw [h2, h2] at h1
  have hA0 : 0 < reTr (NormedSpace.exp A) := trace_exp_pos hA
  have hB0 : 0 < reTr (NormedSpace.exp B) := trace_exp_pos hB
  exact (Real.log_le_log_iff hA0 hB0).1 (by linarith)

theorem exp_real_smul_one (r : ℝ) : NormedSpace.exp (((r : ℝ) : ℂ) • (1 : Matrix n n ℂ)) =
    ((Real.exp r : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  have h := NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Matrix n n ℂ) (r : ℂ)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
  rw [← h, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

/-- **The trace inequality for one window.** If the operator `Γ` between the factors `e^{-sH/2}` is
close to `e^X`, then the partition function is at least the one with the field `X / s`. -/
theorem trace_field_ge {H X Γ : Matrix n n ℂ} (hH : H.IsHermitian) (hX : X.IsHermitian)
    (hΓ : Γ.IsHermitian) (hXn : ‖X‖ ≤ 1) {δ : ℝ} (hδ : ‖Γ - NormedSpace.exp X‖ ≤ δ)
    (hδ1 : Real.exp 1 * δ ≤ 1 / 2) {N : ℕ} (hN : 0 < N) (s : ℝ) :
    Real.exp (-(N * (2 * (Real.exp 1 * δ)))) *
        reTr (NormedSpace.exp ((N : ℂ) • (X - ((s : ℝ) : ℂ) • H))) ≤
      reTr ((ex H (-(s / 2)) * Γ * ex H (-(s / 2))) ^ N) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  set x := Real.exp 1 * δ with hx
  have hx0 : 0 ≤ x := by positivity
  set r := Real.log (1 - x) with hr
  have hrx : -(2 * x) ≤ r := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
    refine le_trans ?_ h1
    have h2 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith
  have hexpr : Real.exp r = 1 - x := Real.exp_log (by linarith)
  have hone : (1 : Matrix n n ℂ).IsHermitian := Matrix.isHermitian_one
  set X' := X + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ) with hX'
  have hX'h : X'.IsHermitian := hX.add (IsHermitian.real_smul_complex hone r)
  have hexpX' : NormedSpace.exp X' = (((1 - x : ℝ)) : ℂ) • NormedSpace.exp X := by
    rw [hX', Matrix.exp_add_of_commute _ _ ((Commute.one_right X).smul_right _),
      exp_real_smul_one, hexpr,
      Matrix.mul_smul, mul_one]
  -- the exponential of `X` is at least `1 / e`
  have hlow : ((Real.exp 1 : ℂ) • NormedSpace.exp X - 1).PosSemidef := by
    have h1 : ‖NormedSpace.exp (-X)‖ ≤ Real.exp 1 :=
      (norm_exp_le _).trans (Real.exp_le_exp.2 (by rwa [norm_neg]))
    have h2 := posSemidef_norm_sub hX.neg.exp h1
    set E := ex X (1 / 2) with hE
    have hEh : E.IsHermitian := ex_isHermitian hX _
    have h3 := h2.conjTranspose_mul_mul_same E
    rw [hEh.eq] at h3
    have h4 : E * ((Real.exp 1 : ℂ) • 1 - NormedSpace.exp (-X)) * E =
        (Real.exp 1 : ℂ) • NormedSpace.exp X - 1 := by
      have h5 : E * E = NormedSpace.exp X := by
        rw [hE, ex_mul]
        unfold ex
        norm_num
      have h6 : NormedSpace.exp (-X) = ex X (-1) := by
        unfold ex
        simp
      have h7 : E * ex X (-1) * E = 1 := by
        rw [hE, ex_mul, ex_mul, ← ex_zero X]
        congr 1
        norm_num
      rw [mul_sub, sub_mul, h6, h7, Matrix.mul_smul, mul_one, Matrix.smul_mul, h5]
    rwa [h4] at h3
  have hle : NormedSpace.exp X' ≤ Γ := by
    rw [Matrix.le_iff, hexpX']
    have h1 := posSemidef_norm_sub (hX.exp.sub hΓ) (r := δ) (by rwa [norm_sub_rev])
    have h2 := hlow.smul (show (0 : ℂ) ≤ ((δ : ℝ) : ℂ) from Complex.zero_le_real.2 hδ0)
    have h3 := h1.add h2
    have h4 : (δ : ℂ) • (1 : Matrix n n ℂ) - (NormedSpace.exp X - Γ) +
        (δ : ℂ) • ((Real.exp 1 : ℂ) • NormedSpace.exp X - 1) =
          Γ - (((1 - x : ℝ)) : ℂ) • NormedSpace.exp X := by
      rw [hx]
      push_cast
      module
    rwa [h4] at h3
  have hposX' : IsStrictlyPositive (NormedSpace.exp X') := by
    have h1 : IsStrictlyPositive (NormedSpace.exp X') ↔ (NormedSpace.exp X').PosDef :=
      Matrix.isStrictlyPositive_iff_posDef
    rw [h1]
    have h2 : NormedSpace.exp X' = (ex X' (1 / 2))ᴴ * ex X' (1 / 2) := by
      rw [(ex_isHermitian hX'h _).eq, ex_mul]
      unfold ex
      norm_num
    rw [h2]
    refine Matrix.PosDef.conjTranspose_mul_self _ ?_
    exact Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_exp _)
  have hposΓ : IsStrictlyPositive Γ := hposX'.of_le hle
  set G := CFC.log Γ with hG
  have hGh : G.IsHermitian := IsSelfAdjoint.log
  have hexpG : NormedSpace.exp G = Γ := CFC.exp_log Γ
  have hlog : X' ≤ G := by
    have h1 := CFC.log_le_log hle hposX'
    rwa [CFC.log_exp X' hX'h] at h1
  -- the traces
  have hsH : (((-s : ℝ) : ℂ) • H).IsHermitian := IsHermitian.real_smul_complex hH (-s)
  have h1 : reTr ((ex H (-(s / 2)) * Γ * ex H (-(s / 2))) ^ N) =
      (((NormedSpace.exp (((-s : ℝ) : ℂ) • H) * NormedSpace.exp G) ^ N).trace).re := by
    have h2 : ex H (-(s / 2) + -(s / 2)) = NormedSpace.exp (((-s : ℝ) : ℂ) • H) := by
      unfold ex
      congr 3
      ring
    rw [reTr_apply, trace_mul_pow_comm, hexpG, ← mul_assoc, ex_mul, h2]
  have h2 := trace_exp_add_pow_le hN hsH hGh
  have hmulN : ∀ Y : Matrix n n ℂ, NormedSpace.exp Y ^ N = NormedSpace.exp ((N : ℂ) • Y) := by
    intro Y
    rw [← Matrix.exp_nsmul, Nat.cast_smul_eq_nsmul]
  rw [h1]
  refine le_trans ?_ h2
  rw [hmulN]
  have hNr : ∀ Y : Matrix n n ℂ, Y.IsHermitian → ((N : ℂ) • Y).IsHermitian := by
    intro Y hY
    have := IsHermitian.real_smul_complex hY (N : ℝ)
    simpa using this
  have h3 : reTr (NormedSpace.exp ((N : ℂ) • (((-s : ℝ) : ℂ) • H + X'))) ≤
      reTr (NormedSpace.exp ((N : ℂ) • (((-s : ℝ) : ℂ) • H + G))) := by
    refine reTr_exp_mono (hNr _ (hsH.add hX'h)) (hNr _ (hsH.add hGh)) ?_
    have h4 := (Matrix.le_iff.1 hlog).smul (show (0 : ℂ) ≤ (N : ℂ) from Nat.cast_nonneg N)
    have h5 : (N : ℂ) • (((-s : ℝ) : ℂ) • H + G) - (N : ℂ) • (((-s : ℝ) : ℂ) • H + X') =
        (N : ℂ) • (G - X') := by module
    rwa [h5]
  refine le_trans ?_ h3
  have h6 : NormedSpace.exp ((N : ℂ) • (((-s : ℝ) : ℂ) • H + X')) =
      ((Real.exp (N * r) : ℝ) : ℂ) • NormedSpace.exp ((N : ℂ) • (X - ((s : ℝ) : ℂ) • H)) := by
    have h7 : (N : ℂ) • (((-s : ℝ) : ℂ) • H + X') =
        (N : ℂ) • (X - ((s : ℝ) : ℂ) • H) + ((N * r : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      rw [hX']
      push_cast
      module
    rw [h7, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
      exp_real_smul_one,
      Matrix.mul_smul, mul_one]
  rw [h6]
  have h9 : reTr (((Real.exp (N * r) : ℝ) : ℂ) •
      NormedSpace.exp ((N : ℂ) • (X - ((s : ℝ) : ℂ) • H))) =
      Real.exp (N * r) * reTr (NormedSpace.exp ((N : ℂ) • (X - ((s : ℝ) : ℂ) • H))) := by
    rw [reTr_apply, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rfl
  rw [h9]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) ?_
  · have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  · exact (trace_exp_pos (hNr _ (hX.sub (IsHermitian.real_smul_complex hH s)))).le

end MeissnerFlux.Src
