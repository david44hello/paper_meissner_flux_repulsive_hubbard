-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.ThermalLimit

/-!
# Mean values in a state that is given by a density matrix

Cauchy-Schwarz and the bounds with projections, for the proof of `one_scale`.
-/

@[expose] public section

namespace MeissnerFlux.OneScale

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

/-- A density matrix. -/
structure IsDens {n : Type*} [Fintype n] (D : Matrix n n ℂ) : Prop where
  pos : D.PosSemidef
  tr : D.trace = 1

section Dens

variable {n : Type*} [Fintype n] [DecidableEq n] {D : Matrix n n ℂ}

theorem IsDens.exists_gram (hD : IsDens D) : ∃ Y : Matrix n n ℂ, D = Yᴴ * Y := by
  open scoped MatrixOrder in
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hD.pos.nonneg
  exact ⟨Y, hY⟩

/-- The mean value of a positive operator. -/
theorem IsDens.nonneg (hD : IsDens D) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    0 ≤ (D * X).trace.re := by
  obtain ⟨Y, rfl⟩ := hD.exists_gram
  have h1 : (Yᴴ * Y * X).trace = (Y * X * Yᴴ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [h1]
  exact (Complex.le_def.1 (hX.mul_mul_conjTranspose_same Y).trace_nonneg).1

theorem IsDens.nonneg_sq (hD : IsDens D) (X : Matrix n n ℂ) : 0 ≤ (D * (Xᴴ * X)).trace.re :=
  hD.nonneg (Matrix.posSemidef_conjTranspose_mul_self X)

theorem IsDens.mono (hD : IsDens D) {X Y : Matrix n n ℂ} (h : (Y - X).PosSemidef) :
    (D * X).trace.re ≤ (D * Y).trace.re := by
  have := hD.nonneg h
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at this
  linarith

theorem IsDens.star_trace (hD : IsDens D) (X : Matrix n n ℂ) :
    star (D * X).trace = (D * Xᴴ).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hD.pos.isHermitian.eq,
    Matrix.trace_mul_comm]

theorem IsDens.re_adjoint (hD : IsDens D) (X : Matrix n n ℂ) :
    (D * Xᴴ).trace.re = (D * X).trace.re := by
  rw [← hD.star_trace]
  exact Complex.conj_re _

omit [DecidableEq n] in
/-- Cauchy-Schwarz for the trace. -/
private lemma norm_trace_mul_sq_le (X Y : Matrix n n ℂ) :
    ‖(Xᴴ * Y).trace‖ ^ 2 ≤ (Xᴴ * X).trace.re * (Yᴴ * Y).trace.re := by
  have h1 : ∀ Z W : Matrix n n ℂ, (Zᴴ * W).trace = ∑ q : n × n, star (Z q.1 q.2) * W q.1 q.2 := by
    intro Z W
    rw [Fintype.sum_prod_type_right]
    rfl
  have h2 : ∀ Z : Matrix n n ℂ, (Zᴴ * Z).trace.re = ∑ q : n × n, ‖Z q.1 q.2‖ ^ 2 := by
    intro Z
    rw [h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := Complex.conj_mul' (Z q.1 q.2)
    change ((starRingEnd ℂ) (Z q.1 q.2) * Z q.1 q.2).re = _
    rw [this]
    norm_cast
  rw [h1, h2, h2]
  have h3 : ‖∑ q : n × n, star (X q.1 q.2) * Y q.1 q.2‖ ≤
      ∑ q : n × n, ‖X q.1 q.2‖ * ‖Y q.1 q.2‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_))
    rw [norm_mul, norm_star]
  exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- **Cauchy-Schwarz** for the mean values. -/
theorem IsDens.cauchy (hD : IsDens D) (A B : Matrix n n ℂ) :
    ‖(D * (Aᴴ * B)).trace‖ ^ 2 ≤ (D * (Aᴴ * A)).trace.re * (D * (Bᴴ * B)).trace.re := by
  obtain ⟨Y, rfl⟩ := hD.exists_gram
  have key : ∀ Z W : Matrix n n ℂ,
      (Yᴴ * Y * (Zᴴ * W)).trace = ((Z * Yᴴ)ᴴ * (W * Yᴴ)).trace := by
    intro Z W
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [key, key, key]
  exact norm_trace_mul_sq_le _ _

private lemma posSemidef_norm_sub (X : Matrix n n ℂ) :
    (((‖X‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Xᴴ * X).PosSemidef := by
  open scoped MatrixOrder in
  have h := CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := X)
  rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one] at h
  convert h using 2

theorem IsDens.sq_le (hD : IsDens D) (X : Matrix n n ℂ) :
    (D * (Xᴴ * X)).trace.re ≤ ‖X‖ ^ 2 := by
  have h := hD.mono (posSemidef_norm_sub X)
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hD.tr, smul_eq_mul, mul_one,
    Complex.ofReal_re] at h
  exact h

theorem IsDens.sandwich_le (hD : IsDens D) (X P : Matrix n n ℂ) :
    (D * ((X * P)ᴴ * (X * P))).trace.re ≤ ‖X‖ ^ 2 * (D * (Pᴴ * P)).trace.re := by
  have h := hD.mono (X := (X * P)ᴴ * (X * P)) (Y := ((‖X‖ ^ 2 : ℝ) : ℂ) • (Pᴴ * P)) ?_
  · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h
    exact h
  · have := (posSemidef_norm_sub X).conjTranspose_mul_mul_same P
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at this
    rw [Matrix.conjTranspose_mul]
    simpa only [Matrix.mul_assoc] using this

/-- The norm bounds the mean values. -/
theorem IsDens.norm_le (hD : IsDens D) (X : Matrix n n ℂ) : ‖(D * X).trace‖ ≤ ‖X‖ := by
  have h := hD.cauchy 1 X
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hD.tr,
    Complex.one_re, one_mul] at h
  exact le_of_sq_le_sq (h.trans (hD.sq_le X)) (norm_nonneg _)

variable {Q : Matrix n n ℂ} {q : ℝ}

/-- An operator that ends in a projection with a small mean value has a small mean value. -/
theorem IsDens.norm_mul_proj_le (hD : IsDens D) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) (hq : 0 ≤ q)
    (h : (D * Q).trace.re ≤ q ^ 2) (X : Matrix n n ℂ) : ‖(D * (X * Q)).trace‖ ≤ ‖X‖ * q := by
  have h1 := hD.cauchy Xᴴ Q
  rw [Matrix.conjTranspose_conjTranspose, hQ, hQQ] at h1
  have h2 := hD.sq_le Xᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h2
  have h3 : 0 ≤ (D * Q).trace.re := by
    have := hD.nonneg_sq Q
    rwa [hQ, hQQ] at this
  refine le_of_sq_le_sq (h1.trans ?_) (by positivity)
  rw [mul_pow]
  exact mul_le_mul h2 h h3 (by positivity)

theorem IsDens.norm_proj_mul_le (hD : IsDens D) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) (hq : 0 ≤ q)
    (h : (D * Q).trace.re ≤ q ^ 2) (X : Matrix n n ℂ) : ‖(D * (Q * X)).trace‖ ≤ ‖X‖ * q := by
  have h1 := hD.norm_mul_proj_le hQ hQQ hq h Xᴴ
  have h2 : (Q * X)ᴴ = Xᴴ * Q := by rw [Matrix.conjTranspose_mul, hQ]
  rw [← h2, ← hD.star_trace, norm_star, Matrix.l2_opNorm_conjTranspose] at h1
  exact h1

theorem IsDens.norm_proj_mul_proj_le (hD : IsDens D) {Q' : Matrix n n ℂ} (hQ : Qᴴ = Q)
    (hQQ : Q * Q = Q) (hQ' : Q'ᴴ = Q') (hQQ' : Q' * Q' = Q') (hq : 0 ≤ q)
    (h : (D * Q).trace.re ≤ q ^ 2) (h' : (D * Q').trace.re ≤ q ^ 2) (X : Matrix n n ℂ) :
    ‖(D * (Q * X * Q')).trace‖ ≤ ‖X‖ * q ^ 2 := by
  have h1 := hD.cauchy Q (X * Q')
  rw [hQ, hQQ, ← Matrix.mul_assoc Q X Q'] at h1
  have h2 := hD.sandwich_le X Q'
  rw [hQ', hQQ'] at h2
  have h3 : 0 ≤ (D * Q).trace.re := by
    have := hD.nonneg_sq Q
    rwa [hQ, hQQ] at this
  refine le_of_sq_le_sq (h1.trans ?_) (by positivity)
  calc (D * Q).trace.re * (D * ((X * Q')ᴴ * (X * Q'))).trace.re
      ≤ q ^ 2 * (‖X‖ ^ 2 * q ^ 2) :=
        mul_le_mul h (h2.trans (mul_le_mul_of_nonneg_left h' (by positivity)))
          (hD.nonneg_sq _) (by positivity)
    _ = (‖X‖ * q ^ 2) ^ 2 := by ring

/-- The variational principle for the lowest eigenvalue. -/
theorem IsDens.ground_le [Nonempty n] (hD : IsDens D) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    sInf (spectrum ℝ H) ≤ (D * H).trace.re := by
  have hfin : (spectrum ℝ H).Finite := Matrix.finite_real_spectrum
  have hpos : (H - ((sInf (spectrum ℝ H) : ℝ) : ℂ) • 1).PosSemidef := by
    have hHs : IsSelfAdjoint H := hH
    open scoped MatrixOrder in
    have h1 : algebraMap ℝ (Matrix n n ℂ) (sInf (spectrum ℝ H)) ≤ H := by
      rw [algebraMap_le_iff_le_spectrum (a := H)]
      exact fun e he => csInf_le hfin.bddBelow he
    rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one] at h1
    convert h1 using 2
  have h := hD.nonneg hpos
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, hD.tr,
    smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at h
  linarith

end Dens

end MeissnerFlux.OneScale
