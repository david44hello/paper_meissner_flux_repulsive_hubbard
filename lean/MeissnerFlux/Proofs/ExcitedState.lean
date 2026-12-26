-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.LatticeOps

/-!
# States on a finite system: Cauchy-Schwarz, odd operators, and symmetries
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Topology

namespace Exc

section General

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {H : Matrix n n ℂ}

/-! ### Linearity and positivity -/

theorem thermal_add (T : ℝ) (H X Y : Matrix n n ℂ) :
    thermal T H (X + Y) = thermal T H X + thermal T H Y := by
  simp only [thermal_eq_trace, Matrix.mul_add, Matrix.trace_add]

theorem thermal_sub (T : ℝ) (H X Y : Matrix n n ℂ) :
    thermal T H (X - Y) = thermal T H X - thermal T H Y := by
  simp only [thermal_eq_trace, Matrix.mul_sub, Matrix.trace_sub]

theorem thermal_neg (T : ℝ) (H X : Matrix n n ℂ) :
    thermal T H (-X) = -thermal T H X := by
  simp only [thermal_eq_trace, Matrix.mul_neg, Matrix.trace_neg]

theorem thermal_smul (T : ℝ) (H X : Matrix n n ℂ) (z : ℂ) :
    thermal T H (z • X) = z * thermal T H X := by
  simp only [thermal_eq_trace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem thermal_sum {ι : Type*} (T : ℝ) (H : Matrix n n ℂ) (s : Finset ι) (X : ι → Matrix n n ℂ) :
    thermal T H (∑ i ∈ s, X i) = ∑ i ∈ s, thermal T H (X i) := by
  simp only [thermal_eq_trace, Matrix.mul_sum, Matrix.trace_sum]

theorem thermal_one (hH : H.IsHermitian) (T : ℝ) : thermal T H 1 = 1 := by
  rw [thermal_eq_trace, Matrix.mul_one, thermalDensity_trace hH]

open scoped MatrixOrder in
theorem exists_sqrt {B : Matrix n n ℂ} (hB : B.PosSemidef) : ∃ D : Matrix n n ℂ, B = Dᴴ * D :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hB.nonneg

theorem trace_mul_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨D, rfl⟩ := exists_sqrt hB
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hA.mul_mul_conjTranspose_same D).trace_nonneg

theorem thermal_nonneg (hH : H.IsHermitian) (T : ℝ) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    0 ≤ thermal T H X := by
  rw [thermal_eq_trace]
  exact trace_mul_nonneg (thermalDensity_posSemidef hH T) hX

theorem thermal_re_nonneg (hH : H.IsHermitian) (T : ℝ) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    0 ≤ (thermal T H X).re := (Complex.le_def.1 (thermal_nonneg hH T hX)).1

theorem thermal_adjoint (hH : H.IsHermitian) (T : ℝ) (X : Matrix n n ℂ) :
    thermal T H Xᴴ = starRingEnd ℂ (thermal T H X) := by
  have hρ := (thermalDensity_posSemidef hH T).isHermitian
  rw [thermal_eq_trace, thermal_eq_trace]
  have h : thermalDensity T H * Xᴴ = (X * thermalDensity T H)ᴴ := by
    rw [Matrix.conjTranspose_mul, hρ.eq]
  rw [h, Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
  rfl

/-- The inequality of Cauchy and Schwarz for a state. -/
theorem thermal_cauchy (hH : H.IsHermitian) (T : ℝ) (A B : Matrix n n ℂ) :
    ‖thermal T H (Aᴴ * B)‖ ^ 2 ≤ (thermal T H (Aᴴ * A)).re * (thermal T H (Bᴴ * B)).re := by
  set b := thermal T H (Aᴴ * B) with hb
  set a := (thermal T H (Aᴴ * A)).re with ha
  set c := (thermal T H (Bᴴ * B)).re with hc
  have hb' : thermal T H (Bᴴ * A) = starRingEnd ℂ b := by
    rw [hb, ← thermal_adjoint hH, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have ha0 : 0 ≤ a := thermal_re_nonneg hH T (Matrix.posSemidef_conjTranspose_mul_self A)
  have hc0 : 0 ≤ c := thermal_re_nonneg hH T (Matrix.posSemidef_conjTranspose_mul_self B)
  have key : ∀ t : ℝ, 0 ≤ (‖b‖ ^ 2 * c) * (t * t) + (-2 * ‖b‖ ^ 2) * t + a := by
    intro t
    set z : ℂ := -(t : ℂ) * starRingEnd ℂ b with hz
    have h := thermal_re_nonneg hH T (Matrix.posSemidef_conjTranspose_mul_self (A + z • B))
    have hexp : (A + z • B)ᴴ * (A + z • B) =
        Aᴴ * A + z • (Aᴴ * B) + (starRingEnd ℂ z) • (Bᴴ * A) +
          (starRingEnd ℂ z * z) • (Bᴴ * B) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]
      rw [show star z = starRingEnd ℂ z from rfl]
      abel
    rw [hexp, thermal_add, thermal_add, thermal_add, thermal_smul, thermal_smul, thermal_smul,
      hb', ← hb] at h
    have h1 : z * b = ((-t * ‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [hz, mul_assoc, Complex.conj_mul']
      push_cast
      ring
    have h2 : starRingEnd ℂ z * starRingEnd ℂ b = ((-t * ‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [← map_mul, h1, Complex.conj_ofReal]
    have h3 : starRingEnd ℂ z * z = ((t ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [hz, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_conj]
      have := Complex.conj_mul' b
      push_cast
      linear_combination ((t : ℂ) ^ 2) * this
    rw [h1, h2, h3, Complex.add_re, Complex.add_re, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, ← ha, ← hc] at h
    linarith
  have hd := discrim_le_zero key
  unfold discrim at hd
  rcases (norm_nonneg b).eq_or_lt with h0 | h0
  · rw [← h0]
    nlinarith [mul_nonneg ha0 hc0]
  · have hpos : 0 < ‖b‖ ^ 2 := by positivity
    have h4 : ‖b‖ ^ 2 * ‖b‖ ^ 2 ≤ ‖b‖ ^ 2 * (a * c) := by nlinarith
    exact le_of_mul_le_mul_left h4 hpos

omit [Nonempty n] in
theorem norm_proj_le {P : Matrix n n ℂ} (hP : P.IsHermitian) (hP2 : P * P = P) : ‖P‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [hP.eq, hP2] at h
  by_contra hcon
  push Not at hcon
  nlinarith

/-- An operator that vanishes between the states without excitation has a small mean value. -/
theorem norm_thermal_le_of_proj (hH : H.IsHermitian) (T : ℝ) {Q O : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) (hO : (1 - Q) * O * (1 - Q) = 0) :
    ‖thermal T H O‖ ≤ 2 * ‖O‖ * Real.sqrt (thermal T H Q).re := by
  have hq : 0 ≤ (thermal T H Q).re := by
    refine thermal_re_nonneg hH T ?_
    have := Matrix.posSemidef_conjTranspose_mul_self Q
    rwa [hQ.eq, hQ2] at this
  have hP : (1 - Q).IsHermitian := Matrix.isHermitian_one.sub hQ
  have hP2 : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hQ2]
    simp
  have hsplit : O = Qᴴ * O + ((Oᴴ * (1 - Q))ᴴ * Q) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP.eq, hQ.eq]
    have h1 : (1 - Q) * O * Q = (1 - Q) * O := by
      rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hO
      exact hO.symm
    rw [h1, Matrix.sub_mul, Matrix.one_mul]
    abel
  have hb1 : ‖thermal T H (Qᴴ * O)‖ ≤ ‖O‖ * Real.sqrt (thermal T H Q).re := by
    have h1 := thermal_cauchy hH T Q O
    rw [hQ.eq, hQ2] at h1
    have h2 : (thermal T H (Oᴴ * O)).re ≤ ‖O‖ ^ 2 := by
      refine (Complex.re_le_norm _).trans ((norm_thermal_le hH _ T).trans ?_)
      rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]
    rw [hQ.eq]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hq]
    nlinarith [mul_le_mul_of_nonneg_left h2 hq]
  have hb2 : ‖thermal T H ((Oᴴ * (1 - Q))ᴴ * Q)‖ ≤ ‖O‖ * Real.sqrt (thermal T H Q).re := by
    have h1 := thermal_cauchy hH T (Oᴴ * (1 - Q)) Q
    rw [hQ.eq, hQ2] at h1
    have h2 : (thermal T H ((Oᴴ * (1 - Q))ᴴ * (Oᴴ * (1 - Q)))).re ≤ ‖O‖ ^ 2 := by
      refine (Complex.re_le_norm _).trans ((norm_thermal_le hH _ T).trans ?_)
      rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← sq]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      rw [Matrix.l2_opNorm_conjTranspose]
      have := norm_proj_le hP hP2
      nlinarith [norm_nonneg O]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hq]
    nlinarith [mul_le_mul_of_nonneg_left h2 hq]
  calc ‖thermal T H O‖ = ‖thermal T H (Qᴴ * O) + thermal T H ((Oᴴ * (1 - Q))ᴴ * Q)‖ := by
        rw [← thermal_add, ← hsplit]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- An operator that changes its sign under a symmetry of `H` has the mean value zero. -/
theorem thermal_eq_zero_of_odd (hH : H.IsHermitian) (T : ℝ) {P O : Matrix n n ℂ}
    (hP : P * P = 1) (hPH : Commute P H) (hO : P * O * P = -O) : thermal T H O = 0 := by
  have hc := thermalDensity_commute hH hPH T
  have h1 : thermal T H (P * O * P) = thermal T H O := by
    rw [thermal_eq_trace, thermal_eq_trace, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc (thermalDensity T H), hP,
      Matrix.mul_one]
  rw [hO, thermal_neg] at h1
  exact neg_eq_self.1 h1

/-! ### Comparison of free energies through positive temperatures -/

theorem freeEnergyAt_le_of_pos {H H' : Matrix n n ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ T : ℝ, 0 < T → freeEnergyAt T H ≤ freeEnergyAt T H' + g T) {T : ℝ} (hT : 0 ≤ T) :
    freeEnergyAt T H ≤ freeEnergyAt T H' + g T := by
  rcases hT.eq_or_lt with h0 | h0
  · subst h0
    refine le_of_tendsto_of_tendsto (tendsto_freeEnergyAt hH)
      ((tendsto_freeEnergyAt hH').add (hg.continuousWithinAt.tendsto)) ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact h T hT
  · exact h T h0

omit [Nonempty n] in
theorem freeEnergyAt_of_pos (H : Matrix n n ℂ) {T : ℝ} (hT : 0 < T) :
    freeEnergyAt T H =
      -T * Real.log (NormedSpace.exp ((-(1 / T : ℝ) : ℂ) • H)).trace.re := by
  unfold freeEnergyAt
  rw [ite_eq_right hT.ne']
  push_cast
  rfl

theorem freeEnergyAt_eq_of_trace {H H' : Matrix n n ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (h : ∀ β : ℝ, (NormedSpace.exp ((-β : ℂ) • H)).trace.re =
      (NormedSpace.exp ((-β : ℂ) • H')).trace.re) {T : ℝ} (hT : 0 ≤ T) :
    freeEnergyAt T H = freeEnergyAt T H' := by
  have h1 : ∀ T : ℝ, 0 < T → freeEnergyAt T H = freeEnergyAt T H' := by
    intro T hT
    rw [freeEnergyAt_of_pos H hT, freeEnergyAt_of_pos H' hT, h]
  refine le_antisymm ?_ ?_
  · simpa using freeEnergyAt_le_of_pos hH hH' (g := fun _ => 0) continuous_const
      (fun T hT => by simpa using (h1 T hT).le) hT
  · simpa using freeEnergyAt_le_of_pos hH' hH (g := fun _ => 0) continuous_const
      (fun T hT => by simpa using (h1 T hT).ge) hT

/-- The free energy does not change under a unitary map. -/
theorem freeEnergyAt_unitary {H U : Matrix n n ℂ} (hH : H.IsHermitian) (hU : Uᴴ * U = 1) {T : ℝ}
    (hT : 0 ≤ T) : freeEnergyAt T (U * H * Uᴴ) = freeEnergyAt T H := by
  refine freeEnergyAt_eq_of_trace (Matrix.isHermitian_mul_mul_conjTranspose U hH) hH ?_ hT
  intro β
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv hU
  have e : (-β : ℂ) • (U * H * Uᴴ) = U * ((-β : ℂ) • H) * U⁻¹ := by
    rw [hinv, Matrix.mul_smul, Matrix.smul_mul]
  rw [e, Matrix.exp_conj U _ (IsUnit.of_mul_eq_one_right Uᴴ hU), hinv, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, hU, Matrix.one_mul]

end General

/-! ### Antiunitary symmetries -/

section Mirror

variable {M : Type*} [Fintype M] [LinearOrder M] {W H : Op M}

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

theorem mirror_isHermitian (hH : H.IsHermitian) : (mirror W H).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [← Mir.adjoint, hH.eq]

theorem mirror_exp_smul (hW : Wᴴ * W = 1) (β : ℝ) (H : Op M) :
    NormedSpace.exp ((-β : ℂ) • mirror W H) = mirror W (NormedSpace.exp ((-β : ℂ) • H)) := by
  rw [mirror_exp hW, Mir.smul, map_neg, Complex.conj_ofReal]

theorem freeEnergyAt_mirror (hW : Wᴴ * W = 1) (hH : H.IsHermitian) {T : ℝ} (hT : 0 ≤ T) :
    freeEnergyAt T (mirror W H) = freeEnergyAt T H := by
  refine freeEnergyAt_eq_of_trace (mirror_isHermitian hH) hH ?_ hT
  intro β
  rw [mirror_exp_smul hW, trace_mirror hW, Complex.conj_re]

theorem gibbs_mirror (hW : Wᴴ * W = 1) (β : ℝ) (H X : Op M) :
    gibbs β (mirror W H) (mirror W X) = starRingEnd ℂ (gibbs β H X) := by
  unfold gibbs
  rw [mirror_exp_smul hW, ← Mir.mul hW, trace_mirror hW, trace_mirror hW, map_div₀]

/-- An antiunitary symmetry changes the mean values only by a complex conjugation. -/
theorem thermal_mirror (hW : Wᴴ * W = 1) (hH : H.IsHermitian) {T : ℝ} (hT : 0 ≤ T) (X : Op M) :
    thermal T (mirror W H) (mirror W X) = starRingEnd ℂ (thermal T H X) := by
  have hpos : ∀ T : ℝ, 0 < T →
      thermal T (mirror W H) (mirror W X) = starRingEnd ℂ (thermal T H X) := by
    intro T hT
    unfold thermal
    rw [ite_eq_right hT.ne', ite_eq_right hT.ne', gibbs_mirror hW]
  rcases hT.eq_or_lt with h0 | h0
  · subst h0
    have h1 := tendsto_thermal (mirror_isHermitian (W := W) hH) (mirror W X)
    have h2 := (Complex.continuous_conj.tendsto _).comp (tendsto_thermal hH X)
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact hpos T hT
  · exact hpos T h0

end Mirror

end Exc

end MeissnerFlux
