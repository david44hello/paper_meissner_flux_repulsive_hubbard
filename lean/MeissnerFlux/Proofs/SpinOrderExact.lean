-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SpinGauss
public import MeissnerFlux.Proofs.SpinOrderRot

/-!
# A measurement of many commuting operators with feedback

For a family of real functions `b v` on the torus the operators `∑ b_x S^x_x` are measured weakly,
and the signs that are found are used for the sources in the Gaussian domination. The mean over the
results is computed exactly.
-/

@[expose] public section

namespace MeissnerFlux.SpinOrder

open scoped Matrix ComplexOrder

set_option linter.unusedSectionVars false

variable {d L : ℕ} [NeZero d] [NeZero L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The value of `∑ b_x S^x_x` for the values `s` of the spins. -/
noncomputable def angle (b : ι → Torus d L → ℝ) (s : Torus d L → Bool) (v : ι) : ℝ :=
  ∑ x, b v x * spinVal (s x)

/-- `∏ cos (b_v(x) + b_v(y))`. -/
noncomputable def cosP (b : ι → Torus d L → ℝ) (x y : Torus d L) : ℝ :=
  ∏ v, Real.cos (b v x + b v y)

/-- `∏ cos (b_v(x) - b_v(y))`. -/
noncomputable def cosM (b : ι → Torus d L → ℝ) (x y : Torus d L) : ℝ :=
  ∏ v, Real.cos (b v x - b v y)

/-- `∏ cos b_v(x)`. -/
noncomputable def cosO (b : ι → Torus d L → ℝ) (x : Torus d L) : ℝ := ∏ v, Real.cos (b v x)

/-- The factors by which the measurement multiplies the entries of an operator. -/
noncomputable def cosDiff (b : ι → Torus d L → ℝ) : SpinOp d L := fun s t =>
  ((∏ v, Real.cos (angle b s v - angle b t v) : ℝ) : ℂ)

/-- The operator of the measurement with the results `z`. -/
noncomputable def measOp (b : ι → Torus d L → ℝ) (z : ι → Bool) : SpinOp d L :=
  Matrix.diagonal fun s => (measAmp (angle b s) z : ℂ)

theorem sum_measOp (b : ι → Torus d L → ℝ) (K : SpinOp d L) :
    ∑ z, measOp b z * K * measOp b z = cosDiff b ⊙ K := by
  ext s t
  rw [Matrix.sum_apply, Matrix.hadamard_apply, cosDiff, ← sum_measAmp_mul]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [measOp, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

theorem angle_sub {b : ι → Torus d L → ℝ} {x y : Torus d L} (hxy : x ≠ y)
    {s t : Torus d L → Bool} (h : ∀ w, w ≠ x → w ≠ y → s w = t w) (v : ι) :
    angle b s v - angle b t v =
      b v x * (spinVal (s x) - spinVal (t x)) + b v y * (spinVal (s y) - spinVal (t y)) := by
  rw [angle, angle, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  refine Finset.sum_eq_add x y hxy ?_ ?_ ?_
  · intro w _ hw
    rw [h w hw.1 hw.2, sub_self, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ x) h
  · intro h
    exact absurd (Finset.mem_univ y) h

theorem cosDiff_bond {b : ι → Torus d L → ℝ} {x y : Torus d L} (hxy : x ≠ y)
    {s t : Torus d L → Bool} (h : ∀ w, w ≠ x → w ≠ y → s w = t w) :
    cosDiff b s t = ((∏ v, Real.cos (b v x * (spinVal (s x) - spinVal (t x)) +
      b v y * (spinVal (s y) - spinVal (t y))) : ℝ) : ℂ) := by
  rw [cosDiff, Finset.prod_congr rfl fun v _ => by rw [angle_sub hxy h v]]

theorem spinVal_sub_tf : spinVal true - spinVal false = 1 := by
  simp only [spinVal, ite_true, Bool.false_eq_true, ite_false]
  norm_num

theorem spinVal_sub_ft : spinVal false - spinVal true = -1 := by
  simp only [spinVal, ite_true, Bool.false_eq_true, ite_false]
  norm_num

/-- The factor on a bond on which both spins change, by the values of the spins. -/
theorem cosDiff_flip {b : ι → Torus d L → ℝ} {x y : Torus d L} (hxy : x ≠ y)
    {s t : Torus d L → Bool} (h : ∀ w, w ≠ x → w ≠ y → s w = t w) (hx : s x ≠ t x)
    (hy : s y ≠ t y) :
    cosDiff b s t = if s x = s y then (cosP b x y : ℂ) else (cosM b x y : ℂ) := by
  rw [cosDiff_bond hxy h, cosP, cosM]
  have h1 : ∀ a c : ℝ, a * -1 + c * -1 = -(a + c) := fun a c => by ring
  have h2 : ∀ a c : ℝ, a * -1 + c * 1 = -(a - c) := fun a c => by ring
  have h3 : ∀ a c : ℝ, a * 1 + c * -1 = a - c := fun a c => by ring
  have h4 : ∀ a c : ℝ, a * 1 + c * 1 = a + c := fun a c => by ring
  revert hx hy
  cases s x <;> cases t x <;> cases s y <;> cases t y <;>
    simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, implies_true, spinVal_sub_tf,
      spinVal_sub_ft, h1, h2, h3, h4, Real.cos_neg, reduceCtorEq, not_false_eq_true, forall_const,
      ite_true, ite_false]

theorem cosDiff_hadamard_spinY {b : ι → Torus d L → ℝ} {x y : Torus d L} (hxy : x ≠ y) :
    cosDiff b ⊙ (spinY x * spinY y) =
      (((cosP b x y + cosM b x y) / 2 : ℝ) : ℂ) • (spinY x * spinY y) -
        (((cosP b x y - cosM b x y) / 2 : ℝ) : ℂ) • (spinX x * spinX y) := by
  classical
  ext s t
  rw [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, spinY, spinY,
    spinX, spinX, siteOp_mul_siteOp_apply hxy, siteOp_mul_siteOp_apply hxy]
  split_ifs with h
  · by_cases hx : s x = t x
    · simp [pauliY, pauliX, hx]
    by_cases hy : s y = t y
    · simp [pauliY, pauliX, hy]
    rw [cosDiff_flip hxy h hx hy]
    push_cast
    revert hx hy
    cases s x <;> cases t x <;> cases s y <;> cases t y <;>
      simp [pauliY, pauliX, smul_eq_mul] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
  · simp

theorem cosDiff_hadamard_spinX {b : ι → Torus d L → ℝ} {x y : Torus d L} (hxy : x ≠ y) :
    cosDiff b ⊙ (spinX x * spinX y) =
      (((cosP b x y + cosM b x y) / 2 : ℝ) : ℂ) • (spinX x * spinX y) -
        (((cosP b x y - cosM b x y) / 2 : ℝ) : ℂ) • (spinY x * spinY y) := by
  classical
  ext s t
  rw [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, spinY, spinY,
    spinX, spinX, siteOp_mul_siteOp_apply hxy, siteOp_mul_siteOp_apply hxy]
  split_ifs with h
  · by_cases hx : s x = t x
    · simp [pauliY, pauliX, hx]
    by_cases hy : s y = t y
    · simp [pauliY, pauliX, hy]
    rw [cosDiff_flip hxy h hx hy]
    push_cast
    revert hx hy
    cases s x <;> cases t x <;> cases s y <;> cases t y <;>
      simp [pauliY, pauliX, smul_eq_mul] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
  · simp

theorem cosDiff_self (b : ι → Torus d L → ℝ) (s : Torus d L → Bool) : cosDiff b s s = 1 := by
  simp [cosDiff]

theorem cosDiff_hadamard_diagonal (b : ι → Torus d L → ℝ) (w : (Torus d L → Bool) → ℂ) :
    cosDiff b ⊙ Matrix.diagonal w = Matrix.diagonal w := by
  rw [Matrix.hadamard_diagonal]
  congr 1
  funext s
  simp [cosDiff_self]

theorem cosDiff_hadamard_spinZ (b : ι → Torus d L → ℝ) (x y : Torus d L) :
    cosDiff b ⊙ (spinZ x * spinZ y) = spinZ x * spinZ y := by
  rw [spinZ_eq_diagonal, spinZ_eq_diagonal, Matrix.diagonal_mul_diagonal, cosDiff_hadamard_diagonal]

theorem cosDiff_hadamard_site (b : ι → Torus d L → ℝ) (x : Torus d L) :
    cosDiff b ⊙ spinX x = (cosO b x : ℂ) • spinX x := by
  ext s t
  rw [Matrix.hadamard_apply, Matrix.smul_apply, spinX, siteOp]
  split_ifs with h
  · by_cases hx : s x = t x
    · simp [pauliX, hx]
    have h1 : cosDiff b s t = (cosO b x : ℂ) := by
      rw [cosDiff, cosO]
      congr 1
      refine Finset.prod_congr rfl fun v _ => ?_
      have h2 : angle b s v - angle b t v = b v x * (spinVal (s x) - spinVal (t x)) := by
        rw [angle, angle, ← Finset.sum_sub_distrib]
        simp only [← mul_sub]
        refine Finset.sum_eq_single x (fun w _ hw => ?_) fun h => absurd (Finset.mem_univ x) h
        rw [h w hw, sub_self, mul_zero]
      rw [h2]
      revert hx
      cases s x <;> cases t x <;> simp [spinVal_sub_tf, spinVal_sub_ft]
    rw [h1, smul_eq_mul]
  · simp

/-- The mean value after the measurement, as a linear map. -/
noncomputable def measMean (D : SpinOp d L) (b : ι → Torus d L → ℝ) : SpinOp d L →ₗ[ℂ] ℂ where
  toFun K := (rot D * (cosDiff b ⊙ K)).trace
  map_add' K K' := by rw [Matrix.hadamard_add, Matrix.mul_add, Matrix.trace_add]
  map_smul' r K := by
    rw [Matrix.hadamard_smul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]

/-- The energy of the bond `{x, y}` after the measurement. -/
noncomputable def bondEnergy (D : SpinOp d L) (b : ι → Torus d L → ℝ) (Δ : ℝ) (x y : Torus d L) :
    ℝ :=
  -((1 + (cosP b x y + cosM b x y) / 2) * corrX D x y) - (cosP b x y - cosM b x y) / 2 * corrZ D x y -
    Δ * ((cosP b x y + cosM b x y) / 2 * corrZ D x y + (cosP b x y - cosM b x y) / 2 * corrX D x y)

theorem rot_spinHam (Δ f : ℝ) : rot (spinHam d L Δ f) =
    -(∑ x : Torus d L, ∑ j : Fin d, (spinZ x * spinZ (x + unitVec j) -
      spinY x * spinY (x + unitVec j) + (Δ : ℂ) • (spinX x * spinX (x + unitVec j)))) -
      (f : ℂ) • ∑ x : Torus d L, spinX x := by
  let R : SpinOp d L →ₗ[ℂ] SpinOp d L :=
    { toFun := rot
      map_add' := fun K K' => by simp only [rot, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r K => by simp only [rot, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  have hR : ∀ K, rot K = R K := fun _ => rfl
  have h1 : ∀ x y : Torus d L, R (spinX x * spinX y) = spinZ x * spinZ y := fun x y => by
    rw [← hR, rot_mul, rot_spinX, rot_spinX]
  have h2 : ∀ x y : Torus d L, R (spinZ x * spinZ y) = spinX x * spinX y := fun x y => by
    rw [← hR, rot_mul, rot_spinZ, rot_spinZ]
  have h3 : ∀ x y : Torus d L, R (spinY x * spinY y) = spinY x * spinY y := fun x y => by
    rw [← hR, rot_spinY_mul]
  have h4 : ∀ x : Torus d L, R (spinZ x) = spinX x := fun x => by rw [← hR, rot_spinZ]
  rw [hR, spinHam]
  simp only [map_sub, map_neg, map_sum, map_add, map_smul, h1, h2, h3, h4]

theorem re_measMean_spinHam {D : SpinOp d L} (hL : Even L) (hL2 : 2 ≤ L)
    (hD : Commute D (stagZ d L)) (b : ι → Torus d L → ℝ) (Δ f : ℝ) :
    (measMean D b (rot (spinHam d L Δ f))).re =
      ∑ x : Torus d L, ∑ j : Fin d, bondEnergy D b Δ x (x + unitVec j) -
        f * ∑ x : Torus d L, cosO b x * meanZ D x := by
  have h1 : ∀ x y : Torus d L, (measMean D b (spinZ x * spinZ y)).re = corrX D x y := by
    intro x y
    change (rot D * (cosDiff b ⊙ (spinZ x * spinZ y))).trace.re = _
    rw [cosDiff_hadamard_spinZ, re_trace_spinZ_mul, corrX]
  have hX : ∀ x y : Torus d L, (rot D * (spinX x * spinX y)).trace.re = corrZ D x y := by
    intro x y
    rw [re_trace_spinX_mul, corrX, rot_rot]
  have hY : ∀ (x : Torus d L) (j : Fin d),
      (rot D * (spinY x * spinY (x + unitVec j))).trace.re = -corrX D x (x + unitVec j) := by
    intro x j
    rw [trace_rot_mul, rot_spinY_mul, re_trace_spinY_mul hL hL2 hD]
  have h2 : ∀ (x : Torus d L) (j : Fin d), (measMean D b (spinY x * spinY (x + unitVec j))).re =
      (cosP b x (x + unitVec j) + cosM b x (x + unitVec j)) / 2 * -corrX D x (x + unitVec j) -
        (cosP b x (x + unitVec j) - cosM b x (x + unitVec j)) / 2 * corrZ D x (x + unitVec j) := by
    intro x j
    change (rot D * (cosDiff b ⊙ (spinY x * spinY (x + unitVec j)))).trace.re = _
    rw [cosDiff_hadamard_spinY (ne_add_unitVec hL2 x j), Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Complex.sub_re,
      smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hX, hY]
  have h3 : ∀ (x : Torus d L) (j : Fin d), (measMean D b (spinX x * spinX (x + unitVec j))).re =
      (cosP b x (x + unitVec j) + cosM b x (x + unitVec j)) / 2 * corrZ D x (x + unitVec j) -
        (cosP b x (x + unitVec j) - cosM b x (x + unitVec j)) / 2 * -corrX D x (x + unitVec j) := by
    intro x j
    change (rot D * (cosDiff b ⊙ (spinX x * spinX (x + unitVec j)))).trace.re = _
    rw [cosDiff_hadamard_spinX (ne_add_unitVec hL2 x j), Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Complex.sub_re,
      smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hX, hY]
  have h4 : ∀ x : Torus d L, (measMean D b (spinX x)).re = cosO b x * meanZ D x := by
    intro x
    change (rot D * (cosDiff b ⊙ spinX x)).trace.re = _
    rw [cosDiff_hadamard_site, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, trace_rot_mul, rot_spinX, re_trace_spinZ]
  rw [rot_spinHam]
  simp only [map_sub, map_neg, map_sum, map_add, map_smul, Complex.sub_re, Complex.neg_re,
    Complex.re_sum, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, h1, h2, h3, h4]
  rw [← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bondEnergy]
  ring

/-- The energy of the state itself. -/
theorem re_trace_spinHam {D : SpinOp d L} (hL : Even L) (hL2 : 2 ≤ L)
    (hD : Commute D (stagZ d L)) (Δ f : ℝ) :
    (D * spinHam d L Δ f).trace.re =
      ∑ x : Torus d L, ∑ j : Fin d, (-(2 * corrX D x (x + unitVec j)) -
        Δ * corrZ D x (x + unitVec j)) - f * ∑ x : Torus d L, meanZ D x := by
  have h := re_measMean_spinHam hL hL2 hD (fun (_ : Unit) (_ : Torus d L) => (0 : ℝ)) Δ f
  have h1 : cosDiff (fun (_ : Unit) (_ : Torus d L) => (0 : ℝ)) ⊙ rot (spinHam d L Δ f) =
      rot (spinHam d L Δ f) := by
    ext s t
    simp [Matrix.hadamard_apply, cosDiff, angle]
  have h2 : measMean D (fun (_ : Unit) (_ : Torus d L) => (0 : ℝ)) (rot (spinHam d L Δ f)) =
      (D * spinHam d L Δ f).trace := by
    change (rot D * (cosDiff _ ⊙ rot (spinHam d L Δ f))).trace = _
    rw [h1, trace_rot_mul, rot_rot]
  rw [h2] at h
  rw [h]
  simp only [bondEnergy, cosP, cosM, cosO, add_zero, sub_zero, Real.cos_zero, Finset.prod_const_one,
    one_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The exact inequality.** The state after the measurement is compared with the ground state
energy of the Hamiltonian with the source that belongs to the results of the measurement. -/
theorem measurement_bound {D : SpinOp d L} (hL : Even L) (hL4 : 4 ≤ L) {Δ : ℝ} (hΔ : 0 ≤ Δ) (f : ℝ)
    (hD : D.PosSemidef) (hD1 : D.trace = 1) (hDc : Commute D (stagZ d L))
    (b r : ι → Torus d L → ℝ) :
    sInf (spectrum ℝ (spinHam d L Δ f)) ≤
      ∑ x : Torus d L, ∑ j : Fin d, bondEnergy D b Δ x (x + unitVec j) -
        f * ∑ x : Torus d L, cosO b x * meanZ D x +
      ∑ s, probZ (rot D) s * ∑ x : Torus d L, ∑ j : Fin d,
        ((∑ v, (r v x - r v (x + unitVec j)) ^ 2) / 2 +
          (∑ v, Real.sin (2 * angle b s v) * (r v x - r v (x + unitVec j))) ^ 2 / 2 -
          (∑ v, Real.sin (2 * angle b s v) * (r v x - r v (x + unitVec j))) *
            (spinVal (s x) - spinVal (s (x + unitVec j)))) := by
  set E := sInf (spectrum ℝ (spinHam d L Δ f)) with hE
  -- the source that belongs to the results `z`
  let h : (ι → Bool) → Torus d L → Fin d → ℝ := fun z x j =>
    ∑ v, sgn (z v) * (r v x - r v (x + unitVec j))
  let w : (ι → Bool) → (Torus d L → Bool) → ℝ := fun z s => ∑ x : Torus d L, ∑ j : Fin d,
    (h z x j ^ 2 / 2 - h z x j * (spinVal (s x) - spinVal (s (x + unitVec j))))
  let K : (ι → Bool) → SpinOp d L := fun z => spinHam d L Δ f + ∑ x : Torus d L, ∑ j : Fin d,
        (((h z x j ^ 2 / 2 : ℝ) : ℂ) • (1 : SpinOp d L) -
          (h z x j : ℂ) • (spinX x - spinX (x + unitVec j)))
  have hK : ∀ z, (K z).IsHermitian := by
    intro z
    refine (spinHam_isHermitian Δ f).add (isHermitian_sum' _ fun x _ => isHermitian_sum' _ fun j _ => ?_)
    exact (isHermitian_real_smul' Matrix.isHermitian_one _).sub (isHermitian_real_smul'
      (Matrix.IsHermitian.sub (siteOp_conjTranspose x pauliX_conjTranspose)
        (siteOp_conjTranspose _ pauliX_conjTranspose)) _)
  have hrot : ∀ z, rot (K z - (E : ℂ) • (1 : SpinOp d L)) =
      rot (spinHam d L Δ f) + Matrix.diagonal fun s => ((w z s - E : ℝ) : ℂ) := by
    intro z
    let R : SpinOp d L →ₗ[ℂ] SpinOp d L :=
      { toFun := rot
        map_add' := fun K K' => by simp only [rot, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r K => by
          simp only [rot, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    have hR : ∀ K, rot K = R K := fun _ => rfl
    have h1 : R 1 = 1 := by rw [← hR, rot_one]
    have h2 : ∀ x : Torus d L, R (spinX x) = spinZ x := fun x => by rw [← hR, rot_spinX]
    rw [hR, hR]
    simp only [K, map_sub, map_add, map_sum, map_smul, h1, h2, add_sub_assoc]
    congr 1
    ext s t
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, spinZ_eq_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hst
    · simp only [w]
      push_cast
      simp only [mul_one]
    · simp
  have hpos : ∀ z, 0 ≤ (rot D * (measOp b z * (rot (spinHam d L Δ f)) * measOp b z)).trace.re +
      ∑ s, probZ (rot D) s * (signWeight (fun v => Real.sin (2 * angle b s v)) z * (w z s - E)) := by
    intro z
    have h1 : (K z - (E : ℂ) • (1 : SpinOp d L)).PosSemidef :=
      posSemidef_sub_of_le_sInf (hK z) (spin_gaussian_domination hL hL4 hΔ f (h z))
    have h2 : (measOp b z)ᴴ = measOp b z := by
      rw [measOp, Matrix.diagonal_conjTranspose]
      congr 1
      funext s
      simp
    have h3 := (rot_posSemidef h1).mul_mul_conjTranspose_same (measOp b z)
    rw [h2, hrot z] at h3
    have h4 := re_trace_mul_nonneg (rot_posSemidef hD) h3
    have h5 : measOp b z * (rot (spinHam d L Δ f) + Matrix.diagonal fun s => ((w z s - E : ℝ) : ℂ)) *
        measOp b z = measOp b z * (rot (spinHam d L Δ f)) * measOp b z +
          Matrix.diagonal fun s => ((signWeight (fun v => Real.sin (2 * angle b s v)) z *
            (w z s - E) : ℝ) : ℂ) := by
      rw [Matrix.mul_add, Matrix.add_mul]
      congr 1
      rw [measOp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext s
      rw [← measAmp_mul_self]
      push_cast
      ring
    rw [h5, Matrix.mul_add, Matrix.trace_add, Complex.add_re, re_trace_mul_diagonal] at h4
    exact h4
  have hsum : 0 ≤ ∑ z, ((rot D * (measOp b z * (rot (spinHam d L Δ f)) * measOp b z)).trace.re +
      ∑ s, probZ (rot D) s * (signWeight (fun v => Real.sin (2 * angle b s v)) z * (w z s - E))) :=
    Finset.sum_nonneg fun z _ => hpos z
  rw [Finset.sum_add_distrib, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, sum_measOp,
    Finset.sum_comm] at hsum
  have henergy := re_measMean_spinHam hL (by omega) hDc b Δ f
  change (rot D * (cosDiff b ⊙ rot (spinHam d L Δ f))).trace.re = _ at henergy
  rw [henergy] at hsum
  have hp1 : ∑ s, probZ (rot D) s = 1 := sum_probZ (by rw [trace_rot, hD1])
  have hinner : ∑ s, ∑ z, probZ (rot D) s *
      (signWeight (fun v => Real.sin (2 * angle b s v)) z * (w z s - E)) ≤
      ∑ s, probZ (rot D) s * ∑ x : Torus d L, ∑ j : Fin d,
        ((∑ v, (r v x - r v (x + unitVec j)) ^ 2) / 2 +
          (∑ v, Real.sin (2 * angle b s v) * (r v x - r v (x + unitVec j))) ^ 2 / 2 -
          (∑ v, Real.sin (2 * angle b s v) * (r v x - r v (x + unitVec j))) *
            (spinVal (s x) - spinVal (s (x + unitVec j)))) - E := by
    have h1 : E = ∑ s, probZ (rot D) s * E := by rw [← Finset.sum_mul, hp1, one_mul]
    conv_rhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Finset.mul_sum, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (probZ_nonneg (rot_posSemidef hD) s)
    have h2 : ∑ z, signWeight (fun v => Real.sin (2 * angle b s v)) z * (w z s - E) =
        ∑ z, signWeight (fun v => Real.sin (2 * angle b s v)) z * w z s - E := by
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_signWeight, one_mul]
    rw [h2]
    refine sub_le_sub_right ?_ E
    simp only [w, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    exact sum_signWeight_quadratic _ _
  linarith

/-- The state in which all spins point in the direction `x` has the energy `-dN/4`. -/
theorem sInf_spinHam_le (hL2 : 2 ≤ L) (Δ f : ℝ) :
    sInf (spectrum ℝ (spinHam d L Δ f)) ≤ -(d * (L : ℝ) ^ d / 4) := by
  classical
  have h1 := rot_posSemidef (posSemidef_sub_of_le_sInf (spinHam_isHermitian (d := d) (L := L) Δ f)
    le_rfl)
  have h2 : rot (spinHam d L Δ f - ((sInf (spectrum ℝ (spinHam d L Δ f)) : ℝ) : ℂ) • 1) =
      rot (spinHam d L Δ f) - ((sInf (spectrum ℝ (spinHam d L Δ f)) : ℝ) : ℂ) • 1 := by
    conv_rhs => rw [← rot_one]
    simp only [rot, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [h2] at h1
  have h3 := (Complex.le_def.1 (h1.diag_nonneg (i := fun _ => true))).1
  rw [Matrix.sub_apply, rot_spinHam, Matrix.smul_apply, Matrix.one_apply_eq] at h3
  have h4 : ∀ x j, (spinZ x * spinZ (x + unitVec j) : SpinOp d L) (fun _ => true) (fun _ => true) =
      1 / 4 := by
    intro x j
    rw [spinZ, spinZ, siteOp_mul_siteOp_apply (ne_add_unitVec hL2 x j)]
    simp [pauliZ]
    norm_num
  have h5 : ∀ x j, (spinY x * spinY (x + unitVec j) : SpinOp d L) (fun _ => true) (fun _ => true) =
      0 := by
    intro x j
    rw [spinY, spinY, siteOp_mul_siteOp_apply (ne_add_unitVec hL2 x j)]
    simp [pauliY]
  have h6 : ∀ x j, (spinX x * spinX (x + unitVec j) : SpinOp d L) (fun _ => true) (fun _ => true) =
      0 := by
    intro x j
    rw [spinX, spinX, siteOp_mul_siteOp_apply (ne_add_unitVec hL2 x j)]
    simp [pauliX]
  have h7 : ∀ x : Torus d L, (spinX x : SpinOp d L) (fun _ => true) (fun _ => true) = 0 := by
    intro x
    simp [spinX, siteOp, pauliX]
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.add_apply,
    Matrix.smul_apply, h4, h5, h6, h7] at h3
  have h8 : (Finset.univ : Finset (Torus d L)).card = L ^ d := by
    simp [ZMod.card]
  simp only [Finset.sum_const, h8, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul,
    mul_zero, sub_zero, add_zero, mul_one, Complex.sub_re, Complex.neg_re,
    Complex.zero_re, Complex.ofReal_re] at h3
  have h9 : ((((L ^ d : ℕ) : ℂ) * ((d : ℂ) * (1 / 4)))).re = (L : ℝ) ^ d * (d * (1 / 4)) := by
    rw [show (((L ^ d : ℕ) : ℂ) * ((d : ℂ) * (1 / 4))) = (((L : ℝ) ^ d * (d * (1 / 4)) : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
  rw [h9] at h3
  linarith

end MeissnerFlux.SpinOrder
