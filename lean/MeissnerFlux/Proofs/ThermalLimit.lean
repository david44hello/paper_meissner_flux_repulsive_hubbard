-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SpectralAux

/-!
# The limit of temperature zero on a finite system
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Topology

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- The weight of a state with the energy `x` above the ground states at the temperature `T`. -/
noncomputable def boltz (T x : ℝ) : ℝ :=
  if T = 0 then (if x = 0 then 1 else 0) else Real.exp (-(x / T))

theorem boltz_nonneg (T x : ℝ) : 0 ≤ boltz T x := by
  unfold boltz
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem boltz_zero (T : ℝ) : boltz T 0 = 1 := by
  by_cases hT : T = 0 <;> simp [boltz, hT]

theorem boltz_le_one {T x : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) : boltz T x ≤ 1 := by
  unfold boltz
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg hx hT))

theorem tendsto_boltz {x : ℝ} (hx : 0 ≤ x) :
    Filter.Tendsto (fun T => boltz T x) (𝓝[>] 0) (𝓝 (boltz 0 x)) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp only [boltz_zero]
    exact tendsto_const_nhds
  · have h0 : boltz 0 x = 0 := by simp [boltz, hpos.ne']
    rw [h0]
    have hlim : Filter.Tendsto (fun T : ℝ => Real.exp (-(x / T))) (𝓝[>] 0) (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp ?_)
      exact (tendsto_inv_nhdsGT_zero.const_mul_atTop hpos).congr fun T => (div_eq_mul_inv x T).symm
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    simp [boltz, (Set.mem_Ioi.1 hT).ne']

/-- A Hermitian matrix in its eigenbasis, with the lowest eigenvalue `E`. -/
structure Eigen (H : Matrix n n ℂ) (U : Matrix n n ℂ) (e : n → ℝ) (E : ℝ) : Prop where
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1
  eq : H = sd U e
  low : E = sInf (spectrum ℝ H)
  ground : groundProj H = sd U fun j => if e j = E then 1 else 0
  le : ∀ j, E ≤ e j
  attained : ∃ j, e j = E

theorem exists_eigen {H : Matrix n n ℂ} (hH : H.IsHermitian) : ∃ U e E, Eigen H U e E := by
  obtain ⟨U, e, hU, hU', hHe, hev, hcfc⟩ := exists_sd hH
  have hspec : spectrum ℝ H = Set.range e := by
    rw [hH.spectrum_real_eq_range_eigenvalues, hev]
  have hfin : (Set.range e).Finite := Set.finite_range e
  refine ⟨U, e, sInf (spectrum ℝ H), hU, hU', hHe, rfl, hcfc _, ?_, ?_⟩
  · intro j
    rw [hspec]
    exact csInf_le hfin.bddBelow (Set.mem_range_self j)
  · rw [hspec]
    exact (Set.range_nonempty e).csInf_mem hfin

/-- The sum of the weights of all states. -/
noncomputable def boltzSum (e : n → ℝ) (E T : ℝ) : ℝ := ∑ j, boltz T (e j - E)

namespace Eigen

variable {H U : Matrix n n ℂ} {e : n → ℝ} {E : ℝ}

theorem one_le_sum (h : Eigen H U e E) (T : ℝ) : 1 ≤ boltzSum e E T := by
  obtain ⟨j, hj⟩ := h.attained
  have h1 : boltz T (e j - E) = 1 := by rw [hj, sub_self, boltz_zero]
  rw [← h1]
  exact Finset.single_le_sum (f := fun j => boltz T (e j - E)) (fun j _ => boltz_nonneg _ _)
    (Finset.mem_univ j)

theorem sum_pos (h : Eigen H U e E) (T : ℝ) : 0 < boltzSum e E T :=
  zero_lt_one.trans_le (h.one_le_sum T)

theorem sum_le (h : Eigen H U e E) {T : ℝ} (hT : 0 ≤ T) :
    boltzSum e E T ≤ Fintype.card n := by
  calc boltzSum e E T ≤ ∑ _j : n, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => boltz_le_one hT (sub_nonneg.2 (h.le j))
    _ = _ := by simp

/-- `e^{-H/T}` in the eigenbasis. -/
theorem exp_eq (h : Eigen H U e E) {T : ℝ} (hT : T ≠ 0) :
    NormedSpace.exp ((-(1 / T : ℝ) : ℂ) • H) =
      ((Real.exp (-(E / T)) : ℝ) : ℂ) • sd U fun j => boltz T (e j - E) := by
  have hcast : (-(1 / T : ℝ) : ℂ) = ((-(1 / T) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, h.eq, sd_smul, sd_exp h.left, sd_smul]
  congr 1
  funext j
  simp only [boltz, hT, if_false]
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

theorem density_eq (h : Eigen H U e E) (T : ℝ) :
    (if T = 0 then (groundProj H).trace⁻¹ • groundProj H
      else (NormedSpace.exp ((-(1 / T : ℝ) : ℂ) • H)).trace⁻¹ •
        NormedSpace.exp ((-(1 / T : ℝ) : ℂ) • H)) =
      sd U fun j => (boltzSum e E T)⁻¹ * boltz T (e j - E) := by
  split_ifs with hT
  · subst hT
    have hw : (fun j => if e j = E then (1 : ℝ) else 0) = fun j => boltz 0 (e j - E) := by
      funext j
      simp [boltz, sub_eq_zero]
    have hs : ((∑ j, boltz 0 (e j - E) : ℝ) : ℂ) = ((boltzSum e E 0 : ℝ) : ℂ) := rfl
    rw [h.ground, hw, trace_sd h.left, ← sd_smul, hs, Complex.ofReal_inv]
  · rw [h.exp_eq hT, Matrix.trace_smul, trace_sd h.left, smul_smul, ← sd_smul]
    congr 1
    have hexp : ((Real.exp (-(E / T)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have hsum : ((boltzSum e E T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.sum_pos T).ne'
    have hs : ((∑ j, boltz T (e j - E) : ℝ) : ℂ) = ((boltzSum e E T : ℝ) : ℂ) := rfl
    rw [hs, smul_eq_mul]
    push_cast
    push_cast at hexp hsum
    field_simp

theorem freeEnergy_eq (h : Eigen H U e E) (T : ℝ) :
    freeEnergyAt T H = E - T * Real.log (boltzSum e E T) := by
  unfold freeEnergyAt
  split_ifs with hT
  · rw [hT, zero_mul, sub_zero, h.low]
  · have hcast : (-(1 / T) : ℂ) = (-(1 / T : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, h.exp_eq hT, Matrix.trace_smul, trace_sd h.left, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    change -T * Real.log (Real.exp (-(E / T)) * boltzSum e E T) = _
    rw [Real.log_mul (Real.exp_pos _).ne' (h.sum_pos T).ne', Real.log_exp]
    field_simp
    ring

end Eigen

/-- The density matrix of the state at the temperature `T`. -/
noncomputable def thermalDensity (T : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  if T = 0 then (groundProj H).trace⁻¹ • groundProj H
  else (NormedSpace.exp ((-(1 / T : ℝ) : ℂ) • H)).trace⁻¹ • NormedSpace.exp ((-(1 / T : ℝ) : ℂ) • H)

omit [Nonempty n] in
theorem sd_posSemidef (U : Matrix n n ℂ) {q : n → ℝ} (hq : ∀ j, 0 ≤ q j) : (sd U q).PosSemidef := by
  unfold sd
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
  exact Matrix.PosSemidef.diagonal fun j => Complex.zero_le_real.2 (hq j)

theorem thermalDensity_posSemidef {H : Matrix n n ℂ} (hH : H.IsHermitian) (T : ℝ) :
    (thermalDensity T H).PosSemidef := by
  obtain ⟨U, e, E, h⟩ := exists_eigen hH
  rw [thermalDensity, h.density_eq]
  exact sd_posSemidef U fun j => mul_nonneg (inv_nonneg.2 (h.sum_pos T).le) (boltz_nonneg _ _)

theorem thermalDensity_trace {H : Matrix n n ℂ} (hH : H.IsHermitian) (T : ℝ) :
    (thermalDensity T H).trace = 1 := by
  obtain ⟨U, e, E, h⟩ := exists_eigen hH
  rw [thermalDensity, h.density_eq, trace_sd h.left, ← Finset.mul_sum]
  change (((boltzSum e E T)⁻¹ * boltzSum e E T : ℝ) : ℂ) = 1
  rw [inv_mul_cancel₀ (h.sum_pos T).ne', Complex.ofReal_one]

omit [Nonempty n] in
theorem thermal_eq_trace (H X : Matrix n n ℂ) (T : ℝ) :
    thermal T H X = (thermalDensity T H * X).trace := by
  unfold thermal thermalDensity gibbs
  split_ifs
  · rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm, smul_eq_mul, div_eq_inv_mul]
  · rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm, smul_eq_mul, div_eq_inv_mul]

omit [Nonempty n] in
/-- The state at the temperature `T` commutes with every operator that commutes with `H`. -/
theorem thermalDensity_commute {H V : Matrix n n ℂ} (hH : H.IsHermitian) (hV : Commute V H)
    (T : ℝ) : Commute V (thermalDensity T H) := by
  unfold thermalDensity
  split_ifs
  · exact (hV.symm.cfc_real _).symm.smul_right _
  · exact ((hV.smul_right _).exp_right).smul_right _

/-- Mean values as sums over the eigenvectors. -/
theorem Eigen.thermal_eq {H U : Matrix n n ℂ} {e : n → ℝ} {E : ℝ} (h : Eigen H U e E) (T : ℝ)
    (X : Matrix n n ℂ) : thermal T H X =
      ∑ j, (Uᴴ * X * U) j j * (((boltzSum e E T)⁻¹ * boltz T (e j - E) : ℝ) : ℂ) := by
  rw [thermal_eq_trace, thermalDensity, h.density_eq, Matrix.trace_mul_comm, trace_mul_sd]

/-- For `T → 0` the Gibbs state converges to the mean over the ground states. -/
theorem tendsto_thermal {H : Matrix n n ℂ} (hH : H.IsHermitian) (X : Matrix n n ℂ) :
    Filter.Tendsto (fun T : ℝ => thermal T H X) (𝓝[>] 0) (𝓝 (thermal 0 H X)) := by
  obtain ⟨U, e, E, h⟩ := exists_eigen hH
  simp only [h.thermal_eq]
  have hb : ∀ j, Filter.Tendsto (fun T => boltz T (e j - E)) (𝓝[>] 0) (𝓝 (boltz 0 (e j - E))) :=
    fun j => tendsto_boltz (sub_nonneg.2 (h.le j))
  have hs : Filter.Tendsto (fun T => (boltzSum e E T)⁻¹) (𝓝[>] 0) (𝓝 (boltzSum e E 0)⁻¹) :=
    (tendsto_finsetSum _ fun j _ => hb j).inv₀ (h.sum_pos 0).ne'
  exact tendsto_finsetSum _ fun j _ =>
    ((Complex.continuous_ofReal.tendsto _).comp (hs.mul (hb j))).const_mul _

theorem tendsto_gibbs_atTop {H : Matrix n n ℂ} (hH : H.IsHermitian) (X : Matrix n n ℂ) :
    Filter.Tendsto (fun β : ℝ => gibbs β H X) Filter.atTop (𝓝 (thermal 0 H X)) := by
  refine ((tendsto_thermal hH X).comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with β hβ
  simp [thermal, hβ.ne']

theorem tendsto_freeEnergyAt {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    Filter.Tendsto (fun T : ℝ => freeEnergyAt T H) (𝓝[>] 0) (𝓝 (freeEnergyAt 0 H)) := by
  obtain ⟨U, e, E, h⟩ := exists_eigen hH
  simp only [h.freeEnergy_eq]
  have hid : Filter.Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have hs : Filter.Tendsto (fun T => Real.log (boltzSum e E T)) (𝓝[>] 0)
      (𝓝 (Real.log (boltzSum e E 0))) :=
    (tendsto_finsetSum _ fun j _ => tendsto_boltz (sub_nonneg.2 (h.le j))).log (h.sum_pos 0).ne'
  exact tendsto_const_nhds.sub (hid.mul hs)

theorem freeEnergyAt_le_ground {H : Matrix n n ℂ} (hH : H.IsHermitian) {T : ℝ} (hT : 0 ≤ T) :
    freeEnergyAt T H ≤ sInf (spectrum ℝ H) := by
  obtain ⟨U, e, E, h⟩ := exists_eigen hH
  rw [h.freeEnergy_eq, ← h.low]
  have := mul_nonneg hT (Real.log_nonneg (h.one_le_sum T))
  linarith

/-- The entropy costs at most `T log n`: the energy of the state is close to the lowest one. -/
theorem thermal_energy_le {H : Matrix n n ℂ} (hH : H.IsHermitian) {T : ℝ} (hT : 0 ≤ T) :
    (thermal T H H).re ≤ freeEnergyAt T H + T * Real.log (Fintype.card n) := by
  obtain ⟨U, e, E, h⟩ := exists_eigen hH
  set q : n → ℝ := fun j => (boltzSum e E T)⁻¹ * boltz T (e j - E) with hq
  have hq0 : ∀ j, 0 ≤ q j := fun j =>
    mul_nonneg (inv_nonneg.2 (h.sum_pos T).le) (boltz_nonneg _ _)
  have hq1 : ∑ j, q j = 1 := by
    rw [hq, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (h.sum_pos T).ne'
  have hen : (thermal T H H).re = ∑ j, e j * q j := by
    rw [thermal_eq_trace, thermalDensity, h.density_eq]
    have hH' : (sd U q * H).trace = (sd U q * sd U e).trace := congrArg (fun Z => (sd U q * Z).trace) h.eq
    change (sd U q * H).trace.re = _
    rw [hH', sd_mul h.left, trace_sd h.left, Complex.ofReal_re]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hen, h.freeEnergy_eq]
  rcases hT.eq_or_lt with rfl | hpos
  · have h1 : ∀ j, e j * q j = E * q j := by
      intro j
      by_cases hj : e j = E
      · rw [hj]
      · have : q j = 0 := by simp [hq, boltz, sub_eq_zero, hj]
        rw [this, mul_zero, mul_zero]
    simp only [h1, ← Finset.mul_sum, hq1]
    simp
  · have hvar := gibbs_variational h.left h.right h.left h.right (fun _ => (0 : ℝ)) hq0 hq1
    have hzero : (sd U q * sd U fun _ => (0 : ℝ)).trace.re = 0 := by
      rw [sd_mul h.left, trace_sd h.left, Complex.ofReal_re]
      simp
    rw [hzero] at hvar
    simp only [Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hvar
    have hlog : ∀ j, q j * Real.log (q j) =
        -(q j * (e j - E) / T) - q j * Real.log (boltzSum e E T) := by
      intro j
      have hb : boltz T (e j - E) = Real.exp (-((e j - E) / T)) := by simp [boltz, hpos.ne']
      have : Real.log (q j) = -((e j - E) / T) - Real.log (boltzSum e E T) := by
        rw [hq]
        dsimp only
        rw [Real.log_mul (inv_pos.2 (h.sum_pos T)).ne' (by rw [hb]; positivity), Real.log_inv, hb,
          Real.log_exp]
        ring
      rw [this]
      ring
    have hsum : ∑ j, q j * Real.log (q j) =
        -((∑ j, e j * q j - E) / T) - Real.log (boltzSum e E T) := by
      simp only [hlog, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
        ← Finset.sum_div, hq1, one_mul]
      congr 3
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hsum] at hvar
    have hfin : (∑ j, e j * q j - E) / T ≤
        Real.log (Fintype.card n) - Real.log (boltzSum e E T) := by linarith
    rw [div_le_iff₀ hpos] at hfin
    linarith

theorem norm_thermal_le {H : Matrix n n ℂ} (hH : H.IsHermitian) (X : Matrix n n ℂ) (T : ℝ) :
    ‖thermal T H X‖ ≤ ‖X‖ := by
  obtain ⟨U, e, E, h⟩ := exists_eigen hH
  have hmem : U ∈ unitary (Matrix n n ℂ) := ⟨h.left, h.right⟩
  have hnorm : ‖Uᴴ * X * U‖ = ‖X‖ := by
    have hmem' : Uᴴ ∈ unitary (Matrix n n ℂ) := Unitary.star_mem hmem
    rw [CStarRing.norm_mul_mem_unitary _ hmem, CStarRing.norm_mem_unitary_mul _ hmem']
  rw [h.thermal_eq]
  have hq : ∀ j, 0 ≤ (boltzSum e E T)⁻¹ * boltz T (e j - E) := fun j =>
    mul_nonneg (inv_nonneg.2 (h.sum_pos T).le) (boltz_nonneg _ _)
  calc _ ≤ ∑ j, ‖X‖ * ((boltzSum e E T)⁻¹ * boltz T (e j - E)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, Complex.norm_of_nonneg (hq j)]
        exact mul_le_mul_of_nonneg_right ((norm_entry_le _ _ _).trans_eq hnorm) (hq j)
    _ = ‖X‖ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        change ‖X‖ * ((boltzSum e E T)⁻¹ * boltzSum e E T) = _
        rw [inv_mul_cancel₀ (h.sum_pos T).ne', mul_one]

theorem thermal_nonneg {H X : Matrix n n ℂ} (hH : H.IsHermitian) (hX : X.PosSemidef) (T : ℝ) :
    0 ≤ (thermal T H X).re := by
  obtain ⟨U, e, E, h⟩ := exists_eigen hH
  rw [h.thermal_eq, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Complex.re_mul_ofReal]
  refine mul_nonneg ?_ (mul_nonneg (inv_nonneg.2 (h.sum_pos T).le) (boltz_nonneg _ _))
  exact (Complex.le_def.1 ((hX.conjTranspose_mul_mul_same U).diag_nonneg (i := j))).1

omit [DecidableEq n] [Nonempty n] in
theorem isHermitian_real_smul {X : Matrix n n ℂ} (hX : X.IsHermitian) (r : ℝ) :
    ((r : ℂ) • X).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hX.eq]
  simp

private theorem freeEnergyAt_le_add_pos {H X : Matrix n n ℂ} (hH : H.IsHermitian)
    (hX : X.IsHermitian) {T : ℝ} (hT : 0 < T) :
    freeEnergyAt T (H + X) ≤ freeEnergyAt T H + (thermal T H X).re := by
  obtain ⟨W, g, hW, hW', hHg, -, -⟩ := exists_sd (isHermitian_real_smul hH (-(1 / T)))
  obtain ⟨U, a, hU, hU', hHa, -, -⟩ := exists_sd (isHermitian_real_smul (hH.add hX) (-(1 / T)))
  have key := log_partition_sub_le hU hU' hW hW' a g
  have hcast : (-(1 / T) : ℂ) = ((-(1 / T) : ℝ) : ℂ) := by push_cast; rfl
  have hFH : freeEnergyAt T H = -T * Real.log (∑ l, Real.exp (g l)) := by
    rw [freeEnergyAt, if_neg hT.ne', hcast, hHg, sd_exp hW, trace_sd hW, Complex.ofReal_re]
  have hFX : freeEnergyAt T (H + X) = -T * Real.log (∑ l, Real.exp (a l)) := by
    rw [freeEnergyAt, if_neg hT.ne', hcast, hHa, sd_exp hU, trace_sd hU, Complex.ofReal_re]
  have hdiff : sd W g - sd U a = ((1 / T : ℝ) : ℂ) • X := by
    rw [← hHg, ← hHa, smul_add]
    push_cast
    simp only [neg_smul]
    abel
  have hth : (thermal T H X).re = (X * sd W fun l => Real.exp (g l)).trace.re /
      ∑ l, Real.exp (g l) := by
    have hc : (-((1 / T : ℝ) : ℂ)) = ((-(1 / T) : ℝ) : ℂ) := by push_cast; rfl
    rw [thermal, if_neg hT.ne', gibbs, hc, hHg, sd_exp hW, trace_sd hW, Complex.div_ofReal_re]
  rw [hdiff, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_div_assoc,
    ← hth] at key
  rw [hFH, hFX]
  have hmul := mul_le_mul_of_nonneg_left key hT.le
  have hcancel : T * (1 / T * (thermal T H X).re) = (thermal T H X).re := by field_simp
  rw [hcancel] at hmul
  linarith

/-- The inequality of Peierls and Bogoliubov. -/
theorem freeEnergyAt_le_add {H X : Matrix n n ℂ} (hH : H.IsHermitian) (hX : X.IsHermitian) {T : ℝ}
    (hT : 0 ≤ T) : freeEnergyAt T (H + X) ≤ freeEnergyAt T H + (thermal T H X).re := by
  rcases hT.eq_or_lt with rfl | hpos
  · refine le_of_tendsto_of_tendsto (tendsto_freeEnergyAt (hH.add hX))
      ((tendsto_freeEnergyAt hH).add
        ((Complex.continuous_re.tendsto _).comp (tendsto_thermal hH X))) ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact freeEnergyAt_le_add_pos hH hX hT
  · exact freeEnergyAt_le_add_pos hH hX hpos

omit [Nonempty n] in
theorem thermal_neg (H X : Matrix n n ℂ) (T : ℝ) : thermal T H (-X) = -thermal T H X := by
  rw [thermal_eq_trace, thermal_eq_trace, Matrix.mul_neg, Matrix.trace_neg]

/-- The free energy is monotone. -/
theorem freeEnergyAt_mono {H H' : Matrix n n ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (h : (H' - H).PosSemidef) {T : ℝ} (hT : 0 ≤ T) : freeEnergyAt T H ≤ freeEnergyAt T H' := by
  have key := freeEnergyAt_le_add hH' (X := -(H' - H)) (hH'.sub hH).neg hT
  rw [show H' + -(H' - H) = H by abel, thermal_neg, Complex.neg_re] at key
  linarith [thermal_nonneg hH' h T]

theorem thermal_const {H : Matrix n n ℂ} (hH : H.IsHermitian) (r : ℝ) (T : ℝ) :
    thermal T H ((r : ℂ) • 1) = r := by
  rw [thermal_eq_trace, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    thermalDensity_trace hH, smul_eq_mul, mul_one]

theorem freeEnergyAt_add_const {H : Matrix n n ℂ} (hH : H.IsHermitian) (r : ℝ) {T : ℝ}
    (hT : 0 ≤ T) : freeEnergyAt T (H + (r : ℂ) • 1) = freeEnergyAt T H + r := by
  have hone : ∀ r : ℝ, ((r : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := fun r =>
    isHermitian_real_smul Matrix.isHermitian_one r
  refine le_antisymm ?_ ?_
  · have key := freeEnergyAt_le_add hH (hone r) hT
    rwa [thermal_const hH, Complex.ofReal_re] at key
  · have key := freeEnergyAt_le_add (hH.add (hone r)) (hone (-r)) hT
    rw [thermal_const (hH.add (hone r)), Complex.ofReal_re] at key
    have hsum : H + (r : ℂ) • 1 + ((-r : ℝ) : ℂ) • 1 = H := by
      push_cast
      rw [neg_smul, add_neg_cancel_right]
    rw [hsum] at key
    linarith

end MeissnerFlux
