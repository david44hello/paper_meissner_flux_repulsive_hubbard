-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.ThermalLimit

/-!
# A trial state with a pair field (Lemma 12.6, the part for finite matrices)
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- The operator `D = (1 + η O / σ) / (1 + η²)^{1/2}`. -/
noncomputable def trialD (O : Matrix n n ℂ) (η σ : ℝ) : Matrix n n ℂ :=
  (((1 + η ^ 2).sqrt⁻¹ : ℝ) : ℂ) • (1 + ((η / σ : ℝ) : ℂ) • O)

/-- The variational principle for the free energy, with the entropy of the trial state. -/
private theorem freeEnergyAt_le_trial {K : Matrix n n ℂ} (hK : K.IsHermitian) {T : ℝ} (hT : 0 ≤ T)
    {W : Matrix n n ℂ} (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1) {q : n → ℝ} (hq : ∀ k, 0 ≤ q k)
    (hq1 : ∑ k, q k = 1) :
    freeEnergyAt T K ≤ (sd W q * K).trace.re + T * ∑ k, q k * Real.log (q k) := by
  obtain ⟨U, e, E, h⟩ := exists_eigen hK
  obtain ⟨hS, hS'⟩ := overlap_unitary h.left h.right hW hW'
  have htr : (sd W q * K).trace.re =
      ∑ k, ∑ l, Complex.normSq ((Wᴴ * U) k l) * (q k * e l) := by
    have : (sd W q * K).trace = (sd W q * sd U e).trace := congrArg (fun Z => (sd W q * Z).trace) h.eq
    rw [this, trace_sd_mul_sd, Complex.ofReal_re]
  rw [h.freeEnergy_eq]
  rcases hT.eq_or_lt with rfl | hpos
  · rw [zero_mul, zero_mul, sub_zero, add_zero, htr]
    calc E = ∑ k, ∑ l, Complex.normSq ((Wᴴ * U) k l) * (q k * E) := by
          simp only [← Finset.sum_mul, row_sum hS, one_mul, hq1]
      _ ≤ _ := Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.le l) (hq k))
            (Complex.normSq_nonneg _)
  · have key := gibbs_variational h.left h.right hW hW' (fun l => -((e l - E) / T)) hq hq1
    have hsum : ∑ l, Real.exp (-((e l - E) / T)) = boltzSum e E T := by
      simp [boltzSum, boltz, hpos.ne']
    have hleft : (sd W q * sd U fun l => -((e l - E) / T)).trace.re =
        -(((sd W q * K).trace.re - E) / T) := by
      rw [trace_sd_mul_sd, Complex.ofReal_re, htr]
      have h1 : ∀ k l, Complex.normSq ((Wᴴ * U) k l) * (q k * -((e l - E) / T)) =
          -(Complex.normSq ((Wᴴ * U) k l) * (q k * e l) / T) +
            Complex.normSq ((Wᴴ * U) k l) * (q k * E / T) := fun k l => by ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
        ← Finset.sum_mul, row_sum hS, one_mul, hq1]
      ring
    rw [hleft, hsum] at key
    have hmul := mul_le_mul_of_nonneg_left key hpos.le
    have hc : T * (-(((sd W q * K).trace.re - E) / T) - ∑ k, q k * Real.log (q k)) =
        -((sd W q * K).trace.re - E) - T * ∑ k, q k * Real.log (q k) := by
      field_simp
    rw [hc] at hmul
    linarith

/-- The entropy of the state `D ρ D` with `ρ = e^a`. -/
private theorem entropy_trial_le {U W D : Matrix n n ℂ} (hU : U * Uᴴ = 1) (hW : Wᴴ * W = 1)
    (hD : Dᴴ = D) (a : n → ℝ) {q : n → ℝ}
    (hρ : D * sd U (fun l => Real.exp (a l)) * D = sd W q) :
    (∀ k, 0 ≤ q k) ∧ ∑ k, q k * Real.log (q k) ≤
      (D * D * sd U fun l => Real.exp (a l) * a l).trace.re + (D * D * sd W q).trace.re -
        ∑ k, q k := by
  set M : Matrix n n ℂ := Wᴴ * D * U with hM
  have hqk : ∀ k, q k = ∑ l, Complex.normSq (M k l) * Real.exp (a l) := by
    intro k
    have h1 : Matrix.diagonal (fun i => (q i : ℂ)) =
        M * Matrix.diagonal (fun l => (Real.exp (a l) : ℂ)) * Mᴴ := by
      calc Matrix.diagonal (fun i => (q i : ℂ)) = Wᴴ * sd W q * W := by
            unfold sd
            calc _ = (Wᴴ * W) * Matrix.diagonal (fun i => (q i : ℂ)) * (Wᴴ * W) := by
                  rw [hW, Matrix.one_mul, Matrix.mul_one]
              _ = _ := by simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [← hρ, hM, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, hD]
            unfold sd
            simp only [Matrix.mul_assoc]
    have h2 := congrFun (congrFun h1 k) k
    rw [Matrix.diagonal_apply_eq, Matrix.mul_apply] at h2
    have h3 := congrArg Complex.re h2
    rw [Complex.ofReal_re, Complex.re_sum] at h3
    rw [h3]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, RCLike.star_def, mul_right_comm,
      Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hq : ∀ k, 0 ≤ q k := fun k => by
    rw [hqk k]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (Complex.normSq_nonneg _) (Real.exp_pos _).le
  refine ⟨hq, ?_⟩
  have hterm : ∀ k, q k * Real.log (q k) ≤
      ∑ l, Complex.normSq (M k l) * (Real.exp (a l) * a l) +
        q k * ∑ l, Complex.normSq (M k l) - q k := by
    intro k
    rcases (hq k).eq_or_lt with h0 | hpos
    · have hz : ∀ l, Complex.normSq (M k l) = 0 := by
        intro l
        have hs := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
          mul_nonneg (Complex.normSq_nonneg (M k l)) (Real.exp_pos (a l)).le).1
            ((hqk k).symm.trans h0.symm) l (Finset.mem_univ l)
        exact (mul_eq_zero.1 hs).resolve_right (Real.exp_pos _).ne'
      simp [← h0, hz]
    · have hl : ∀ l, Complex.normSq (M k l) * Real.exp (a l) * (Real.log (q k) - a l) ≤
          Complex.normSq (M k l) * Real.exp (a l) * (q k * Real.exp (-a l) - 1) := by
        intro l
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (Complex.normSq_nonneg _) (Real.exp_pos _).le)
        have hlog := Real.log_le_sub_one_of_pos (x := q k * Real.exp (-a l)) (by positivity)
        rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
        linarith
      have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hl l
      have hL : ∑ l, Complex.normSq (M k l) * Real.exp (a l) * (Real.log (q k) - a l) =
          q k * Real.log (q k) - ∑ l, Complex.normSq (M k l) * (Real.exp (a l) * a l) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hqk k]
        congr 1
        exact Finset.sum_congr rfl fun l _ => by ring
      have hR : ∑ l, Complex.normSq (M k l) * Real.exp (a l) * (q k * Real.exp (-a l) - 1) =
          q k * ∑ l, Complex.normSq (M k l) - q k := by
        have h1 : ∀ l, Complex.normSq (M k l) * Real.exp (a l) * (q k * Real.exp (-a l) - 1) =
            q k * Complex.normSq (M k l) - Complex.normSq (M k l) * Real.exp (a l) := by
          intro l
          have h2 : Real.exp (a l) * Real.exp (-a l) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          linear_combination q k * Complex.normSq (M k l) * h2
        simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hqk k]
      rw [hL, hR] at hsum
      linarith
  have hcol : ∀ l, ∑ k, Complex.normSq (M k l) = ((Uᴴ * (D * D) * U) l l).re := by
    intro l
    have hW' : W * Wᴴ = 1 := mul_eq_one_comm.1 hW
    have h1 : Uᴴ * (D * D) * U = Mᴴ * M := by
      rw [hM, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hD]
      calc Uᴴ * (D * D) * U = Uᴴ * D * (W * Wᴴ) * D * U := by
            rw [hW', Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h1, diag_conjTranspose_mul_self]
  have hrow : ∀ k, ∑ l, Complex.normSq (M k l) = ((Wᴴ * (D * D) * W) k k).re := by
    intro k
    have h1 : Wᴴ * (D * D) * W = Mᴴᴴ * Mᴴ := by
      rw [Matrix.conjTranspose_conjTranspose, hM, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD]
      calc Wᴴ * (D * D) * W = Wᴴ * D * (U * Uᴴ) * D * W := by
            rw [hU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h1, diag_conjTranspose_mul_self]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.normSq_conj]
  calc ∑ k, q k * Real.log (q k) ≤ ∑ k, (∑ l, Complex.normSq (M k l) * (Real.exp (a l) * a l) +
        q k * ∑ l, Complex.normSq (M k l) - q k) := Finset.sum_le_sum fun k _ => hterm k
    _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_comm, trace_mul_sd,
          trace_mul_sd, Complex.re_sum, Complex.re_sum]
        congr 2
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.sum_mul, hcol, Complex.re_mul_ofReal]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [hrow, Complex.re_mul_ofReal, mul_comm]

private theorem trialD_isHermitian {O : Matrix n n ℂ} (hO : O.IsHermitian) (η σ : ℝ) :
    (trialD O η σ)ᴴ = trialD O η σ := by
  have h1 : (1 + ((η / σ : ℝ) : ℂ) • O).IsHermitian :=
    Matrix.isHermitian_one.add (isHermitian_real_smul hO _)
  exact isHermitian_real_smul h1 _

/-- The mean value of `O⁴`. -/
private theorem thermal_pow_four_le {H O : Matrix n n ℂ} (hH : H.IsHermitian) (hO : O.IsHermitian)
    (T : ℝ) : (thermal T H (O * O * (O * O))).re ≤ ‖O‖ ^ 2 * (thermal T H (O * O)).re := by
  obtain ⟨U, e, E, h⟩ := exists_eigen hH
  rw [h.thermal_eq, h.thermal_eq, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Complex.re_mul_ofReal, Complex.re_mul_ofReal, ← mul_assoc (‖O‖ ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (inv_nonneg.2 (h.sum_pos T).le) (boltz_nonneg _ _))
  have h4 : Uᴴ * (O * O * (O * O)) * U = (O * (O * U))ᴴ * (O * (O * U)) := by
    simp only [Matrix.conjTranspose_mul, hO.eq, Matrix.mul_assoc]
  have h2 : Uᴴ * (O * O) * U = (O * U)ᴴ * (O * U) := by
    simp only [Matrix.conjTranspose_mul, hO.eq, Matrix.mul_assoc]
  rw [h4, h2, diag_conjTranspose_mul_self, diag_conjTranspose_mul_self]
  exact col_norm_le O (O * U) j

/-- The mean value as a linear map. -/
private noncomputable def meanLin (T : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] ℂ where
  toFun X := (thermalDensity T H * X).trace
  map_add' X Y := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' r X := by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]

private theorem meanLin_apply (T : ℝ) (H X : Matrix n n ℂ) : meanLin T H X = thermal T H X :=
  (thermal_eq_trace H X T).symm

private theorem meanLin_comm {H : Matrix n n ℂ} (hH : H.IsHermitian) (T : ℝ) (X : Matrix n n ℂ) :
    meanLin T H (X * H) = meanLin T H (H * X) := by
  change (thermalDensity T H * (X * H)).trace = (thermalDensity T H * (H * X)).trace
  have hc : H * thermalDensity T H = thermalDensity T H * H :=
    (thermalDensity_commute hH (Commute.refl H) T).eq
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hc, Matrix.mul_assoc]

theorem boltz_antitone {T x y : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) (hxy : x ≤ y) :
    boltz T y ≤ boltz T x := by
  unfold boltz
  split_ifs with h0 h1 h2 h2
  · exact le_rfl
  · exact absurd (le_antisymm (hxy.trans_eq h1) hx) h2
  · exact zero_le_one
  · exact le_rfl
  · exact Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right hxy hT))

/-- The mean value of the double commutator is not negative. -/
theorem thermal_double_comm_nonneg {H O : Matrix n n ℂ} (hH : H.IsHermitian) (hO : O.IsHermitian)
    {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ (thermal T H (O * (H * O - O * H) - (H * O - O * H) * O)).re := by
  obtain ⟨U, e, E, h⟩ := exists_eigen hH
  have h1 := trace_double_comm hO h.left h.right e
    fun j => (boltzSum e E T)⁻¹ * boltz T (e j - E)
  rw [← h.eq] at h1
  rw [thermal_eq_trace, thermalDensity, h.density_eq, Matrix.trace_mul_comm, h1]
  have h2 := symm_sum_le (w := fun j l => Complex.normSq ((Uᴴ * O * U) j l)) (f := fun _ _ => 0)
    (g := fun j l => 2 * ((boltzSum e E T)⁻¹ * boltz T (e j - E) * (e l - e j)))
    (fun _ _ => Complex.normSq_nonneg _) (fun j l => normSq_symm hO U j l) (fun j l => by
      have hs := inv_nonneg.2 (h.sum_pos T).le
      have hkey : 0 ≤ (boltz T (e j - E) - boltz T (e l - E)) * (e l - e j) := by
        rcases le_total (e j) (e l) with hle | hle
        · exact mul_nonneg (sub_nonneg.2 (boltz_antitone hT (sub_nonneg.2 (h.le j))
            (sub_le_sub_right hle E))) (sub_nonneg.2 hle)
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (boltz_antitone hT
            (sub_nonneg.2 (h.le l)) (sub_le_sub_right hle E))) (sub_nonpos.2 hle)
      have := mul_nonneg hs hkey
      nlinarith)
  simpa using h2

/-- The free energy of the trial state, before the numbers are inserted. -/
private theorem trial_raw {H X D : Matrix n n ℂ} (hH : H.IsHermitian) (hX : X.IsHermitian)
    (hD : Dᴴ = D) {T : ℝ} (hT : 0 ≤ T) (hone : (meanLin T H (D * D)).re = 1) :
    freeEnergyAt T (H - X) ≤ freeEnergyAt T H + ((meanLin T H (D * H * D)).re -
      (meanLin T H (H * (D * D))).re) + T * ((meanLin T H (D * (D * D) * D)).re - 1) -
        (meanLin T H (D * X * D)).re := by
  obtain ⟨U, e, E, h⟩ := exists_eigen hH
  set ρ := thermalDensity T H with hρ
  have hρU : ρ = sd U fun j => (boltzSum e E T)⁻¹ * boltz T (e j - E) := by
    rw [hρ, thermalDensity, h.density_eq]
  have hcyc : ∀ Y, (D * ρ * D * Y).trace = meanLin T H (D * Y * D) := by
    intro Y
    change _ = (ρ * (D * Y * D)).trace
    calc (D * ρ * D * Y).trace = (D * (ρ * D * Y)).trace := by simp only [Matrix.mul_assoc]
      _ = (ρ * D * Y * D).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have hcyc' : ∀ Y Z, (Y * ρ * Z).trace = meanLin T H (Z * Y) := by
    intro Y Z
    change _ = (ρ * (Z * Y)).trace
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hpsd : (D * ρ * D).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD,
      (thermalDensity_posSemidef hH T).isHermitian.eq, Matrix.mul_assoc]
  obtain ⟨W, q, hW, hW', hq, -, -⟩ := exists_sd hpsd
  have hq1 : ∑ k, q k = 1 := by
    have ht := trace_sd hW q
    rw [← hq] at ht
    have h2 := hcyc 1
    rw [Matrix.mul_one, Matrix.mul_one] at h2
    have h3 := congrArg Complex.re (ht.symm.trans h2)
    rwa [Complex.ofReal_re, hone] at h3
  have hq0 : ∀ k, 0 ≤ q k := by
    intro k
    have h1 : (D * ρ * D).PosSemidef := by
      have := (thermalDensity_posSemidef hH T).mul_mul_conjTranspose_same D
      rwa [hD] at this
    have h2 := (h1.conjTranspose_mul_mul_same W).diag_nonneg (i := k)
    have h3 : Wᴴ * (D * ρ * D) * W = Matrix.diagonal fun i => (q i : ℂ) := by
      rw [hq]
      unfold sd
      calc _ = (Wᴴ * W) * Matrix.diagonal (fun i => (q i : ℂ)) * (Wᴴ * W) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hW, Matrix.one_mul, Matrix.mul_one]
    rw [h3, Matrix.diagonal_apply_eq] at h2
    exact Complex.zero_le_real.1 h2
  have hvar := freeEnergyAt_le_trial (hH.sub hX) hT hW hW' hq0 hq1
  have hent : T * ∑ k, q k * Real.log (q k) ≤ freeEnergyAt T H - (meanLin T H (H * (D * D))).re +
      T * ((meanLin T H (D * (D * D) * D)).re - 1) := by
    rcases hT.eq_or_lt with h0 | hpos
    · have hE : H * ρ = (E : ℂ) • ρ := by
        have h1 : H * ρ = sd U e * sd U fun j => (boltzSum e E T)⁻¹ * boltz T (e j - E) := by
          rw [← hρU]
          exact congrArg (· * ρ) h.eq
        rw [h1, sd_mul h.left, hρU, sd_smul]
        congr 1
        funext j
        by_cases hj : e j = E
        · rw [hj]
        · simp [boltz, ← h0, sub_eq_zero, hj]
      have h2 : meanLin T H (H * (D * D)) = E * meanLin T H (D * D) := by
        rw [← meanLin_comm hH]
        change (ρ * (D * D * H)).trace = E * (ρ * (D * D)).trace
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hE, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul, Matrix.trace_mul_comm]
      rw [h2, Complex.re_ofReal_mul, hone, h.freeEnergy_eq, ← h0]
      simp
    · set a : n → ℝ := fun l => -((e l - E) / T) - Real.log (boltzSum e E T) with ha
      have hexp : ∀ l, Real.exp (a l) = (boltzSum e E T)⁻¹ * boltz T (e l - E) := by
        intro l
        rw [ha]
        dsimp only
        rw [Real.exp_sub, Real.exp_log (h.sum_pos T)]
        simp only [boltz, hpos.ne', if_false]
        rw [div_eq_inv_mul]
      have hρa : ρ = sd U fun l => Real.exp (a l) := by
        rw [hρU]
        congr 1
        funext l
        exact (hexp l).symm
      have hs : D * sd U (fun l => Real.exp (a l)) * D = sd W q := by rw [← hρa, hq]
      have key := (entropy_trial_le h.right hW hD a hs).2
      have hTa : ((T : ℝ) : ℂ) • sd U (fun l => Real.exp (a l) * a l) =
          ((freeEnergyAt T H : ℝ) : ℂ) • ρ - H * ρ := by
        have h1 : H * ρ = sd U e * sd U fun l => Real.exp (a l) := by
          rw [← hρa]
          exact congrArg (· * ρ) h.eq
        rw [h1, sd_mul h.left, hρa, sd_smul, sd_smul]
        unfold sd
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
        congr 3
        funext l
        rw [← Complex.ofReal_sub]
        congr 1
        rw [h.freeEnergy_eq, ha]
        dsimp only
        field_simp
        ring
      have h4 : T * (D * D * sd U fun l => Real.exp (a l) * a l).trace.re =
          freeEnergyAt T H - (meanLin T H (H * (D * D))).re := by
        rw [← Complex.re_ofReal_mul, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, hTa,
          Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, Complex.sub_re,
          smul_eq_mul, Complex.re_ofReal_mul]
        have h5 : (D * D * ρ).trace = meanLin T H (D * D) := Matrix.trace_mul_comm _ _
        have h6 : (D * D * (H * ρ)).trace = meanLin T H (H * (D * D)) := by
          rw [← meanLin_comm hH]
          change _ = (ρ * (D * D * H)).trace
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        rw [h5, h6, hone, mul_one]
      have h7 : (D * D * sd W q).trace.re = (meanLin T H (D * (D * D) * D)).re := by
        rw [← hq, Matrix.trace_mul_comm, hcyc]
      rw [h7, hq1] at key
      have := mul_le_mul_of_nonneg_left key hpos.le
      calc _ ≤ _ := this
        _ = _ := by rw [← h4]; ring
  have hen : (sd W q * (H - X)).trace.re =
      (meanLin T H (D * H * D)).re - (meanLin T H (D * X * D)).re := by
    rw [← hq, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hcyc, hcyc]
  rw [hen] at hvar
  linarith

/-- The free energy in the field `X` is at most the one of the trial state `D ρ D`. -/
theorem freeEnergyAt_sub_le_trial {H O X : Matrix n n ℂ} (hH : H.IsHermitian) (hO : O.IsHermitian)
    (hX : X.IsHermitian) {T η σ : ℝ} (hT : 0 ≤ T) (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ)
    (hσO : σ ^ 2 = (thermal T H (O * O)).re) (hηO : η * ‖O‖ ≤ σ) (h1 : thermal T H O = 0)
    (h3 : thermal T H (O * O * O) = 0) :
    freeEnergyAt T (H - X) ≤ freeEnergyAt T H +
      η ^ 2 / (2 * σ ^ 2) * (thermal T H (O * (H * O - O * H) - (H * O - O * H) * O)).re +
      5 * T * η ^ 2 - (thermal T H (trialD O η σ * X * trialD O η σ)).re := by

  set D := trialD O η σ with hD
  set c : ℝ := (1 + η ^ 2).sqrt⁻¹ with hc
  set r : ℝ := η / σ with hr
  have hDe : D = (c : ℂ) • (1 + (r : ℂ) • O) := rfl
  have hpos : (0 : ℝ) < 1 + η ^ 2 := by positivity
  have hcc : c ^ 2 * (1 + η ^ 2) = 1 := by
    rw [hc, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hrσ : r * σ = η := by rw [hr, div_mul_cancel₀ _ hσ.ne']
  set t := meanLin T H with ht
  have t1 : t 1 = 1 := by
    change (thermalDensity T H * 1).trace = 1
    rw [Matrix.mul_one, thermalDensity_trace hH]
  have tO : t O = 0 := (meanLin_apply T H O).trans h1
  have tO3 : t (O * (O * O)) = 0 := by
    rw [← Matrix.mul_assoc]
    exact (meanLin_apply T H _).trans h3
  have tO2 : (t (O * O)).re = σ ^ 2 := by rw [hσO, ht, meanLin_apply]
  have tO4 : (t (O * (O * (O * O)))).re ≤ ‖O‖ ^ 2 * σ ^ 2 := by
    have := thermal_pow_four_le hH hO T
    rwa [← hσO, ← meanLin_apply, Matrix.mul_assoc] at this
  have hone : (t (D * D)).re = 1 := by
    have h2 : t (D * D) = (c ^ 2 : ℝ) * (1 + (r ^ 2 : ℝ) * t (O * O)) := by
      rw [hDe]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one, map_add, map_smul, smul_eq_mul, t1, tO]
      push_cast
      ring
    rw [h2, Complex.re_ofReal_mul, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, tO2]
    linear_combination hcc + c ^ 2 * (r * σ + η) * hrσ
  have hraw := trial_raw hH hX (trialD_isHermitian hO η σ) hT hone
  have hdc : (t (D * H * D)).re - (t (H * (D * D))).re = c ^ 2 * (r ^ 2 / 2 *
      (thermal T H (O * (H * O - O * H) - (H * O - O * H) * O)).re) := by
    have hcomm1 : t (O * H) = t (H * O) := meanLin_comm hH T O
    have hcomm2 : t (O * (O * H)) = t (H * (O * O)) := by
      rw [← Matrix.mul_assoc]
      exact meanLin_comm hH T (O * O)
    have h2 : t (D * H * D) - t (H * (D * D)) = ((c ^ 2 * (r ^ 2 / 2) : ℝ) : ℂ) *
        t (O * (H * O - O * H) - (H * O - O * H) * O) := by
      rw [hDe]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, map_add, map_sub,
        map_smul, smul_eq_mul]
      rw [hcomm1, hcomm2]
      push_cast
      ring
    rw [← Complex.sub_re, h2, Complex.re_ofReal_mul, ht, meanLin_apply, mul_assoc]
  have hfour : (t (D * (D * D) * D)).re = c ^ 4 * (1 + 6 * η ^ 2 +
      r ^ 4 * (t (O * (O * (O * O)))).re) := by
    have h2 : t (D * (D * D) * D) = ((c ^ 4 : ℝ) : ℂ) * (1 + ((6 * r ^ 2 : ℝ) : ℂ) * t (O * O) +
        ((r ^ 4 : ℝ) : ℂ) * t (O * (O * (O * O)))) := by
      rw [hDe]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_assoc, map_add, map_smul, smul_eq_mul, t1, tO, tO3]
      push_cast
      ring
    rw [h2, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re, Complex.one_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, tO2]
    linear_combination 6 * c ^ 4 * (r * σ + η) * hrσ
  have hc0 : 0 < c := inv_pos.2 (Real.sqrt_pos.2 hpos)
  have hm4 : r ^ 4 * (t (O * (O * (O * O)))).re ≤ η ^ 2 := by
    have h2 : r * ‖O‖ ≤ 1 := by
      rw [hr, div_mul_eq_mul_div, div_le_one hσ]
      exact hηO
    have hr0 : 0 ≤ r := (div_pos hη hσ).le
    have h3' : (r * ‖O‖) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hr0 (norm_nonneg _)) h2
    calc r ^ 4 * (t (O * (O * (O * O)))).re ≤ r ^ 4 * (‖O‖ ^ 2 * σ ^ 2) :=
          mul_le_mul_of_nonneg_left tO4 (by positivity)
      _ = (r * ‖O‖) ^ 2 * (r * σ) ^ 2 := by ring
      _ ≤ 1 * (r * σ) ^ 2 := mul_le_mul_of_nonneg_right h3' (sq_nonneg _)
      _ = η ^ 2 := by rw [hrσ, one_mul]
  have hent : (t (D * (D * D) * D)).re - 1 ≤ 5 * η ^ 2 := by
    rw [hfour]
    have hc1 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg η, sq_nonneg c]
    have hc4 : c ^ 4 * (1 + η ^ 2) = c ^ 2 := by linear_combination c ^ 2 * hcc
    have hc40 : 0 ≤ c ^ 4 := by positivity
    have h5 := mul_le_mul_of_nonneg_left hm4 hc40
    have h6 : c ^ 4 * (1 + 7 * η ^ 2) - 1 ≤ 5 * η ^ 2 := by
      have h7 : c ^ 4 * (1 + 7 * η ^ 2) = c ^ 2 + 6 * (c ^ 4 * η ^ 2) := by
        linear_combination hc4
      have h8 : c ^ 2 = 1 - c ^ 2 * η ^ 2 := by linear_combination hcc
      have h9 : c ^ 4 * η ^ 2 ≤ c ^ 2 * η ^ 2 := by
        have : c ^ 4 ≤ c ^ 2 := by nlinarith [sq_nonneg c]
        exact mul_le_mul_of_nonneg_right this (sq_nonneg η)
      have h10 : c ^ 2 * η ^ 2 ≤ η ^ 2 := mul_le_of_le_one_left (sq_nonneg η) hc1
      linarith
    linarith
  have hdc0 := thermal_double_comm_nonneg hH hO hT
  have hc1 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg η, sq_nonneg c]
  have hr2 : r ^ 2 / 2 = η ^ 2 / (2 * σ ^ 2) := by
    rw [hr]
    field_simp
  have hA : c ^ 2 * (r ^ 2 / 2 * (thermal T H (O * (H * O - O * H) - (H * O - O * H) * O)).re) ≤
      η ^ 2 / (2 * σ ^ 2) * (thermal T H (O * (H * O - O * H) - (H * O - O * H) * O)).re := by
    rw [← hr2]
    exact mul_le_of_le_one_left (mul_nonneg (by positivity) hdc0) hc1
  have hB := mul_le_mul_of_nonneg_left hent hT
  rw [← ht] at hraw
  rw [hdc] at hraw
  rw [← meanLin_apply T H (D * X * D), ← ht]
  linarith

end MeissnerFlux
