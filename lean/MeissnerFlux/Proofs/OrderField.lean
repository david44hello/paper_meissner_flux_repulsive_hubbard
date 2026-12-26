-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SpectralAux

/-!
# From long-range order to an order parameter in a small field (Proposition 9.1, finite matrices)
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Proposition 9.1 on a finite system, `T > 0`.** `V` is a unitary symmetry of `H` that changes
the sign of the observable `O`, `σ² = ⟨O²⟩` is the long-range order without a field, and the double
commutator is of the order `1/N`. Then in the field `h` the mean value of `O` is at least `σ` up to
errors of the order `1/N`. -/
theorem order_in_field_pos {H O V : Matrix n n ℂ} (hH : H.IsHermitian) (hO : O.IsHermitian)
    (hV : Vᴴ * V = 1) (hVH : V * H * Vᴴ = H) (hVO : V * O * Vᴴ = -O) {T h N σ K : ℝ}
    (hT : 0 < T) (hh : 0 < h) (hN : 0 < N) (hσ : 0 < σ)
    (hσO : σ ^ 2 = (gibbs (1 / T) H (O * O)).re) (hOK : ‖O‖ ≤ K)
    (hcomm : ‖O * (H * O - O * H) - (H * O - O * H) * O‖ ≤ K / N) :
    σ - K / (8 * σ * T * N) - T * Real.log ((1 + K / σ) ^ 2 / 2) / (h * N) ≤
      (gibbs (1 / T) (H - ((h * N : ℝ) : ℂ) • O) O).re := by
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  obtain ⟨U, e, hU, hU', hHe, -, hcfc⟩ := exists_sd hH
  have hHh : (H - ((h * N : ℝ) : ℂ) • O).IsHermitian := by
    refine hH.sub ?_
    change (((h * N : ℝ) : ℂ) • O)ᴴ = _
    rw [Matrix.conjTranspose_smul, hO.eq, RCLike.star_def, Complex.conj_ofReal]
  obtain ⟨W', g, hW₁, hW₁', hHg, -, -⟩ := exists_sd hHh
  set β : ℝ := 1 / T with hβ
  have hβpos : 0 < β := by positivity
  set a : n → ℝ := fun j => -β * e j with ha
  set Z : ℝ := ∑ j, Real.exp (a j) with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun l _ => Real.exp_pos _) Finset.univ_nonempty
  set R : Matrix n n ℂ := sd U (fun j => Real.exp (a j / 2)) with hR
  have hRh : Rᴴ = R := sd_isHermitian _ _
  have hRR : R * R = sd U (fun j => Real.exp (a j)) := by
    rw [hR, sd_mul hU]
    congr 1
    funext j
    rw [← Real.exp_add]
    congr 1
    ring
  have hRV : V * R * Vᴴ = R := by
    have h1 := hcfc fun x => Real.exp (-β * x / 2)
    have h2 : cfc (fun x => Real.exp (-β * x / 2)) H = R := h1
    rw [← h2]
    exact conj_cfc hV hVH _
  -- the traces with an odd number of factors `O` vanish
  have hodd1 : (R * R * O).trace = 0 := by
    refine trace_eq_zero_of_odd hV ?_
    rw [conj_mul hV, conj_mul hV, hRV, hVO, Matrix.mul_neg]
  have hodd3 : (R * O * O * R * O).trace = 0 := by
    refine trace_eq_zero_of_odd hV ?_
    rw [conj_mul hV, conj_mul hV, conj_mul hV, conj_mul hV, hRV, hVO]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  -- the traces with two factors
  set w : n → n → ℝ := fun j l => Complex.normSq ((Uᴴ * O * U) j l) with hw
  have hOO : (O * O * (R * R)).trace = ((σ ^ 2 * Z : ℝ) : ℂ) := by
    have h1 : (O * O * (R * R)).trace = ((∑ j, ∑ l, w j l * (1 * Real.exp (a j)) : ℝ) : ℂ) := by
      rw [hRR, ← trace_four hO U (fun _ => 1), sd_one hU', Matrix.mul_one]
    have h2 : σ ^ 2 = (O * O * (R * R)).trace.re / Z := by
      rw [hσO, hRR]
      conv_lhs => rw [hHe]
      exact gibbs_sd hU e β (O * O)
    rw [h1, Complex.ofReal_re] at h2
    rw [h1, h2, div_mul_cancel₀ _ hZpos.ne']
  have hOOw : ∑ j, ∑ l, w j l * Real.exp (a j) = σ ^ 2 * Z := by
    have h1 : (O * O * (R * R)).trace = ((∑ j, ∑ l, w j l * (1 * Real.exp (a j)) : ℝ) : ℂ) := by
      rw [hRR, ← trace_four hO U (fun _ => 1), sd_one hU', Matrix.mul_one]
    rw [hOO] at h1
    have h2 := Complex.ofReal_injective h1
    simp only [one_mul] at h2
    exact h2.symm
  set S : ℝ := ∑ j, ∑ l, w j l * (Real.exp (a l / 2) * Real.exp (a j / 2)) with hS
  have hOROR : (O * R * O * R).trace = (S : ℂ) := trace_four hO U _ _
  have hD : ∑ j, ∑ l, w j l * (2 * (Real.exp (a j) * (e l - e j))) ≤ K / N * Z := by
    rw [← trace_double_comm hO hU hU', ← hHe]
    refine (re_trace_mul_sd_le hU hU' _ fun j => (Real.exp_pos _).le).trans ?_
    exact mul_le_mul_of_nonneg_right hcomm hZpos.le
  have hSge : σ ^ 2 * Z - β / 8 * (K / N * Z) ≤ S := by
    have h1 : ∑ j, ∑ l, w j l * (Real.exp (a j) - Real.exp (a l / 2) * Real.exp (a j / 2)) ≤
        ∑ j, ∑ l, w j l * (β / 8 * (2 * (Real.exp (a j) * (e l - e j)))) := by
      refine symm_sum_le (fun j l => Complex.normSq_nonneg _) (fun j l => normSq_symm hO U j l) ?_
      intro j l
      have h2 := exp_sub_sq_le (a j / 2) (a l / 2)
      have h3 : ∀ i, Real.exp (a i) = Real.exp (a i / 2) ^ 2 := by
        intro i
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [h3 j, h3 l]
      have h4 : a j / 2 - a l / 2 = β / 2 * (e l - e j) := by
        rw [ha]
        ring
      rw [h4] at h2
      nlinarith
    have h5 : ∑ j, ∑ l, w j l * (Real.exp (a j) - Real.exp (a l / 2) * Real.exp (a j / 2)) =
        σ ^ 2 * Z - S := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hOOw]
    have h6 : ∑ j, ∑ l, w j l * (β / 8 * (2 * (Real.exp (a j) * (e l - e j)))) =
        β / 8 * ∑ j, ∑ l, w j l * (2 * (Real.exp (a j) * (e l - e j))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [h5, h6] at h1
    have h7 := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ β / 8)
    linarith
  -- the trial state
  set t : ℝ := (Real.sqrt (2 * Z))⁻¹ with ht
  have htpos : 0 < t := by positivity
  have htsq : t * t = (2 * Z)⁻¹ := by
    rw [ht, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  set Y : Matrix n n ℂ := (t : ℂ) • (1 + ((σ⁻¹ : ℝ) : ℂ) • O) with hY
  have hYh : Yᴴ = Y := by
    rw [hY, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hO.eq,
      Matrix.conjTranspose_one]
    simp only [RCLike.star_def, Complex.conj_ofReal]
  have hexp : R * Y * Y * R = ((t * t : ℝ) : ℂ) • (R * R + ((2 * σ⁻¹ : ℝ) : ℂ) • (R * O * R) +
      ((σ⁻¹ * σ⁻¹ : ℝ) : ℂ) • (R * O * O * R)) := by
    rw [hY]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      smul_smul, smul_add]
    push_cast
    module
  have hρh : (R * Y * Y * R).IsHermitian := by
    change (R * Y * Y * R)ᴴ = _
    simp only [Matrix.conjTranspose_mul, hRh, hYh, Matrix.mul_assoc]
  obtain ⟨W, q, hW, hW', hρq, -, -⟩ := exists_sd hρh
  have hq1 : ∑ k, q k = 1 := by
    have h1 : (R * Y * Y * R).trace = ((∑ k, q k : ℝ) : ℂ) := by
      rw [hρq, trace_sd hW]
    have h2 : (R * R).trace = (Z : ℂ) := by rw [hRR, trace_sd hU]
    have h3 : (R * O * R).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      exact hodd1
    have h4 : (R * O * O * R).trace = ((σ ^ 2 * Z : ℝ) : ℂ) := by
      rw [← hOO, Matrix.trace_mul_comm, Matrix.trace_mul_comm (O * O)]
      simp only [Matrix.mul_assoc]
    rw [hexp, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, h2, h3, h4, smul_zero, add_zero, smul_eq_mul, smul_eq_mul] at h1
    have h5 : t * t * (Z + σ⁻¹ * σ⁻¹ * (σ ^ 2 * Z)) = ∑ k, q k := by
      exact_mod_cast h1
    rw [← h5, htsq]
    field_simp
    norm_num
  have hρO : (sd W q * O).trace.re = S / (σ * Z) := by
    have h3 : (R * O * R * O).trace = (S : ℂ) := by
      rw [← hOROR, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [← hρq, hexp, Matrix.smul_mul, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, hodd1, hodd3, h3, smul_zero, add_zero, zero_add, smul_eq_mul, smul_eq_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, htsq]
    field_simp
  set c : ℝ := (1 + K / σ) ^ 2 / 2 with hc
  have hK : 0 ≤ K := (norm_nonneg O).trans hOK
  have hcpos : 0 < c := by positivity
  have hYc : ‖Y‖ ^ 2 ≤ c / Z := by
    have h1 : ‖Y‖ ≤ t * (1 + K / σ) := by
      rw [hY, norm_smul, Complex.norm_real, Real.norm_of_nonneg htpos.le]
      refine mul_le_mul_of_nonneg_left ?_ htpos.le
      refine (norm_add_le _ _).trans ?_
      rw [CStarRing.norm_one, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ σ⁻¹), div_eq_inv_mul]
      gcongr
    calc ‖Y‖ ^ 2 ≤ (t * (1 + K / σ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (t * t) * (1 + K / σ) ^ 2 := by ring
      _ = c / Z := by
        rw [htsq, hc]
        field_simp
  obtain ⟨hq, hent⟩ := entropy_le hU hU' hW hW' hYh a (by positivity : 0 < c / Z) hYc hρq hq1
  -- the variational principle in the field, and the convexity
  have hvar := gibbs_variational hW₁ hW₁' hW hW' (fun j => -β * g j) hq hq1
  have hconv := log_partition_sub_le hU hU' hW₁ hW₁' a (fun j => -β * g j)
  have hsa : sd U a = ((-β : ℝ) : ℂ) • H := by
    rw [hHe, sd_smul]
  have hsg : sd W' (fun j => -β * g j) = ((-β : ℝ) : ℂ) • H + ((β * (h * N) : ℝ) : ℂ) • O := by
    rw [← sd_smul, ← hHg, smul_sub, smul_smul]
    push_cast
    module
  have hgoal : (gibbs β (H - ((h * N : ℝ) : ℂ) • O) O).re =
      (O * sd W' (fun j => Real.exp (-β * g j))).trace.re / ∑ j, Real.exp (-β * g j) := by
    conv_lhs => rw [hHg]
    exact gibbs_sd hW₁ g β O
  rw [hsa] at hent
  rw [hsg, Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul (sd W q) _ O,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hρO] at hvar
  rw [hsg, hsa, add_sub_cancel_left, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, mul_div_assoc, ← hgoal, ← hZ] at hconv
  rw [Real.log_div hcpos.ne' hZpos.ne'] at hent
  have hmain : β * (h * N) * (S / (σ * Z)) - Real.log c ≤
      β * (h * N) * (gibbs β (H - ((h * N : ℝ) : ℂ) • O) O).re := by linarith
  have hSdiv : σ - K / (8 * σ * T * N) ≤ S / (σ * Z) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) hSge
    rw [hβ]
    field_simp
  have hx : 0 < β * (h * N) := by positivity
  have hfin : S / (σ * Z) - T * Real.log c / (h * N) ≤
      (gibbs β (H - ((h * N : ℝ) : ℂ) • O) O).re := by
    refine le_of_mul_le_mul_left ?_ hx
    refine le_trans (le_of_eq ?_) hmain
    rw [hβ]
    field_simp
  linarith

/-- **Proposition 9.1 on a finite system, `T = 0`.** -/
theorem order_in_field_ground {H O V : Matrix n n ℂ} (hH : H.IsHermitian) (hO : O.IsHermitian)
    (hV : Vᴴ * V = 1) (hVH : V * H * Vᴴ = H) (hVO : V * O * Vᴴ = -O) {h N σ K : ℝ}
    (hh : 0 < h) (hN : 0 < N) (hσ : 0 < σ) (hσO : σ ^ 2 = (thermal 0 H (O * O)).re)
    (hcomm : ‖O * (H * O - O * H) - (H * O - O * H) * O‖ ≤ K / N) :
    σ - K / (4 * h * σ ^ 2 * N ^ 2) ≤ (thermal 0 (H - ((h * N : ℝ) : ℂ) • O) O).re := by
  obtain ⟨U, e, p, E, hU, hU', hHe, hPp, hp, hd, hE, hEp, hpp, hth⟩ := exists_ground hH
  have hHh : (H - ((h * N : ℝ) : ℂ) • O).IsHermitian := by
    refine hH.sub ?_
    change (((h * N : ℝ) : ℂ) • O)ᴴ = _
    rw [Matrix.conjTranspose_smul, hO.eq, RCLike.star_def, Complex.conj_ofReal]
  obtain ⟨W, g, r, G, hW, hW', hHg, -, -, hd', hG, hGr, hrr, hth'⟩ := exists_ground hHh
  set P := sd U p with hP
  set d := ∑ j, p j with hdd
  have hPh : Pᴴ = P := sd_isHermitian _ _
  have hPP : P * P = P := by
    rw [hP, sd_mul hU]
    simp only [hpp]
  have hHP : H * P = (E : ℂ) • P := by
    rw [hP, sd_smul]
    conv_lhs => rw [hHe]
    rw [sd_mul hU]
    simp only [hEp]
  have hPH : P * H = (E : ℂ) • P := by
    rw [hP, sd_smul]
    conv_lhs => rw [hHe]
    rw [sd_mul hU]
    simp only [mul_comm (p _), hEp]
  have hPV : V * P * Vᴴ = P := by
    rw [← hPp]
    exact conj_cfc hV hVH _
  have hodd1 : (P * O).trace = 0 := by
    refine trace_eq_zero_of_odd hV ?_
    rw [conj_mul hV, hPV, hVO, Matrix.mul_neg]
  have hodd3 : (O * P * O * O).trace = 0 := by
    refine trace_eq_zero_of_odd hV ?_
    rw [conj_mul hV, conj_mul hV, conj_mul hV, hPV, hVO]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have htP : P.trace.re = d := by rw [hP, trace_sd hU, Complex.ofReal_re]
  have hOO : (O * O * P).trace.re = σ ^ 2 * d := by
    rw [hσO, hth, div_mul_cancel₀ _ hd.ne']
  set w : n → n → ℝ := fun j l => Complex.normSq ((Uᴴ * O * U) j l) with hw
  -- the energy of the trial state
  have hOHO : (O * H * O * P).trace.re ≤ E * (σ ^ 2 * d) + K / N * d / 2 := by
    have h1 : ∑ j, ∑ l, w j l * (2 * (p j * (e l - e j))) ≤ K / N * d := by
      rw [← trace_double_comm hO hU hU', ← hHe]
      refine (re_trace_mul_sd_le hU hU' _ hp).trans ?_
      exact mul_le_mul_of_nonneg_right hcomm hd.le
    have h2 : (O * H * O * P).trace.re = ∑ j, ∑ l, w j l * (e l * p j) := by
      conv_lhs => rw [hHe]
      rw [hP, trace_four hO, Complex.ofReal_re]
    have h3 : (O * O * P).trace.re = ∑ j, ∑ l, w j l * (1 * p j) := by
      rw [hP, ← Complex.ofReal_re (∑ j, ∑ l, w j l * (1 * p j)),
        ← trace_four hO U (fun _ => 1), sd_one hU', Matrix.mul_one]
    have h4 : ∑ j, ∑ l, w j l * (2 * (p j * (e l - e j))) =
        2 * (O * H * O * P).trace.re - 2 * E * (O * O * P).trace.re := by
      rw [h2, h3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      linear_combination (-2 * w j l) * hEp j
    rw [h4, hOO] at h1
    linarith
  set Y : Matrix n n ℂ := 1 + ((σ⁻¹ : ℝ) : ℂ) • O with hY
  have hYh : Yᴴ = Y := by
    rw [hY, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hO.eq, Matrix.conjTranspose_one]
    simp only [RCLike.star_def, Complex.conj_ofReal]
  have hMM : (Y * P) * (Y * P)ᴴ = P + ((σ⁻¹ : ℝ) : ℂ) • (O * P) + ((σ⁻¹ : ℝ) : ℂ) • (P * O) +
      ((σ⁻¹ * σ⁻¹ : ℝ) : ℂ) • (O * P * O) := by
    have h1 : (Y * P) * (Y * P)ᴴ = Y * P * Y := by
      rw [Matrix.conjTranspose_mul, hPh, hYh, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPP,
        ← Matrix.mul_assoc]
    rw [h1, hY]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.one_mul, smul_smul, smul_add]
    push_cast
    module
  have hodd1' : (O * P).trace = 0 := by rw [Matrix.trace_mul_comm, hodd1]
  have hOPO : (O * P * O).trace.re = σ ^ 2 * d := by
    rw [← hOO, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hPOO : (P * O * O).trace.re = σ ^ 2 * d := by
    rw [← hOO, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hnormM : ((Y * P) * (Y * P)ᴴ).trace.re = 2 * d := by
    rw [hMM]
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul, hodd1, hodd1', hOPO, htP, Complex.zero_re]
    field_simp
    ring
  have hOM : ((Y * P) * (Y * P)ᴴ * O).trace.re = 2 * σ * d := by
    rw [hMM]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul, hodd1, hodd3, hOPO, hPOO, Complex.zero_re]
    field_simp
    ring
  have hHM : ((Y * P) * (Y * P)ᴴ * H).trace.re =
      E * d + σ⁻¹ * σ⁻¹ * (O * H * O * P).trace.re := by
    have h1 : (O * P * H).trace = 0 := by
      rw [Matrix.mul_assoc, hPH, Matrix.mul_smul, Matrix.trace_smul, hodd1', smul_zero]
    have h2 : (P * O * H).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hHP, Matrix.smul_mul, Matrix.trace_smul,
        hodd1, smul_zero]
    have h3 : (O * P * O * H).trace = (O * H * O * P).trace := by
      rw [Matrix.mul_assoc (O * P), Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hMM]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul, h1, h2, h3, hPH, htP, Complex.zero_re]
    ring
  have hup := ground_le hW' hG (Y * P)
  rw [← hHg, hnormM, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, hOM, hHM] at hup
  have hGle : G ≤ E + K / (4 * σ ^ 2 * N) - h * N * σ := by
    have h1 : σ⁻¹ * σ⁻¹ * (O * H * O * P).trace.re ≤
        σ⁻¹ * σ⁻¹ * (E * (σ ^ 2 * d) + K / N * d / 2) :=
      mul_le_mul_of_nonneg_left hOHO (by positivity)
    have h2 : E * d + σ⁻¹ * σ⁻¹ * (E * (σ ^ 2 * d) + K / N * d / 2) - h * N * (2 * σ * d) =
        (E + K / (4 * σ ^ 2 * N) - h * N * σ) * (2 * d) := by
      field_simp
      ring
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * d)
    linarith
  -- the ground states in the field
  set Q := sd W r with hQ
  set d' := ∑ j, r j with hdd'
  have hQQ : Q * Qᴴ = Q := by
    rw [hQ, sd_isHermitian, sd_mul hW]
    simp only [hrr]
  have htQ : Q.trace.re = d' := by rw [hQ, trace_sd hW, Complex.ofReal_re]
  have hlow := ground_le hU' hE Q
  rw [← hHe, hQQ, htQ] at hlow
  have hQG : (Q * (H - ((h * N : ℝ) : ℂ) • O)).trace.re = G * d' := by
    rw [hHg, hQ, sd_mul hW, trace_sd hW, Complex.ofReal_re, hdd', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, hGr]
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Complex.sub_re, Complex.re_ofReal_mul, Matrix.trace_mul_comm Q O] at hQG
  rw [hth', le_div_iff₀ hd']
  have hx : 0 < h * N := by positivity
  refine le_of_mul_le_mul_left ?_ hx
  have h1 := mul_le_mul_of_nonneg_right hGle hd'.le
  have h2 : h * N * ((σ - K / (4 * h * σ ^ 2 * N ^ 2)) * d') =
      (h * N * σ - K / (4 * σ ^ 2 * N)) * d' := by
    field_simp
  rw [h2]
  linarith

end MeissnerFlux
