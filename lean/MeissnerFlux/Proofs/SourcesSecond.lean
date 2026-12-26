-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SourcesModel
public import MeissnerFlux.Proofs.Response
public import MeissnerFlux.Proofs.ThermalLimit

/-!
# Domination to second order (Corollaries 3.3 and 3.5 of the paper)

If the trace of `(V A(ε) V)^n`, with a polynomial `A(ε) = 1 + ε P + ε² a₂ + ...`, is at most
`Z e^{n β ε² / 2}` for all real `ε`, then the correlations of `P` at different windows are bounded.
-/

@[expose] public section

namespace MeissnerFlux.Src

open scoped Matrix Matrix.Norms.L2Operator Topology ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `e^{r H}`. -/
noncomputable def ex (H : Matrix n n ℂ) (r : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp (((r : ℝ) : ℂ) • H)

theorem ex_mul (H : Matrix n n ℂ) (a b : ℝ) : ex H a * ex H b = ex H (a + b) := by
  unfold ex
  rw [exp_smul_mul_exp_smul]
  push_cast
  rfl

theorem ex_zero (H : Matrix n n ℂ) : ex H 0 = 1 := by simp [ex]

theorem ex_pow (H : Matrix n n ℂ) (a : ℝ) (k : ℕ) : ex H a ^ k = ex H (k * a) := by
  induction k with
  | zero => simp [ex_zero]
  | succ k ih =>
    rw [pow_succ, ih, ex_mul]
    congr 1
    push_cast
    ring

theorem ex_isHermitian {H : Matrix n n ℂ} (hH : H.IsHermitian) (a : ℝ) :
    (ex H a).IsHermitian := (IsHermitian.real_smul_complex hH a).exp

theorem hasDerivAt_matrix_pow {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ} {t : ℝ}
    (h : HasDerivAt A A' t) (k : ℕ) : HasDerivAt (fun r => A r ^ k)
      (∑ i ∈ Finset.range k, A t ^ i * A' * A t ^ (k - 1 - i)) t := by
  induction k with
  | zero => simpa using hasDerivAt_const t (1 : Matrix n n ℂ)
  | succ k ih =>
    have h1 : (fun r => A r ^ (k + 1)) = fun r => A r ^ k * A r := by
      funext r
      exact pow_succ _ _
    rw [h1]
    refine (ih.mul h).congr_deriv ?_
    rw [Finset.sum_range_succ, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have : k + 1 - 1 - i = (k - 1 - i) + 1 := by
        have := Finset.mem_range.1 hi
        omega
      rw [this, pow_succ, mul_assoc]
    · simp

/-- The real part of the trace as a continuous linear map. -/
noncomputable def reTr : Matrix n n ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X.trace.re
      map_add' := fun X Y => by simp
      map_smul' := fun r X => by simp }

theorem reTr_apply (X : Matrix n n ℂ) : reTr X = X.trace.re := rfl

theorem hasDerivAt_reTr_pow {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ} {t : ℝ}
    (h : HasDerivAt A A' t) (k : ℕ) :
    HasDerivAt (fun r => reTr (A r ^ k)) (k * reTr (A t ^ (k - 1) * A')) t := by
  have h1 := reTr.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_matrix_pow h k)
  refine h1.congr_deriv ?_
  rw [map_sum]
  have h2 : ∀ i ∈ Finset.range k, reTr (A t ^ i * A' * A t ^ (k - 1 - i)) =
      reTr (A t ^ (k - 1) * A') := by
    intro i hi
    have h3 := Finset.mem_range.1 hi
    rw [reTr_apply, reTr_apply, Matrix.trace_mul_comm, ← mul_assoc, ← pow_add]
    congr 4
    omega
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- A nonnegative function that vanishes at zero has a nonnegative second derivative there. -/
theorem second_deriv_nonneg {f f' : ℝ → ℝ} {D : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : HasDerivAt f' D 0) (h0 : f 0 = 0) (h : ∀ t, 0 ≤ f t) : 0 ≤ D := by
  by_contra hD
  push Not at hD
  have hmin : IsLocalMin f 0 := Filter.Eventually.of_forall fun t => by
    rw [h0]
    exact h t
  have hz : f' 0 = 0 := hmin.hasDerivAt_eq_zero (hf 0)
  have hslope := hf'.tendsto_slope
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope f' 0 t < 0 := hslope.eventually (gt_mem_nhds hD)
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), f' t < 0 := by
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun t ht => ne_of_gt ht
    filter_upwards [hle hev, self_mem_nhdsWithin] with t ht htpos
    rw [slope_def_field, hz, sub_zero, sub_zero] at ht
    have htpos' : (0 : ℝ) < t := htpos
    exact (div_neg_iff.1 ht).resolve_left (fun h2 => absurd h2.2 htpos'.not_gt) |>.1
  obtain ⟨r, hr, hneg⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : ℝ))).1 hev2
  have hr' : (0 : ℝ) < r := hr
  obtain ⟨u, hu, hu2⟩ := exists_hasDerivAt_eq_slope f f' (show (0 : ℝ) < r / 2 by linarith)
    (fun t _ => (hf t).continuousAt.continuousWithinAt) fun t _ => hf t
  have h1 : f' u < 0 := hneg ⟨hu.1, by linarith [hu.2]⟩
  rw [hu2, h0, sub_zero, sub_zero] at h1
  have h2 := div_nonneg (h (r / 2)) (by linarith : (0 : ℝ) ≤ r / 2)
  linarith

variable [Nonempty n]

/-- Mean values are bounded by the norm. -/
theorem abs_reTr_exp_mul_le {H : Matrix n n ℂ} (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (X : Matrix n n ℂ) : |reTr (ex H (-β) * X)| ≤ ‖X‖ * reTr (ex H (-β)) := by
  have h1 := norm_thermal_le hH X (1 / β)
  have hZ : 0 < reTr (ex H (-β)) := trace_exp_pos (IsHermitian.real_smul_complex hH (-β))
  have h2 : thermal (1 / β) H X = (X * ex H (-β)).trace / (ex H (-β)).trace := by
    unfold thermal gibbs ex
    rw [ite_eq_right (by positivity), one_div_one_div]
    push_cast
    rfl
  rw [h2, norm_div] at h1
  have h3 : reTr (ex H (-β)) ≤ ‖(ex H (-β)).trace‖ := Complex.re_le_norm _
  have h5 : ‖(ex H (-β)).trace‖ = reTr (ex H (-β)) := by
    have h6 : (ex H (-β)).trace = ((reTr (ex H (-β)) : ℝ) : ℂ) := by
      refine (Complex.conj_eq_iff_re.1 ?_).symm
      have h7 := Matrix.trace_conjTranspose (ex H (-β))
      rw [(ex_isHermitian hH (-β)).eq] at h7
      exact h7.symm
    rw [h6, Complex.norm_real, Real.norm_of_nonneg hZ.le]
  rw [h5, div_le_iff₀ hZ, Matrix.trace_mul_comm] at h1
  exact (Complex.abs_re_le_norm _).trans h1

/-- **Corollary 3.5 for real sources.** -/
theorem second_order {H : Matrix n n ℂ} (hH : H.IsHermitian) {s : ℝ} (hs : 0 < s) {N : ℕ}
    (hN : 2 ≤ N) (J : ℕ) (a : ℕ → Matrix n n ℂ) {P : Matrix n n ℂ} (hP : P.IsHermitian)
    (h0 : a 0 = 1) (h1 : a 1 = P) {R : ℝ} (h2 : ‖(2 : ℂ) • a 2 - P * P‖ ≤ R) {β : ℝ}
    (hdom : ∀ ε : ℝ, reTr ((ex H (-(s / 2)) * (∑ k ∈ Finset.range (J + 3), ((ε : ℂ) ^ k) • a k) *
      ex H (-(s / 2))) ^ N) ≤ reTr (ex H (-(N * s))) * Real.exp (N * β * ε ^ 2 / 2)) :
    ∑ m ∈ Finset.Ico 1 N, reTr (ex H (-((N - m) * s)) * P * ex H (-(m * s)) * P) ≤
      reTr (ex H (-(N * s))) * (β + R) := by
  set V := ex H (-(s / 2)) with hV
  set Z := reTr (ex H (-(N * s))) with hZ
  have hN0 : (0 : ℝ) < N := by positivity
  have hZpos : 0 < Z := trace_exp_pos (IsHermitian.real_smul_complex hH (-(N * s)))
  -- the polynomial and its derivatives
  set p : ℝ → Matrix n n ℂ := fun ε => ∑ k ∈ Finset.range (J + 3), (ε ^ k) • a k with hp
  set p' : ℝ → Matrix n n ℂ := fun ε =>
    ∑ k ∈ Finset.range (J + 3), ((k : ℝ) * ε ^ (k - 1)) • a k with hp'
  have hpc : ∀ ε : ℝ, ∑ k ∈ Finset.range (J + 3), ((ε : ℂ) ^ k) • a k = p ε := by
    intro ε
    refine Finset.sum_congr rfl fun k _ => ?_
    ext i j
    simp
  have hpd : ∀ ε, HasDerivAt p (p' ε) ε := fun ε =>
    HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k ε).smul_const (a k)
  have hpd' : HasDerivAt p' ((2 : ℝ) • a 2) 0 := by
    have h3 : HasDerivAt p' (∑ k ∈ Finset.range (J + 3),
        ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (0 : ℝ) ^ (k - 1 - 1))) • a k) 0 :=
      HasDerivAt.fun_sum fun k _ => ((hasDerivAt_pow (k - 1) (0 : ℝ)).const_mul (k : ℝ)).smul_const _
    refine h3.congr_deriv ?_
    rw [Finset.sum_eq_single 2]
    · norm_num
    · intro k _ hk
      rcases Nat.lt_or_ge k 2 with h4 | h4
      · interval_cases k <;> simp
      · have : k - 1 - 1 ≠ 0 := by omega
        simp [this]
    · intro h4
      exact absurd (Finset.mem_range.2 (by omega)) h4
  have hp0 : p 0 = 1 := by
    simp only [hp]
    rw [Finset.sum_eq_single 0]
    · simp [h0]
    · intro k _ hk
      simp [hk]
    · intro h4
      exact absurd (Finset.mem_range.2 (by omega)) h4
  have hp'0 : p' 0 = P := by
    simp only [hp']
    rw [Finset.sum_eq_single 1]
    · simp [h1]
    · intro k _ hk
      rcases Nat.eq_zero_or_pos k with h4 | h4
      · simp [h4]
      · have : k - 1 ≠ 0 := by omega
        simp [this]
    · intro h4
      exact absurd (Finset.mem_range.2 (by omega)) h4
  set A : ℝ → Matrix n n ℂ := fun ε => V * p ε * V with hA
  have hAd : ∀ ε, HasDerivAt A (V * p' ε * V) ε := fun ε =>
    ((hpd ε).const_mul V).mul_const V
  have hA'd : HasDerivAt (fun ε => V * p' ε * V) (V * ((2 : ℝ) • a 2) * V) 0 :=
    (hpd'.const_mul V).mul_const V
  -- the function that is nonnegative
  set f : ℝ → ℝ := fun ε => Z * Real.exp (N * β * ε ^ 2 / 2) - reTr (A ε ^ N) with hf
  set f' : ℝ → ℝ := fun ε => Z * (Real.exp (N * β * ε ^ 2 / 2) * (N * β * ε)) -
    N * reTr (A ε ^ (N - 1) * (V * p' ε * V)) with hf'
  have hfd : ∀ ε, HasDerivAt f (f' ε) ε := by
    intro ε
    have h3 : HasDerivAt (fun ε : ℝ => N * β * ε ^ 2 / 2) (N * β * ε) ε := by
      have h4 := ((hasDerivAt_pow 2 ε).const_mul (N * β)).div_const 2
      refine h4.congr_deriv ?_
      push_cast
      ring
    exact (h3.exp.const_mul Z).sub (hasDerivAt_reTr_pow (hAd ε) N)
  have hVV : V * V = ex H (-s) := by
    rw [hV, ex_mul]
    congr 1
    ring
  have hA0 : A 0 = ex H (-s) := by simp only [hA, hp0, mul_one, hVV]
  set D₂ : ℝ := reTr ((∑ i ∈ Finset.range (N - 1), A 0 ^ i * (V * P * V) *
    A 0 ^ (N - 1 - 1 - i)) * (V * P * V) + A 0 ^ (N - 1) * (V * ((2 : ℝ) • a 2) * V)) with hD₂
  have hf'd : HasDerivAt f' (Z * (N * β) - N * D₂) 0 := by
    have h3 : HasDerivAt (fun ε : ℝ => N * β * ε ^ 2 / 2) (N * β * 0) 0 := by
      have h4 := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (N * β)).div_const 2
      refine h4.congr_deriv ?_
      push_cast
      ring
    have h5 : HasDerivAt (fun ε : ℝ => (N * β) * ε) (N * β) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (N * β)
    have h6 := (h3.exp.mul h5).const_mul Z
    have h7 := reTr.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_matrix_pow (hAd 0) (N - 1)).mul hA'd)
    refine (h6.sub (h7.const_mul (N : ℝ))).congr_deriv ?_
    rw [hD₂, hp'0]
    simp
  have hf0 : f 0 = 0 := by
    simp only [hf, hA0]
    rw [ex_pow, show (N : ℝ) * -s = -(N * s) by ring, ← hZ]
    simp
  have hfnn : ∀ ε, 0 ≤ f ε := by
    intro ε
    have := hdom ε
    rw [hpc] at this
    exact sub_nonneg.2 this
  have key := second_deriv_nonneg hfd hf'd hf0 hfnn
  have hD₂le : D₂ ≤ Z * β := by
    have h3 : (N : ℝ) * D₂ ≤ N * (Z * β) := by linarith
    exact le_of_mul_le_mul_left h3 hN0
  -- the first part of the second derivative
  have hfirst : reTr ((∑ i ∈ Finset.range (N - 1), A 0 ^ i * (V * P * V) *
      A 0 ^ (N - 1 - 1 - i)) * (V * P * V)) =
      ∑ m ∈ Finset.Ico 1 N, reTr (ex H (-((N - m) * s)) * P * ex H (-(m * s)) * P) := by
    rw [Finset.sum_mul, map_sum, hA0]
    refine Finset.sum_bij (fun i _ => N - 1 - i) (fun i hi => ?_) (fun i hi j hj hij => ?_)
      (fun m hm => ?_) fun i hi => ?_
    · have := Finset.mem_range.1 hi
      exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    · have h4 := Finset.mem_range.1 hi
      have h5 := Finset.mem_range.1 hj
      omega
    · have h4 := Finset.mem_Ico.1 hm
      exact ⟨N - 1 - m, Finset.mem_range.2 (by omega), by omega⟩
    · have h4 := Finset.mem_range.1 hi
      have h5 : ((N - 1 - i : ℕ) : ℝ) = N - 1 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        simp
      have h6 : ((N - 1 - 1 - i : ℕ) : ℝ) = N - 2 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [reTr_apply, reTr_apply, ex_pow, ex_pow, h5, h6]
      have h7 : ex H (i * -s) * (V * P * V) * ex H ((N - 2 - i) * -s) * (V * P * V) =
          (ex H (i * -s) * V) * P * (V * ex H ((N - 2 - i) * -s) * V) * P * V := by
        simp only [mul_assoc]
      have e1 : V * (ex H (i * -s) * V) = ex H (-((N - (N - 1 - i)) * s)) := by
        rw [hV, ex_mul, ex_mul]
        congr 1
        ring
      have e2 : V * ex H ((N - 2 - i) * -s) * V = ex H (-((N - 1 - i) * s)) := by
        rw [hV, ex_mul, ex_mul]
        congr 1
        ring
      have e3 : ∀ Y : Matrix n n ℂ, V * ((ex H (i * -s) * V) * P * Y * P) =
          (V * (ex H (i * -s) * V)) * P * Y * P := fun Y => by simp only [mul_assoc]
      rw [h7, Matrix.trace_mul_comm, e3, e1, e2]
  -- the second part
  have hsecond : -(Z * R) ≤ reTr (A 0 ^ (N - 1) * (V * ((2 : ℝ) • a 2) * V)) := by
    have h3 : reTr (A 0 ^ (N - 1) * (V * ((2 : ℝ) • a 2) * V)) =
        reTr (ex H (-(N * s)) * ((2 : ℂ) • a 2)) := by
      rw [hA0, ex_pow, reTr_apply, reTr_apply]
      have h4 : ex H ((N - 1 : ℕ) * -s) * (V * ((2 : ℝ) • a 2) * V) =
          ex H ((N - 1 : ℕ) * -s) * V * ((2 : ℝ) • a 2) * V := by simp only [mul_assoc]
      have e1 : V * (ex H ((N - 1 : ℕ) * -s) * V) = ex H (-(N * s)) := by
        rw [hV, ex_mul, ex_mul]
        congr 1
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have e2 : (2 : ℝ) • a 2 = (2 : ℂ) • a 2 := by
        ext i j
        simp
      rw [h4, Matrix.trace_mul_comm, ← mul_assoc, e1, e2]
    have h5 : ex H (-(N * s)) * ((2 : ℂ) • a 2) = ex H (-(N * s)) * (P * P) +
        ex H (-(N * s)) * ((2 : ℂ) • a 2 - P * P) := by
      rw [← mul_add, add_sub_cancel]
    have h6 : 0 ≤ reTr (ex H (-(N * s)) * (P * P)) := by
      have h7 : ex H (-(N * s)) = ex H (-(N * s / 2)) * ex H (-(N * s / 2)) := by
        rw [ex_mul]
        congr 1
        ring
      have h8 : (ex H (-(N * s)) * (P * P)).trace =
          ((P * ex H (-(N * s / 2)))ᴴ * (P * ex H (-(N * s / 2)))).trace := by
        rw [Matrix.conjTranspose_mul, hP.eq, (ex_isHermitian hH _).eq, h7]
        rw [mul_assoc, Matrix.trace_mul_comm]
        simp only [mul_assoc]
      rw [reTr_apply, h8]
      exact (Complex.nonneg_iff.1 (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    have h9 := abs_reTr_exp_mul_le hH (by positivity : 0 < N * s) ((2 : ℂ) • a 2 - P * P)
    rw [← hZ] at h9
    have h10 := (abs_le.1 h9).1
    have h11 := mul_le_mul_of_nonneg_right h2 hZpos.le
    rw [h3, h5, map_add]
    linarith
  rw [hD₂, map_add, hfirst] at hD₂le
  linarith

end MeissnerFlux.Src
