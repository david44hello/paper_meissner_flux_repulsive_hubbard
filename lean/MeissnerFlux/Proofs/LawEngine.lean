-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Engine
import all MeissnerFlux.Proofs.Engine

/-!
# The law of the net number of hops through a cut

The expansion of `Engine.lean` with the same operator on both halves and with phases `θ n_r`,
`n_r ∈ ℤ`. The trace is the characteristic function of a positive measure on the integers.
-/

@[expose] public section

namespace MeissnerFlux.Law

open scoped Matrix

/-- One term `e^{iθn} p (A · mirror A)`, where `n` is the net number of hops with a phase. -/
private structure LawTerm {M : Type*} [Fintype M] [LinearOrder M] (S : Set M) where
  hops : ℕ
  charge : ℤ
  weight : ℝ
  left : Op M
  weight_nonneg : 0 ≤ weight
  left_mem : left ∈ modeAlg S
  left_graded : IsGraded hops left

/-- The phase `e^{iθn}`. -/
private noncomputable def chargePhase (θ : ℝ) (n : ℤ) : ℂ := Complex.exp (Complex.I * (θ * n : ℝ))

private theorem chargePhase_zero (θ : ℝ) : chargePhase θ 0 = 1 := by simp [chargePhase]

private theorem chargePhase_zero_left (n : ℤ) : chargePhase 0 n = 1 := by simp [chargePhase]

private theorem chargePhase_add (θ : ℝ) (n k : ℤ) :
    chargePhase θ (n + k) = chargePhase θ n * chargePhase θ k := by
  unfold chargePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The operators `T θ` are sums over one family of terms. -/
private def IsLawSum.{v, u} {M : Type u} [Fintype M] [LinearOrder M] (S : Set M) (W : Op M) (w : ℝ)
    (T : ℝ → Op M) : Prop :=
  ∃ (κ : Type v) (_ : Fintype κ) (t : κ → LawTerm S), ∀ θ,
    T θ = ∑ j, (chargePhase θ (t j).charge * (t j).weight * hopFactor w (t j).hops) •
      ((t j).left * mirror W (t j).left)

private theorem IsLawSum.mul.{v, u} {M : Type u} [Fintype M] [LinearOrder M] {S : Set M}
    {W : Op M} {w : ℝ} (hW : Wᴴ * W = 1)
    (hmap : ∀ A ∈ modeAlg S, mirror W A ∈ modeAlg Sᶜ)
    (hpar : mirror W (parity M) = parity M) {T R : ℝ → Op M}
    (hT : IsLawSum.{v} S W w T) (hR : IsLawSum.{v} S W w R) :
    IsLawSum.{v} S W w fun θ => T θ * R θ := by
  obtain ⟨κ, _, t, hT⟩ := hT
  obtain ⟨κ', _, r, hR⟩ := hR
  refine ⟨κ × κ', inferInstance, fun j =>
    { hops := (t j.1).hops + (r j.2).hops
      charge := (t j.1).charge + (r j.2).charge
      weight := (t j.1).weight * (r j.2).weight
      left := (t j.1).left * (r j.2).left
      weight_nonneg := mul_nonneg (t j.1).weight_nonneg (r j.2).weight_nonneg
      left_mem := mul_mem (t j.1).left_mem (r j.2).left_mem
      left_graded := (t j.1).left_graded.mul (r j.2).left_graded }, fun θ => ?_⟩
  simp only [hT, hR]
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [cut_mul_cut hW hmap hpar _ _ _ _ (t i).left_mem (t i).left_graded (r j).left_mem
    (r j).left_graded, chargePhase_add]
  congr 1
  push_cast
  ring

/-- A product `A · mirror A` of even operators without hops. -/
private theorem isLawSum_of_even.{v, u} {M : Type u} [Fintype M] [LinearOrder M] {S : Set M}
    {W : Op M} {w : ℝ} {A : Op M} (hA : A ∈ modeAlg S) (hAe : IsEvenOp A) :
    IsLawSum.{v} S W w fun _ => A * mirror W A :=
  ⟨PUnit, inferInstance, fun _ =>
    { hops := 0, charge := 0, weight := 1, left := A, weight_nonneg := zero_le_one
      left_mem := hA, left_graded := hAe.isGraded }, fun θ => by
    simp [hopFactor, chargePhase_zero]⟩

private theorem IsLawSum.pow.{v, u} {M : Type u} [Fintype M] [LinearOrder M] {S : Set M}
    {W : Op M} {w : ℝ} (hW : Wᴴ * W = 1)
    (hmap : ∀ A ∈ modeAlg S, mirror W A ∈ modeAlg Sᶜ)
    (hpar : mirror W (parity M) = parity M) {T : ℝ → Op M}
    (hT : IsLawSum.{v} S W w T) (k : ℕ) : IsLawSum.{v} S W w fun θ => T θ ^ k := by
  induction k with
  | zero =>
    have h := isLawSum_of_even.{v} (W := W) (w := w) (one_mem (modeAlg S)) isEvenOp_one
    simpa only [pow_zero, mirror_one hW, Matrix.mul_one] using h
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul hW hmap hpar hT

/-- The linear factor of the product formula. -/
private theorem isLawSum_one_add_cutTerm.{v, u} {M : Type u} [Fintype M] [LinearOrder M]
    {S : Set M} {W : Op M} (hW : Wᴴ * W = 1) {ι : Type v} [Fintype ι] (w : ℝ) (O : ι → Op M)
    (hO : ∀ r, O r ∈ modeAlg S) (hOo : ∀ r, IsOddOp (O r)) (n : ι → ℤ) {h : ℝ} (hh : 0 ≤ h) :
    IsLawSum.{v} S W w fun θ => 1 + (h : ℂ) • cutTerm W w O fun r => θ * n r := by
  refine ⟨Option ι, inferInstance, fun j => j.elim
    { hops := 0, charge := 0, weight := 1, left := 1, weight_nonneg := zero_le_one
      left_mem := one_mem _, left_graded := isEvenOp_one.isGraded }
    fun r =>
      { hops := 1, charge := n r, weight := h, left := O r, weight_nonneg := hh
        left_mem := hO r, left_graded := (hOo r).isGraded }, fun θ => ?_⟩
  beta_reduce
  rw [Fintype.sum_option, cutTerm, Finset.smul_sum]
  congr 1
  · simp [hopFactor, mirror_one hW, chargePhase_zero]
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Option.elim_some, smul_smul]
    congr 1
    simp only [hopFactor_one, chargePhase]
    ring

/-! ### The law -/

variable {M : Type*} [Fintype M] [LinearOrder M] {S : Set M} {W : Op M} {w : ℝ}

/-- The trace of a term with an even operator `X` of the left half. -/
private theorem LawTerm.exists_weight (hW : Wᴴ * W = 1)
    (hmap : ∀ A ∈ modeAlg S, mirror W A ∈ modeAlg Sᶜ)
    (hpar : mirror W (parity M) = parity M) (w : ℝ) (t : LawTerm S) {X : Op M}
    (hX : X ∈ modeAlg S) (hXe : IsEvenOp X) :
    ∃ q : ℝ, 0 ≤ q ∧
      t.weight * hopFactor w t.hops * (t.left * mirror W t.left).trace =
        q * (t.left.trace * starRingEnd ℂ t.left.trace) ∧
      t.weight * hopFactor w t.hops * (X * (t.left * mirror W t.left)).trace =
        q * ((X * t.left).trace * starRingEnd ℂ t.left.trace) ∧
      t.weight * hopFactor w t.hops * (X * mirror W X * (t.left * mirror W t.left)).trace =
        q * ((X * t.left).trace * starRingEnd ℂ (X * t.left).trace) := by
  have hXl : X * t.left ∈ modeAlg S := mul_mem hX t.left_mem
  have hXg : IsGraded t.hops (X * t.left) := by
    simpa using hXe.isGraded.mul t.left_graded
  have hcomm : t.left * mirror W X = mirror W X * t.left := by
    have hme : IsGraded 0 (mirror W X) := hXe.isGraded.mirror hW hpar
    have h := mul_comm_of_isGraded t.left_mem (hmap X hX) t.left_graded hme
    simpa using h.symm
  have e1 : X * (t.left * mirror W t.left) = X * t.left * mirror W t.left :=
    (Matrix.mul_assoc _ _ _).symm
  have e2 : X * mirror W X * (t.left * mirror W t.left) =
      X * t.left * mirror W (X * t.left) := by
    calc X * mirror W X * (t.left * mirror W t.left)
        = X * (mirror W X * t.left) * mirror W t.left := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hcomm, mirror_mul hW]; simp only [Matrix.mul_assoc]
  rw [e1, e2, trace_mul_mirror hW hmap t.left_mem t.left_mem,
    trace_mul_mirror hW hmap hXl t.left_mem, trace_mul_mirror hW hmap hXl hXl]
  rcases Nat.even_or_odd t.hops with hn | hn
  · refine ⟨t.weight * w ^ t.hops * ((2 : ℝ) ^ Fintype.card M)⁻¹,
      mul_nonneg (mul_nonneg t.weight_nonneg (hn.pow_nonneg w)) (by positivity), ?_⟩
    rw [hopFactor_of_even w hn]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · refine ⟨0, le_rfl, ?_⟩
    rw [(t.left_graded.isOddOp hn).trace_eq_zero, (hXg.isOddOp hn).trace_eq_zero]
    simp

/-- The traces as sums over the law. -/
private theorem IsLawSum.exists_law.{v, u} {M : Type u} [Fintype M] [LinearOrder M] {S : Set M}
    {W : Op M} {w : ℝ} (hW : Wᴴ * W = 1) (hmap : ∀ A ∈ modeAlg S, mirror W A ∈ modeAlg Sᶜ)
    (hpar : mirror W (parity M) = parity M) {T : ℝ → Op M} (hT : IsLawSum.{v} S W w T) {X : Op M}
    (hX : X ∈ modeAlg S) (hXe : IsEvenOp X) :
    ∃ (κ : Type v) (_ : Fintype κ) (n : κ → ℤ) (q : κ → ℝ) (u v : κ → ℂ), (∀ j, 0 ≤ q j) ∧
      (∀ θ, (T θ).trace = ∑ j, chargePhase θ (n j) * (q j * (u j * starRingEnd ℂ (u j)))) ∧
      (∀ θ, (X * T θ).trace = ∑ j, chargePhase θ (n j) * (q j * (v j * starRingEnd ℂ (u j)))) ∧
      (X * mirror W X * T 0).trace = ∑ j, (q j * (v j * starRingEnd ℂ (v j)) : ℂ) := by
  obtain ⟨κ, _, t, hT⟩ := hT
  choose q hq h1 h2 h3 using fun j => (t j).exists_weight hW hmap hpar w hX hXe
  refine ⟨κ, inferInstance, fun j => (t j).charge, q, fun j => (t j).left.trace,
    fun j => (X * (t j).left).trace, hq, fun θ => ?_, fun θ => ?_, ?_⟩
  · rw [hT, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, ← h1 j]
    ring
  · rw [hT, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← h2 j]
    ring
  · rw [hT, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← h3 j, chargePhase_zero_left]
    ring

private theorem chargePhase_re (θ : ℝ) (n : ℤ) : (chargePhase θ n).re = Real.cos (θ * n) := by
  rw [chargePhase, mul_comm, Complex.exp_ofReal_mul_I_re]

private theorem norm_chargePhase_sub_one_sq (θ : ℝ) (n : ℤ) :
    ‖chargePhase θ n - 1‖ ^ 2 = 2 * (1 - Real.cos (θ * n)) := by
  have him : (chargePhase θ n).im = Real.sin (θ * n) := by
    rw [chargePhase, mul_comm, Complex.exp_ofReal_mul_I_im]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    chargePhase_re, him, Complex.one_re, Complex.one_im]
  linear_combination Real.sin_sq_add_cos_sq (θ * n)

private theorem law_re {κ : Type*} [Fintype κ] (n : κ → ℤ) (q : κ → ℝ) (u : κ → ℂ) (θ : ℝ) :
    (∑ j, chargePhase θ (n j) * (q j * (u j * starRingEnd ℂ (u j)))).re =
      ∑ j, q j * ‖u j‖ ^ 2 * Real.cos (θ * n j) := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.re_mul_ofReal,
    chargePhase_re, mul_comm]

/-- The doubling inequality for a characteristic function. -/
private theorem law_doubling {κ : Type*} [Fintype κ] (n : κ → ℤ) (q : κ → ℝ) (u : κ → ℂ)
    (hq : ∀ j, 0 ≤ q j) (θ : ℝ) :
    (∑ j, chargePhase 0 (n j) * (q j * (u j * starRingEnd ℂ (u j)))).re -
        (∑ j, chargePhase (2 * θ) (n j) * (q j * (u j * starRingEnd ℂ (u j)))).re ≤
      4 * ((∑ j, chargePhase 0 (n j) * (q j * (u j * starRingEnd ℂ (u j)))).re -
        (∑ j, chargePhase θ (n j) * (q j * (u j * starRingEnd ℂ (u j)))).re) := by
  simp only [law_re]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hp : 0 ≤ q j * ‖u j‖ ^ 2 := mul_nonneg (hq j) (sq_nonneg _)
  have h2 : Real.cos (2 * θ * n j) = 2 * Real.cos (θ * n j) ^ 2 - 1 := by
    rw [mul_assoc, Real.cos_two_mul]
  rw [zero_mul, Real.cos_zero, h2]
  nlinarith [mul_nonneg hp (sq_nonneg (1 - Real.cos (θ * n j)))]

/-- The inequality of Cauchy and Schwarz for the change of a mean value with the flux. -/
private theorem law_cauchy {κ : Type*} [Fintype κ] (n : κ → ℤ) (q : κ → ℝ) (u v : κ → ℂ)
    (hq : ∀ j, 0 ≤ q j) (θ : ℝ) :
    ‖∑ j, chargePhase θ (n j) * (q j * (v j * starRingEnd ℂ (u j))) -
        ∑ j, chargePhase 0 (n j) * (q j * (v j * starRingEnd ℂ (u j)))‖ ^ 2 ≤
      (∑ j, (q j * (v j * starRingEnd ℂ (v j)) : ℂ)).re *
        (2 * ((∑ j, chargePhase 0 (n j) * (q j * (u j * starRingEnd ℂ (u j)))).re -
          (∑ j, chargePhase θ (n j) * (q j * (u j * starRingEnd ℂ (u j)))).re)) := by
  have hv : (∑ j, (q j * (v j * starRingEnd ℂ (v j)) : ℂ)).re = ∑ j, q j * ‖v j‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hu : 2 * ((∑ j, chargePhase 0 (n j) * (q j * (u j * starRingEnd ℂ (u j)))).re -
      (∑ j, chargePhase θ (n j) * (q j * (u j * starRingEnd ℂ (u j)))).re) =
      ∑ j, q j * (‖chargePhase θ (n j) - 1‖ ^ 2 * ‖u j‖ ^ 2) := by
    rw [law_re, law_re, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_chargePhase_sub_one_sq, zero_mul, Real.cos_zero]
    ring
  have hle : ‖∑ j, chargePhase θ (n j) * (q j * (v j * starRingEnd ℂ (u j))) -
      ∑ j, chargePhase 0 (n j) * (q j * (v j * starRingEnd ℂ (u j)))‖ ≤
      ∑ j, q j * (‖v j‖ * (‖chargePhase θ (n j) - 1‖ * ‖u j‖)) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [chargePhase_zero_left, ← sub_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj,
      Complex.norm_of_nonneg (hq j)]
    ring
  rw [hv, hu]
  refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ?_
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun j _ => mul_nonneg (hq j) (sq_nonneg _)) (fun j _ => mul_nonneg (hq j) (by positivity))
    fun j _ => le_of_eq (by ring)

/-! ### The limit of the product formula -/

/-- **The law of the hops through a cut.** Let `Y` be an even operator and `O r` odd operators of
the modes in `S`, and let the phases on the cut be `θ n_r` with integers `n_r`. Then the partition
function satisfies the doubling inequality of a characteristic function, and the mean values of
the even operators `X` of the modes in `S` depend on `θ` only as strongly as the partition
function. -/
theorem law_bounds (hW : Wᴴ * W = 1)
    (hmap : ∀ A ∈ modeAlg S, mirror W A ∈ modeAlg Sᶜ)
    (hpar : mirror W (parity M) = parity M) {X Y : Op M} (hX : X ∈ modeAlg S)
    (hXe : IsEvenOp X) (hY : Y ∈ modeAlg S) (hYe : IsEvenOp Y) {ι : Type*} [Fintype ι] (w : ℝ)
    (O : ι → Op M) (hO : ∀ r, O r ∈ modeAlg S) (hOo : ∀ r, IsOddOp (O r)) (n : ι → ℤ)
    {E : ℝ → Op M}
    (hE : ∀ θ, E θ = NormedSpace.exp (Y + mirror W Y + cutTerm W w O fun r => θ * n r)) (θ : ℝ) :
    (E 0).trace.re - (E (2 * θ)).trace.re ≤ 4 * ((E 0).trace.re - (E θ).trace.re) ∧
      ‖(X * E θ).trace - (X * E 0).trace‖ ^ 2 ≤
        (X * mirror W X * E 0).trace.re * (2 * ((E 0).trace.re - (E θ).trace.re)) := by
  let step (k : ℕ) (η : ℝ) : Op M :=
    ((1 + (k : ℂ)⁻¹ • cutTerm W w O fun r => η * n r) *
      (NormedSpace.exp ((k : ℂ)⁻¹ • Y) * NormedSpace.exp ((k : ℂ)⁻¹ • mirror W Y))) ^ k
  have hlim : ∀ (Z : Op M) (η : ℝ), Filter.Tendsto (fun k : ℕ => (Z * step k η).trace)
      Filter.atTop (nhds (Z * E η).trace) := by
    intro Z η
    rw [hE, show Y + mirror W Y + (cutTerm W w O fun r => η * n r) =
      (cutTerm W w O fun r => η * n r) + Y + mirror W Y by abel]
    have hcont : Continuous fun R : Op M => (Z * R).trace :=
      (continuous_const.matrix_mul continuous_id).matrix_trace
    exact (hcont.tendsto _).comp (tendsto_trotter_pow (cutTerm W w O fun r => η * n r) Y
      (mirror W Y))
  have hlim1 : ∀ η : ℝ, Filter.Tendsto (fun k : ℕ => (step k η).trace.re)
      Filter.atTop (nhds (E η).trace.re) := fun η => by
    have h := (Complex.continuous_re.tendsto _).comp (hlim 1 η)
    simpa only [Matrix.one_mul, Function.comp_def] using h
  have hexp : ∀ k : ℕ, NormedSpace.exp ((k : ℂ)⁻¹ • mirror W Y) =
      mirror W (NormedSpace.exp ((k : ℂ)⁻¹ • Y)) := fun k => by
    rw [mirror_exp hW, mirror_smul]
    simp
  have hlaw : ∀ k : ℕ, (step k 0).trace.re - (step k (2 * θ)).trace.re ≤
        4 * ((step k 0).trace.re - (step k θ).trace.re) ∧
      ‖(X * step k θ).trace - (X * step k 0).trace‖ ^ 2 ≤
        (X * mirror W X * step k 0).trace.re *
          (2 * ((step k 0).trace.re - (step k θ).trace.re)) := fun k => by
    have hcut := isLawSum_one_add_cutTerm hW w O hO hOo n (h := (k : ℝ)⁻¹) (by positivity)
    rw [Complex.ofReal_inv, Complex.ofReal_natCast] at hcut
    have hhalf := isLawSum_of_even (W := W) (w := w)
      (exp_mem_modeAlg (Subalgebra.smul_mem _ hY (k : ℂ)⁻¹)) (isEvenOp_exp_smul hYe _)
    simp only [← hexp] at hhalf
    have hsum : IsLawSum S W w (step k) := (hcut.mul hW hmap hpar hhalf).pow hW hmap hpar k
    obtain ⟨κ, _, m, q, u, v, hq, h1, h2, h3⟩ := hsum.exists_law hW hmap hpar hX hXe
    rw [h1, h1, h1, h2, h2, h3]
    exact ⟨law_doubling m q u hq θ, law_cauchy m q u v hq θ⟩
  constructor
  · exact le_of_tendsto_of_tendsto' ((hlim1 0).sub (hlim1 (2 * θ)))
      (((hlim1 0).sub (hlim1 θ)).const_mul 4) fun k => (hlaw k).1
  · exact le_of_tendsto_of_tendsto' (((hlim X θ).sub (hlim X 0)).norm.pow 2)
      (((Complex.continuous_re.tendsto _).comp (hlim (X * mirror W X) 0)).mul
        (((hlim1 0).sub (hlim1 θ)).const_mul 2)) fun k => (hlaw k).2

end MeissnerFlux.Law
