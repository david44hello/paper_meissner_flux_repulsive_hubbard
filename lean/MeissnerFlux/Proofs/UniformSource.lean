-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Sources
public import MeissnerFlux.Proofs.Response

/-!
# Uniform twists and uniform sources

The part of the proofs of Theorem 1.2 (a) and (b) that is the same in both.
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator Topology ContDiff

/-- The second derivative at a local minimum is not negative. -/
theorem iteratedDeriv_two_nonneg_local {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (h0 : f 0 = 0)
    (hmin : ∀ᶠ ε in 𝓝 0, 0 ≤ f ε) : 0 ≤ iteratedDeriv 2 f 0 := by
  have h2 : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2]
  by_contra hneg
  push Not at hneg
  have hmin0 : IsLocalMin f 0 := by
    filter_upwards [hmin] with ε hε
    rw [h0]
    exact hε
  have hd0 : deriv f 0 = 0 := hmin0.deriv_eq_zero
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv f) := by
    have : ContDiff ℝ 1 (deriv f) := by
      have h : ContDiff ℝ (1 + 1) f := by simpa [one_add_one_eq_two] using hf
      exact (contDiff_succ_iff_deriv.1 h).2.2
    exact this.differentiable (by norm_num)
  set c : ℝ := -deriv (deriv f) 0 / 4 with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  let g : ℝ → ℝ := fun ε => f ε + c * ε ^ 2
  have hg' : deriv g = fun ε => deriv f ε + c * (2 * ε) := by
    funext ε
    have h1 : HasDerivAt (fun ε : ℝ => c * ε ^ 2) (c * (2 * ε)) ε := by
      simpa using (hasDerivAt_pow 2 ε).const_mul c
    exact ((hd ε).hasDerivAt.add h1).deriv
  have hg'' : deriv (deriv g) 0 = deriv (deriv f) 0 + 2 * c := by
    rw [hg']
    have h1 : HasDerivAt (fun ε : ℝ => c * (2 * ε)) (c * (2 * 1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul c
    have h3 := ((hd' 0).hasDerivAt.add h1).deriv
    calc deriv (fun ε => deriv f ε + c * (2 * ε)) 0 = deriv (deriv f) 0 + c * (2 * 1) := h3
      _ = _ := by ring
  have hmax : IsLocalMax g 0 := by
    refine isLocalMax_of_deriv_deriv_neg ?_ ?_ ?_
    · rw [hg'', hc]
      linarith
    · rw [hg']
      simp [hd0]
    · exact (hd.continuous.add (continuous_const.mul (continuous_pow 2))).continuousAt
  have hev : ∀ᶠ ε : ℝ in nhds (0 : ℝ), ε = 0 := by
    filter_upwards [hmax, hmin] with ε hε hε'
    have h1 : f ε + c * ε ^ 2 ≤ f 0 + c * 0 ^ 2 := hε
    rw [h0] at h1
    have h3 : c * ε ^ 2 ≤ 0 := by nlinarith
    have h4 : ε ^ 2 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_pos hcpos hcon]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 (sq_nonneg ε))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have := hball (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  linarith

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

theorem card_torus : ((Finset.univ : Finset (Torus d L)).card : ℝ) = (L : ℝ) ^ d := by
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  rfl

theorem hamGen_twist (S : CellData C) (t' h α : ℝ) :
    hamGen S t' h (twist d L α) = hamiltonian S t' h fun _ : Torus d L => α := by
  rw [hamiltonian_eq_hamGen]
  rfl

theorem twist_zero : twist d L 0 = 0 := by
  funext b
  simp [twist]

theorem freeEnergyAt_eq (S : CellData C) {β : ℝ} (hβ : 0 < β) (t' h : ℝ) (A : Torus d L → ℝ) :
    freeEnergyAt (1 / β) (hamiltonian S t' h A) = freeEnergy S β t' h A := by
  have h1 : (1 : ℝ) / β ≠ 0 := by positivity
  have h2 : (-(1 / ((1 / β : ℝ) : ℂ))) = (-β : ℂ) := by
    push_cast
    rw [one_div_one_div]
  rw [freeEnergyAt, if_neg h1, h2]
  rfl

/-- The stiffness is bounded below by the quadratic growth of the free energy of a uniform
twist. -/
theorem stiffness_ge (S : CellData C) {β t' h A : ℝ}
    (hA : ∀ᶠ α in 𝓝 (0 : ℝ), A * α ^ 2 ≤ freeEnergy S β t' h (fun _ : Torus d L => α) -
      freeEnergy S β t' h fun _ : Torus d L => 0) :
    2 * A / (L : ℝ) ^ d ≤ stiffness S d L β t' h := by
  let Fu : ℝ → ℝ := fun v => freeEnergy S β t' h fun _ : Torus d L => v
  have hFu : ContDiff ℝ ω Fu := by
    have := contDiff_freeEnergy S β t' h (fun _ : Torus d L => (1 : ℝ))
    simpa using this
  have hstiff : stiffness S d L β t' h = ((L : ℝ) ^ d)⁻¹ * iteratedDeriv 2 Fu 0 := by
    unfold stiffness response
    simp only [wave_zero, one_pow, mul_one, Finset.sum_const, nsmul_eq_mul]
    rw [card_torus]
  have h1 : ContDiff ℝ 2 fun v => Fu v - Fu 0 - A * v ^ 2 :=
    ((hFu.of_le le_top).sub contDiff_const).sub (contDiff_const.mul (contDiff_id.pow 2))
  have h2 := iteratedDeriv_two_nonneg_local h1 (by simp) (by
    filter_upwards [hA] with α hα
    simp only [Fu]
    linarith)
  have h3 : iteratedDeriv 2 (fun v => Fu v - Fu 0 - A * v ^ 2) 0 = iteratedDeriv 2 Fu 0 - 2 * A := by
    have h4 : ∀ f : ℝ → ℝ, iteratedDeriv 2 f = deriv (deriv f) :=
      fun f => by rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd : Differentiable ℝ Fu := hFu.differentiable (by simp)
    have hd' : Differentiable ℝ (deriv Fu) := by
      have : ContDiff ℝ 1 (deriv Fu) := by
        have h : ContDiff ℝ (1 + 1) Fu := hFu.of_le le_top
        exact (contDiff_succ_iff_deriv.1 h).2.2
      exact this.differentiable (by norm_num)
    have h5 : deriv (fun v => Fu v - Fu 0 - A * v ^ 2) = fun v => deriv Fu v - A * (2 * v) := by
      funext v
      have h6 : HasDerivAt (fun v : ℝ => A * v ^ 2) (A * (2 * v)) v := by
        simpa using (hasDerivAt_pow 2 v).const_mul A
      exact (((hd v).hasDerivAt.sub_const (Fu 0)).sub h6).deriv
    rw [h4, h4, h5]
    have h7 : HasDerivAt (fun v : ℝ => A * (2 * v)) (A * (2 * 1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul A
    calc deriv (fun v => deriv Fu v - A * (2 * v)) 0 = deriv (deriv Fu) 0 - A * (2 * 1) :=
          ((hd' 0).hasDerivAt.sub h7).deriv
      _ = _ := by ring
  rw [h3] at h2
  have hN : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  rw [hstiff, div_le_iff₀ hN]
  field_simp
  linarith

theorem continuous_exp_matrix {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous

/-- Mean values are continuous functions of the twist. -/
theorem continuous_thermal_twist (S : CellData C) (t' h : ℝ) {T : ℝ} (hT : T ≠ 0)
    (X : Op (Mode d L C)) : Continuous fun α : ℝ => thermal T (hamGen S t' h (twist d L α)) X := by
  have hH : Continuous fun α : ℝ => hamGen S t' h (twist d L α) := by
    simp only [hamGen_twist]
    unfold hamiltonian hop
    fun_prop
  have hS : Continuous fun α : ℝ => (-((1 / T : ℝ) : ℂ)) • hamGen S t' h (twist d L α) := by
    have h1 := hH.const_smul (-((1 / T : ℝ) : ℂ))
    exact h1
  have hE : Continuous fun α : ℝ =>
      NormedSpace.exp ((-((1 / T : ℝ) : ℂ)) • hamGen S t' h (twist d L α)) :=
    continuous_exp_matrix.comp hS
  have htr : ∀ α, (NormedSpace.exp ((-((1 / T : ℝ) : ℂ)) • hamGen S t' h (twist d L α))).trace ≠ 0 := by
    intro α h0
    have h1 := trace_exp_pos (IsHermitian.real_smul_complex
      (hamGen_isHermitian S t' h (twist d L α)) (-(1 / T)))
    have h2 : ((-(1 / T) : ℝ) : ℂ) = -((1 / T : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, h0, Complex.zero_re] at h1
    exact lt_irrefl _ h1
  simp only [thermal, if_neg hT, gibbs]
  exact ((continuous_const.mul hE).matrix_trace).div hE.matrix_trace htr

/-- The coefficients of a uniform source with `γ = π/2`. -/
theorem srcCoeff_uniform (α y : ℝ) (r : ZMod L) :
    srcCoeff (Real.pi / 2) α (fun _ => y) r = ((2 * Real.sin α * y : ℝ) : ℂ) := by
  have h1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have h2 : Complex.exp (-(Complex.I * α)) = Complex.cos α - Complex.sin α * Complex.I := by
    rw [show -(Complex.I * α) = (-(α : ℂ)) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]
    ring
  have h3 : Complex.exp (Complex.I * α) = Complex.cos α + Complex.sin α * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
  rw [srcCoeff, h1, h2, h3]
  push_cast
  linear_combination (-2 * (Complex.sin α) * y) * Complex.I_sq

theorem srcOp_uniform (p : Torus d L → Op (Mode d L C)) (r : ℝ) :
    srcOp p Finset.univ (fun _ => (r : ℂ)) = (r : ℂ) • ∑ x, (p x + (p x)ᴴ) := by
  simp only [srcOp, Complex.conj_ofReal, Finset.smul_sum, smul_add]

/-- Windows of nearly the length `s₁` that fill `[0, β]`. -/
theorem exists_window {β s₁ : ℝ} (hs : 0 < s₁) (hβ : 2 * s₁ ≤ β) :
    ∃ n : ℕ, 2 ≤ n ∧ β / n ≤ s₁ ∧ s₁ / 2 ≤ β / n ∧ (n : ℝ) * (β / n) = β := by
  have hβ0 : 0 < β := by linarith
  have h1 : 2 ≤ β / s₁ := (le_div_iff₀ hs).2 hβ
  have h2 : β / s₁ ≤ ⌈β / s₁⌉₊ := Nat.le_ceil _
  have h3 : (⌈β / s₁⌉₊ : ℝ) < β / s₁ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn : (0 : ℝ) < ⌈β / s₁⌉₊ := by linarith
  refine ⟨⌈β / s₁⌉₊, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast h1.trans h2
  · rw [div_le_iff₀ hn]
    rw [div_le_iff₀ hs] at h2
    linarith
  · rw [le_div_iff₀ hn]
    have h4 : (⌈β / s₁⌉₊ : ℝ) ≤ 2 * (β / s₁) := by linarith
    calc s₁ / 2 * ⌈β / s₁⌉₊ ≤ s₁ / 2 * (2 * (β / s₁)) := by gcongr
      _ = β := by field_simp
  · field_simp

theorem pairMinus_add_adjoint (S : CellData C) (x : Torus d L) :
    pairMinus S x + (pairMinus S x)ᴴ = pairField S x := by
  rw [pairField_eq_pairOp, pairMinus, Matrix.conjTranspose_smul, smul_add]
  simp

theorem sum_pairField (S : CellData C) :
    ∑ x : Torus d L, pairField S x = (((L : ℝ) ^ d : ℝ) : ℂ) • meanField S d L := by
  have hN : (((L : ℝ) ^ d : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d).ne'
  rw [meanField, cellCount, smul_smul, mul_inv_cancel₀ hN, one_smul]

theorem meanField_isHermitian (S : CellData C) : (meanField S d L).IsHermitian := by
  have h1 : (∑ x : Torus d L, pairField S x).IsHermitian :=
    isHermitian_finset_sum _ _ fun x _ => pairField_isHermitian S x
  have h2 := IsHermitian.real_smul_complex h1 ((cellCount d L)⁻¹)
  rwa [Complex.ofReal_inv] at h2

/-- The mean pair field is bounded uniformly in the volume. -/
theorem norm_meanField_le (S : CellData C) :
    ‖meanField S d L‖ ≤ ‖cellPair S + (cellPair S)ᴴ‖ := by
  have hN : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  have hx : ∀ x : Torus d L, ‖pairField S x‖ ≤ ‖cellPair S + (cellPair S)ᴴ‖ := by
    intro x
    rw [pairField_eq_cellMap, norm_smul, norm_cellMap]
    rcases Int.units_eq_one_or (eps x) with h | h <;> simp [h]
  rw [meanField, norm_smul, cellCount, norm_inv, Complex.norm_of_nonneg hN.le, inv_mul_le_iff₀ hN]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hx x).trans (le_of_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul, card_torus]

/-- The smeared pair operators are close to `s²` times the pair fields. -/
theorem sum_smeared_close (S : CellData C) {s K : ℝ} (p : Torus d L → Op (Mode d L C))
    (hp : ∀ x, ‖p x - ((s ^ 2 : ℝ) : ℂ) • pairMinus S x‖ ≤ K * s ^ 3) :
    ‖∑ x, (p x + (p x)ᴴ) - ((s ^ 2 * (L : ℝ) ^ d : ℝ) : ℂ) • meanField S d L‖ ≤
      2 * K * s ^ 3 * (L : ℝ) ^ d := by
  have h1 : ∑ x, (p x + (p x)ᴴ) - ((s ^ 2 * (L : ℝ) ^ d : ℝ) : ℂ) • meanField S d L =
      ∑ x, ((p x - ((s ^ 2 : ℝ) : ℂ) • pairMinus S x) +
        (p x - ((s ^ 2 : ℝ) : ℂ) • pairMinus S x)ᴴ) := by
    rw [Complex.ofReal_mul, mul_smul, ← sum_pairField, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← pairMinus_add_adjoint, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      RCLike.star_def, Complex.conj_ofReal, smul_add]
    abel
  rw [h1]
  calc _ ≤ ∑ _x : Torus d L, 2 * (K * s ^ 3) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        refine (norm_add_le _ _).trans ?_
        rw [Matrix.l2_opNorm_conjTranspose]
        linarith [hp x]
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, card_torus]
        ring

end MeissnerFlux
