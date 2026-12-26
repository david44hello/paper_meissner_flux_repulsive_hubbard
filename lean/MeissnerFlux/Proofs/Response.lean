-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Chess

/-!
# The response at transverse wave vectors: proof of Theorem 1.1
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix ContDiff

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

section Smooth

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem contDiff_exp_matrix {n : Type*} [Fintype n] [DecidableEq n] :
    ContDiff ℝ ω (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) :=
  contDiff_iff_contDiffAt.2 fun X => (NormedSpace.exp_analytic (𝕂 := ℝ) X).contDiffAt

theorem contDiff_trace_exp {n : Type*} [Fintype n] [DecidableEq n] {X : ℝ → Matrix n n ℂ}
    (hX : ContDiff ℝ ω X) : ContDiff ℝ ω fun ε => (NormedSpace.exp (X ε)).trace.re := by
  have h1 : ContDiff ℝ ω fun ε => NormedSpace.exp (X ε) := contDiff_exp_matrix.comp hX
  let ℓ : Matrix n n ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun Y => Y.trace.re
      map_add' := fun Y Z => by simp
      map_smul' := fun r Y => by simp }
  exact (LinearMap.toContinuousLinearMap ℓ).contDiff.comp h1

theorem contDiff_hop (S : CellData C) (x : Torus d L) (l : Fin d) (v : ℝ) :
    ContDiff ℝ ω fun ε : ℝ => hop S x l (ε * v) := by
  have he : ∀ z : ℂ, ContDiff ℝ ω fun ε : ℝ => Complex.exp (z * ((ε * v : ℝ) : ℂ)) := by
    intro z
    refine ContDiff.cexp (contDiff_const.mul ?_)
    exact Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)
  unfold hop
  refine ContDiff.const_smul _ (ContDiff.sum fun i _ => ContDiff.const_smul _
    (ContDiff.sum fun σ _ => ContDiff.add ((he Complex.I).smul contDiff_const) ?_))
  have h2 := he (-Complex.I)
  simp only [neg_mul] at h2
  exact h2.smul contDiff_const

theorem contDiff_hamiltonian (S : CellData C) (t' h : ℝ) (A : Torus d L → ℝ) :
    ContDiff ℝ ω fun ε : ℝ => hamiltonian S t' h fun x => ε * A x := by
  unfold hamiltonian
  refine ContDiff.sub (ContDiff.add (ContDiff.add contDiff_const ?_) contDiff_const)
    contDiff_const
  exact ContDiff.const_smul _ (ContDiff.sum fun x _ => contDiff_hop S x 0 (A x))

theorem contDiff_partition (S : CellData C) (β t' h : ℝ) (A : Torus d L → ℝ) :
    ContDiff ℝ ω fun ε : ℝ => partition S β t' h fun x => ε * A x := by
  unfold partition
  exact contDiff_trace_exp ((contDiff_hamiltonian S t' h A).const_smul _)

end Smooth

/-- The free energy is an analytic function of the strength of the potential, so the second
derivatives in the definition of the response exist. -/
theorem contDiff_freeEnergy (S : CellData C) (β t' h : ℝ) (A : Torus d L → ℝ) :
    ContDiff ℝ ω fun ε : ℝ => freeEnergy S β t' h fun x => ε * A x := by
  unfold freeEnergy
  exact contDiff_const.mul ((contDiff_partition S β t' h A).log
    fun ε => (partition_pos S β t' h _).ne')

/-- At a minimum the second derivative is not negative. -/
theorem iteratedDeriv_two_nonneg {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (h0 : f 0 = 0)
    (hmin : ∀ ε, 0 ≤ f ε) : 0 ≤ iteratedDeriv 2 f 0 := by
  have h2 : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2]
  by_contra hneg
  push Not at hneg
  have hmin0 : IsLocalMin f 0 := Filter.Eventually.of_forall fun ε => by rw [h0]; exact hmin ε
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
    filter_upwards [hmax] with ε hε
    have h1 : f ε + c * ε ^ 2 ≤ f 0 + c * 0 ^ 2 := hε
    rw [h0] at h1
    have h3 : c * ε ^ 2 ≤ 0 := by nlinarith [hmin ε]
    have h4 : ε ^ 2 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_pos hcpos hcon]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 (sq_nonneg ε))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have := hball (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  linarith

theorem wave_zero (x : Torus d L) : wave 0 x = 1 := by simp [wave]

theorem wave_at_zero (k : Torus d L) : wave k 0 = 1 := by simp [wave]

/-- A transverse wave does not depend on `x_1`. -/
theorem wave_add_unitVec {k : Torus d L} (hk : k 0 = 0) (x : Torus d L) :
    wave k (x + unitVec 0) = wave k x := by
  unfold wave
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l = 0
  · subst hl
    simp [hk]
  · simp [unitVec, hl]

/-- **Theorem 1.1.** The transverse response is at least the stiffness, and the stiffness is not
negative. -/
theorem transverse_response (S : CellData C) (hL4 : 4 ≤ L) (hL : Even L) {β t' h : ℝ}
    (hβ : 0 < β) (k : Torus d L) (hk : k 0 = 0) :
    stiffness S d L β t' h ≤ response S β t' h k ∧ 0 ≤ stiffness S d L β t' h := by
  classical
  let Fu : ℝ → ℝ := fun v => freeEnergy S β t' h fun _ : Torus d L => v
  have hFu : ContDiff ℝ ω Fu := by
    have := contDiff_freeEnergy S β t' h (fun _ : Torus d L => (1 : ℝ))
    simpa using this
  have hFuA : ∀ v : ℝ, ContDiff ℝ ω fun ε : ℝ => Fu (ε * v) := fun v =>
    hFu.comp (contDiff_id.mul contDiff_const)
  set N : ℝ := (Fintype.card (Torus d L) : ℝ) with hN
  have hNpos : 0 < N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  have hstiff : stiffness S d L β t' h = N⁻¹ * iteratedDeriv 2 Fu 0 := by
    unfold stiffness response
    simp only [wave_zero, one_pow, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have hFu0 : ∀ v, Fu 0 ≤ Fu v := by
    intro v
    have h1 := partitionGen_le_zero S hL hL4 β t' h (firstDir fun _ : Torus d L => v)
    have h0 : (0 : Bond d L → ℝ) = firstDir fun _ : Torus d L => (0 : ℝ) := by
      funext b
      simp [firstDir]
    rw [h0, ← partition_eq, ← partition_eq] at h1
    have h2 := Real.log_le_log (partition_pos S β t' h _) h1
    have hb : 0 < 1 / β := by positivity
    simp only [Fu, freeEnergy]
    nlinarith [mul_le_mul_of_nonneg_left h2 hb.le]
  constructor
  · set D : ℝ := iteratedDeriv 2 (fun ε : ℝ => freeEnergy S β t' h fun x => ε * wave k x) 0
      with hD
    have hsum : 0 < ∑ x : Torus d L, wave k x ^ 2 :=
      Finset.sum_pos' (fun x _ => sq_nonneg _)
        ⟨0, Finset.mem_univ _, by rw [wave_at_zero]; norm_num⟩
    let f : ℝ → ℝ := fun ε => (freeEnergy S β t' h fun x => ε * wave k x) -
      N⁻¹ * ∑ x, Fu (ε * wave k x)
    have hsumC : ContDiff ℝ ω fun ε : ℝ => ∑ x, Fu (ε * wave k x) :=
      ContDiff.sum fun x _ => hFuA _
    have hf : ContDiff ℝ ω f :=
      (contDiff_freeEnergy S β t' h (wave k)).sub (contDiff_const.mul hsumC)
    have hf0 : f 0 = 0 := by
      simp only [f, zero_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← hN, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
      exact sub_self _
    have hfpos : ∀ ε, 0 ≤ f ε := by
      intro ε
      have := chessboard S hL hL4 hβ t' h (fun x => ε * wave k x)
        fun x => by rw [wave_add_unitVec hk]
      simp only [f, Fu]
      linarith
    have key := iteratedDeriv_two_nonneg (hf.of_le le_top) hf0 hfpos
    have hx : ∀ x : Torus d L, iteratedDeriv 2 (fun ε : ℝ => Fu (ε * wave k x)) 0 =
        wave k x ^ 2 * iteratedDeriv 2 Fu 0 := by
      intro x
      have h1 := iteratedDeriv_comp_const_mul (n := 2) (hFu.of_le le_top) (wave k x)
      have h2 : (fun ε : ℝ => Fu (ε * wave k x)) = fun ε => Fu (wave k x * ε) := by
        funext ε
        rw [mul_comm]
      rw [h2, h1]
      simp
    have hval : iteratedDeriv 2 f 0 =
        D - N⁻¹ * ((∑ x : Torus d L, wave k x ^ 2) * iteratedDeriv 2 Fu 0) := by
      have h1 : iteratedDeriv 2 f 0 = D -
          iteratedDeriv 2 (fun ε : ℝ => N⁻¹ * ∑ x, Fu (ε * wave k x)) 0 :=
        iteratedDeriv_sub ((contDiff_freeEnergy S β t' h (wave k)).of_le le_top).contDiffAt
          ((contDiff_const.mul hsumC).of_le le_top).contDiffAt
      have h2 : iteratedDeriv 2 (fun ε : ℝ => N⁻¹ * ∑ x, Fu (ε * wave k x)) 0 =
          N⁻¹ * iteratedDeriv 2 (fun ε : ℝ => ∑ x, Fu (ε * wave k x)) 0 :=
        iteratedDeriv_const_mul N⁻¹ (hsumC.of_le le_top).contDiffAt
      have h3 : iteratedDeriv 2 (fun ε : ℝ => ∑ x, Fu (ε * wave k x)) 0 =
          ∑ x, iteratedDeriv 2 (fun ε : ℝ => Fu (ε * wave k x)) 0 := by
        have := iteratedDeriv_sum (n := 2) (x := (0 : ℝ)) (I := (Finset.univ : Finset (Torus d L)))
          (f := fun x ε => Fu (ε * wave k x))
          fun x _ => ((hFuA (wave k x)).of_le le_top).contDiffAt
        rw [← this]
        congr 1
        funext ε
        rw [Finset.sum_apply]
      rw [h1, h2, h3, Finset.sum_congr rfl fun x _ => hx x, ← Finset.sum_mul]
    rw [hval] at key
    have hresp : response S β t' h k = (∑ x : Torus d L, wave k x ^ 2)⁻¹ * D := rfl
    rw [hstiff, hresp, le_inv_mul_iff₀ hsum]
    linarith
  · rw [hstiff]
    refine mul_nonneg (inv_nonneg.2 hNpos.le) ?_
    have h1 : ContDiff ℝ 2 fun v => Fu v - Fu 0 := (hFu.of_le le_top).sub contDiff_const
    have h2 := iteratedDeriv_two_nonneg h1 (sub_self _) fun v => sub_nonneg.2 (hFu0 v)
    have h3 : iteratedDeriv 2 (fun v => Fu v - Fu 0) 0 = iteratedDeriv 2 Fu 0 := by
      have h4 : ∀ f : ℝ → ℝ, iteratedDeriv 2 f = iteratedDeriv 1 (deriv f) :=
        fun f => iteratedDeriv_succ'
      have h5 : deriv (fun v => Fu v - Fu 0) = deriv Fu := funext fun v => deriv_sub_const _
      rw [h4, h4 Fu, h5]
    rwa [h3] at h2

end MeissnerFlux
