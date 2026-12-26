-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Defs
public import MeissnerFlux.Proofs.Response
public import MeissnerFlux.Proofs.FieldOrder
public import MeissnerFlux.Proofs.Stiffness
public import MeissnerFlux.Proofs.StiffnessNoField
public import MeissnerFlux.Proofs.Barrier
public import MeissnerFlux.Proofs.LongRange
public import MeissnerFlux.Proofs.FluxPeriod
public import MeissnerFlux.Proofs.CellExists

/-!
# Proof of the theorems on the Hubbard models (Section 9 and Section 10.1)
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator Topology

variable {C : Type} [Fintype C]

private theorem even_evenSize (n : ℕ) : Even (evenSize n) := even_two_mul _

private theorem four_le_evenSize (n : ℕ) : 4 ≤ evenSize n := by unfold evenSize; omega

private theorem le_evenSize (n : ℕ) : n ≤ evenSize n := by unfold evenSize; omega

/-- **Theorem 1.4.** -/
theorem pair_order {S : CellData C} (G : GoodCell S) {d : ℕ} [NeZero d] (hd : d = 2 ∨ d = 3) :
    ∃ c > 0, ∃ t₁ > 0, ∃ ϑ₀ > 0, ∀ t' μ : ℝ, 0 < t' → t' ≤ t₁ →
      |μ + d / 2 * G.K1 * t' ^ 2| ≤ G.ξ₀ d * t' ^ 2 → HasPairOrder d (S.shift μ) 0 t' c ∧
        (d = 3 → ∀ T : ℝ, 0 ≤ T → T ≤ ϑ₀ * t' ^ 2 → HasPairOrder d (S.shift μ) T t' c) := by
  obtain ⟨c, hc, t₁, ht₁, ϑ₀, hϑ, L₀, -, h⟩ := long_range_order G hd
  refine ⟨c, hc, t₁, ht₁, ϑ₀, hϑ, fun t' μ ht ht1 hμ => ?_⟩
  have aux : ∀ T : ℝ, 0 ≤ T → T ≤ ϑ₀ * t' ^ 2 → (d = 2 → T = 0) →
      HasPairOrder d (S.shift μ) T t' c := by
    intro T hT hT1 hT2
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop L₀] with n hn
    exact EReal.coe_le_coe_iff.2 (h (evenSize n) (even_evenSize n) (hn.trans (le_evenSize n))
      (four_le_evenSize n) t' μ T ht ht1 hμ hT hT1 hT2).2
  exact ⟨aux 0 le_rfl (by positivity) fun _ => rfl,
    fun hd3 T hT hT1 => aux T hT hT1 fun hd2 => by omega⟩

/-- The norm of the Hamiltonian of a cell with other energies of the sites. -/
theorem cellNorm_shift_le (S : CellData C) (μ : ℝ) :
    cellNorm (S.shift μ) ≤ cellNorm S + |μ| * ‖cellNum C - (Fintype.card C : ℂ) • 1‖ := by
  have h : (S.shift μ).ham.eval singleCell =
      S.ham.eval singleCell + (-μ : ℂ) • (cellNum C - (Fintype.card C : ℂ) • 1) := by
    change (S.ham + shiftPoly C μ).eval singleCell = _
    rw [cellPoly_eval_add, shiftPoly_eval]
  unfold cellNorm
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]

private theorem abs_mu_le {μ a b t : ℝ} (h : |μ + a * t ^ 2| ≤ b * t ^ 2) :
    |μ| ≤ (|a| + |b|) * t ^ 2 := by
  have h1 : |μ| ≤ |μ + a * t ^ 2| + |a * t ^ 2| := by
    have := abs_sub (μ + a * t ^ 2) (a * t ^ 2)
    rwa [add_sub_cancel_right] at this
  have h2 : |a * t ^ 2| = |a| * t ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
  have h3 : b * t ^ 2 ≤ |b| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self b) (sq_nonneg t)
  linarith

/-- **Theorem 1.3 (a).** -/
theorem meissner_ground {S : CellData C} (G : GoodCell S) {d : ℕ} [NeZero d]
    (hd : d = 2 ∨ d = 3) :
    ∃ c > 0, ∃ t₁ > 0, ∀ t' μ : ℝ, 0 < t' → t' ≤ t₁ →
      |μ + d / 2 * G.K1 * t' ^ 2| ≤ G.ξ₀ d * t' ^ 2 → MeissnerGround d (S.shift μ) t' c := by
  obtain ⟨c₀, hc₀, t₁, ht₁, ϑ₀, hϑ, L₀, -, hLRO⟩ := long_range_order G hd
  set Cν : ℝ := |d / 2 * G.K1| + |G.ξ₀ d| with hCν
  set Q : ℝ := ‖cellNum C - (Fintype.card C : ℂ) • 1‖ with hQ
  obtain ⟨c₁, hc₁, hstiff⟩ := stiffness_of_order (d := d) (by omega) S.kappa S.f
    (cellNorm S + Cν * Q)
  set a := Real.sqrt c₀ with ha
  have hapos : 0 < a := Real.sqrt_pos.2 hc₀
  have hasq : a ^ 2 = c₀ := Real.sq_sqrt hc₀.le
  refine ⟨c₁ * (a / 2) ^ 3, by positivity, min t₁ 1, by positivity, fun t' μ ht ht1 hμ => ?_⟩
  have ht11 : t' ≤ 1 := ht1.trans (min_le_right _ _)
  have ht12 : t' ≤ t₁ := ht1.trans (min_le_left _ _)
  have hR : cellNorm (S.shift μ) ≤ cellNorm S + Cν * Q := by
    have h1 : |μ| ≤ Cν * t' ^ 2 := abs_mu_le hμ
    have h2 : |μ| ≤ Cν := h1.trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ ht.le ht11))
    refine (cellNorm_shift_le S μ).trans ?_
    gcongr
  set S' := S.shift μ with hS'
  set K₀ := commConst S' d t' with hK₀
  have hK₀0 : 0 ≤ K₀ := commConst_nonneg _ _ _
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with h hh
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_ge_atTop (⌈K₀ / (h * c₀ * a)⌉₊ + L₀)] with n hn
  set L := evenSize n with hL
  have hnL : n ≤ L := le_evenSize n
  have hL4 : 4 ≤ L := four_le_evenSize n
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set N : ℝ := (L : ℝ) ^ d with hN
  have hNpos : 0 < N := by positivity
  have hLN : (L : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ N := pow_le_pow_right₀ h1 (Nat.one_le_iff_ne_zero.2 (NeZero.ne d))
  -- the order in the ground state with a field
  have h0 : c₀ ≤ (thermal 0 (hamTwist S' d L t' 0) (meanField S' d L * meanField S' d L)).re :=
    (hLRO L (even_evenSize n) (by omega) (four_le_evenSize n) t' μ 0 ht ht12 hμ le_rfl
      (by positivity) fun _ => rfl).1
  set σ := Real.sqrt (thermal 0 (hamTwist S' d L t' 0) (meanField S' d L * meanField S' d L)).re
    with hσ
  have hσsq : σ ^ 2 = (thermal 0 (hamTwist S' d L t' 0) (meanField S' d L * meanField S' d L)).re :=
    Real.sq_sqrt (hc₀.le.trans h0)
  have haσ : a ≤ σ := Real.sqrt_le_sqrt h0
  have hσpos : 0 < σ := hapos.trans_le haσ
  have hground := order_in_field_ground (hamGen_isHermitian S' t' 0 (twist d L 0))
    (meanField_isHermitian S') (numPhase_unitary conj_I_mul)
    (rot_hamGen conj_I_mul S' t' (twist d L 0)) (rot_meanField S')
    hh.1 hNpos hσpos hσsq (norm_doubleComm_le S' t' (twist d L 0))
  rw [← hamGen_field, hamGen_twist] at hground
  have hsmall : K₀ / (4 * h * σ ^ 2 * N ^ 2) ≤ a / 4 := by
    have h1 : K₀ / (h * c₀ * a) ≤ N := by
      calc K₀ / (h * c₀ * a) ≤ ⌈K₀ / (h * c₀ * a)⌉₊ := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast (by omega : ⌈K₀ / (h * c₀ * a)⌉₊ ≤ n)
        _ ≤ L := by exact_mod_cast hnL
        _ ≤ N := hLN
    have h2 : (1 : ℝ) ≤ N := by
      have : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
      linarith
    have hhpos : 0 < h := hh.1
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)]
    have h3 : c₀ ≤ σ ^ 2 := by rw [hσsq]; exact h0
    calc K₀ ≤ N * (h * c₀ * a) := h1
      _ ≤ N ^ 2 * (h * σ ^ 2 * a) := by
        have h4 : N ≤ N ^ 2 := by nlinarith
        gcongr
      _ = a / 4 * (4 * h * σ ^ 2 * N ^ 2) := by ring
  have hM : a / 2 < (thermal 0 (hamiltonian S' t' h fun _ : Torus d L => 0)
      (meanField S' d L)).re := by linarith
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  have hHh : (hamiltonian S' t' h fun _ : Torus d L => 0).IsHermitian := by
    rw [← hamGen_twist]
    exact hamGen_isHermitian S' t' h _
  have hlim := (Complex.continuous_re.tendsto _).comp
    (tendsto_gibbs_atTop hHh (meanField S' d L))
  filter_upwards [hlim.eventually_const_lt hM, Filter.eventually_ge_atTop 1] with β hβ hβ1
  refine le_iInf fun k => EReal.coe_le_coe_iff.2 ?_
  have h1 := hstiff S' rfl rfl hR L (four_le_evenSize n) (even_evenSize n) β t' h hβ1 ht ht11
    hh.1.le hh.2
  have h2 := (transverse_response S' (four_le_evenSize n) (even_evenSize n) (t' := t') (h := h)
    (by linarith : 0 < β) k.1 k.2).1
  refine le_trans ?_ (h1.trans h2)
  have h3 : a / 2 ≤ |orderParameter S' d L β t' h| := hβ.le.trans (le_abs_self _)
  calc c₁ * (a / 2) ^ 3 * t' ^ 2 = c₁ * t' ^ 2 * (a / 2) ^ 3 := by ring
    _ ≤ _ := by gcongr

/-- **Theorem 1.3 (b).** -/
theorem meissner_thermal {S : CellData C} (G : GoodCell S) :
    ∃ c > 0, ∃ t₁ > 0, ∃ ϑ₀ > 0, ∃ K > 0, ∀ t' μ : ℝ, 0 < t' → t' ≤ t₁ →
      |μ + 3 / 2 * G.K1 * t' ^ 2| ≤ G.ξ₀ 3 * t' ^ 2 → MeissnerThermal (S.shift μ) t' c ϑ₀ K := by
  obtain ⟨c₀, hc₀, t₁, ht₁, ϑ₀, hϑ, L₀, hϑ1, hLRO⟩ := long_range_order G (d := 3) (Or.inr rfl)
  set Cν : ℝ := |3 / 2 * G.K1| + |G.ξ₀ 3| with hCν
  set Q : ℝ := ‖cellNum C - (Fintype.card C : ℂ) • 1‖ with hQ
  obtain ⟨c₁, hc₁, K₁, hK₁, hstiff⟩ := stiffness_no_field (d := 3) (by omega) S.kappa S.f
    (cellNorm S + Cν * Q) (Real.sqrt c₀) (Real.sqrt_pos.2 hc₀)
  refine ⟨c₁, hc₁, min t₁ 1, by positivity, ϑ₀, hϑ, K₁ + L₀, by positivity,
    fun t' μ ht ht1 hμ L _ hL hL4 hKL T hT hT1 k hk => ?_⟩
  have ht11 : t' ≤ 1 := ht1.trans (min_le_right _ _)
  have ht12 : t' ≤ t₁ := ht1.trans (min_le_left _ _)
  have hL₀0 : (0 : ℝ) ≤ L₀ := Nat.cast_nonneg _
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have ht2 : t' ^ 2 ≤ 1 := pow_le_one₀ ht.le ht11
  have hR : cellNorm (S.shift μ) ≤ cellNorm S + Cν * Q := by
    have h1 : |μ| ≤ Cν * t' ^ 2 := abs_mu_le hμ
    have h2 : |μ| ≤ Cν := h1.trans (mul_le_of_le_one_right (by positivity) ht2)
    refine (cellNorm_shift_le S μ).trans ?_
    gcongr
  have hTt : T ≤ t' ^ 2 := hT1.trans (mul_le_of_le_one_left (sq_nonneg _) hϑ1)
  have h0 := (hLRO L hL (by exact_mod_cast (by linarith : (L₀ : ℝ) ≤ L)) hL4 t' μ T ht ht12
    (by exact_mod_cast hμ) hTpos.le hT1 (by omega)).1
  have h1 := hstiff (S.shift μ) rfl rfl hR L hL4 hL (1 / T) t' (by positivity) ht ht11
    (by
      rw [Real.sq_sqrt hc₀.le]
      rw [thermal, if_neg hTpos.ne', ← hamTwist_eq] at h0
      exact h0)
    (by linarith)
    (by
      rw [one_div_one_div]
      refine le_trans ?_ hT
      unfold cellCount
      gcongr
      linarith)
    (by
      rw [one_div_one_div]
      linarith)
    (by
      rw [one_div_one_div, le_div_iff₀ hK₁]
      calc T * K₁ ≤ t' ^ 2 * L := by
            gcongr
            linarith
        _ = t' ^ 2 * (L : ℝ) ^ (3 - 2) := by norm_num)
  exact h1.trans (transverse_response (S.shift μ) hL4 hL (by positivity) k hk).1

/-! ### The flux -/

/-- The distance to the multiples of `π` is attained. -/
theorem exists_distPi (θ : ℝ) : ∃ (k : ℤ) (θ' : ℝ), θ = θ' + k * Real.pi ∧ distPi θ = |θ'| ∧
    |θ'| ≤ Real.pi / 2 := by
  have hπ := Real.pi_pos
  have hscale : ∀ z : ℤ, |θ - z * Real.pi| = |θ / Real.pi - z| * Real.pi := by
    intro z
    rw [← abs_of_pos hπ, ← abs_mul, abs_of_pos hπ]
    congr 1
    field_simp
  refine ⟨round (θ / Real.pi), θ - round (θ / Real.pi) * Real.pi, by ring, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · have h := Metric.infDist_le_dist_of_mem (x := θ)
        (s := Set.range fun k : ℤ => (k : ℝ) * Real.pi) ⟨round (θ / Real.pi), rfl⟩
      rwa [Real.dist_eq] at h
    · refine (Metric.le_infDist (Set.range_nonempty _)).2 ?_
      rintro _ ⟨z, rfl⟩
      rw [Real.dist_eq, hscale, hscale]
      exact mul_le_mul_of_nonneg_right (round_le _ _) hπ.le
  · rw [hscale]
    have := abs_sub_round (θ / Real.pi)
    nlinarith

/-- `e^{-x} ≤ 6 / x³`. -/
theorem exp_neg_le_six_div {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 6 / x ^ 3 := by
  have h := Real.pow_div_factorial_le_exp x hx.le 3
  have h6 : ((3).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at h
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) (by positivity), inv_div]
  exact h

/-- **Theorem 1.5.** -/
theorem flux_quantization {S : CellData C} (G : GoodCell S) :
    ∃ c > 0, ∃ t₁ > 0, ∃ ϑ₀ > 0, ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → K ≤ L →
      ∀ t' μ T θ : ℝ, 0 < t' → t' ≤ t₁ → |μ + 3 / 2 * G.K1 * t' ^ 2| ≤ G.ξ₀ 3 * t' ^ 2 → 0 ≤ T →
        T ≤ ϑ₀ * t' ^ 2 →
          |fluxEnergy (S.shift μ) 3 L T t' (θ + Real.pi) - fluxEnergy (S.shift μ) 3 L T t' θ| ≤
            K * t' ^ 2 * Real.exp (-c * L) ∧
          c * t' ^ 2 * L * distPi θ ^ 2 -
              (if t' ^ 2 / (L : ℝ) ^ 3 ≤ T then K * t' ^ 2 * Real.exp (-c * L)
                else K * t' ^ 2 / (L : ℝ) ^ 3) ≤
            fluxEnergy (S.shift μ) 3 L T t' θ - fluxEnergy (S.shift μ) 3 L T t' 0 ∧
          fluxEnergy (S.shift μ) 3 L T t' θ - fluxEnergy (S.shift μ) 3 L T t' 0 ≤
            K * t' ^ 2 * L * distPi θ ^ 2 + K * t' ^ 2 * Real.exp (-c * L) := by
  set Cν : ℝ := |3 / 2 * G.K1| + |G.ξ₀ 3| with hCν
  obtain ⟨cp, hcp, tp, htp, ϑp, hϑp, Kp, hKp, hper⟩ := flux_period G Cν
  obtain ⟨Ku, hKu, tu, htu, hup⟩ := twist_upper G 3 Cν
  obtain ⟨cb, hcb, ϑb, hϑb, tb, htb, Kb, hKb, Lb, hbar⟩ := barrier G
  set c := min cp (cb / 2) with hc
  have hcpos : 0 < c := by positivity
  set K := Kp + Ku + 2 * c * Kb + 6 * Kp / cp ^ 3 + Lb with hK
  have hLb0 : (0 : ℝ) ≤ Lb := Nat.cast_nonneg _
  have hKpK : Kp ≤ K := by
    have : 0 ≤ Ku + 2 * c * Kb + 6 * Kp / cp ^ 3 + Lb := by positivity
    linarith
  have hKuK : Ku ≤ K := by
    have : 0 ≤ Kp + 2 * c * Kb + 6 * Kp / cp ^ 3 + Lb := by positivity
    linarith
  have hKlow : 2 * c * Kb + 6 * Kp / cp ^ 3 ≤ K := by linarith
  have hLbK : (Lb : ℝ) ≤ K := by
    have : 0 ≤ Kp + Ku + 2 * c * Kb + 6 * Kp / cp ^ 3 := by positivity
    linarith
  refine ⟨c, hcpos, min tp (min tu tb), by positivity, min ϑp (min ϑb 1), by positivity, K,
    by positivity, ?_⟩
  intro L _ hL hL4 hKL t' μ T θ ht ht1 hμ hT hT1
  have htp1 : t' ≤ tp := ht1.trans (min_le_left _ _)
  have htu1 : t' ≤ tu := ht1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htb1 : t' ≤ tb := ht1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht2 : 0 < t' ^ 2 := by positivity
  have hTp : T ≤ ϑp * t' ^ 2 := hT1.trans (by gcongr; exact min_le_left _ _)
  have hTb : T ≤ ϑb * t' ^ 2 :=
    hT1.trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
  have hTt : T ≤ t' ^ 2 := by
    refine hT1.trans ((mul_le_mul_of_nonneg_right ?_ ht2.le).trans (one_mul _).le)
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hμ1 : |μ| ≤ Cν * t' ^ 2 := abs_mu_le hμ
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set F : ℝ → ℝ := fun θ => fluxEnergy (S.shift μ) 3 L T t' θ with hF
  have hFtw : ∀ θ, F θ = freeEnergyAt T (hamTwist (S.shift μ) 3 L t' (θ / L)) := fun θ => by
    simp only [hF, fluxEnergy]
    rw [hamTwist_eq]
  have hF0 : F 0 = freeEnergyAt T (hamTwist (S.shift μ) 3 L t' 0) := by rw [hFtw, zero_div]
  have hsym := flux_symmetries (S.shift μ) 3 L hL hL4 t' hT
  have hF2 : Function.Periodic F (2 * Real.pi) := fun θ => by
    rw [hFtw, hFtw]
    exact (hsym θ).2.1
  have hFmin : ∀ θ, F 0 ≤ F θ := fun θ => by
    rw [hFtw θ, hF0]
    exact (hsym θ).2.2
  set δ := Kp * t' ^ 2 * Real.exp (-cp * L) with hδ
  have hP : ∀ θ, |F (θ + Real.pi) - F θ| ≤ δ := fun θ =>
    hper L hL hL4 (hKpK.trans hKL) t' μ T θ ht htp1 hμ1 hT hTp
  have hδ0 : 0 ≤ δ := by positivity
  have hδK : δ ≤ K * t' ^ 2 * Real.exp (-c * L) := by
    have h1 : -cp * (L : ℝ) ≤ -c * L := by
      have : c * L ≤ cp * L := by gcongr; exact min_le_left _ _
      linarith
    rw [hδ]
    gcongr
  obtain ⟨k, θ', hθ, hdist, hθ'⟩ := exists_distPi θ
  have hshift : |F θ - F θ'| ≤ δ := by
    obtain ⟨m, hm | hm⟩ := Int.even_or_odd' k
    · have h1 : θ = θ' + m * (2 * Real.pi) := by rw [hθ, hm]; push_cast; ring
      rw [h1, hF2.int_mul m θ', sub_self, abs_zero]
      exact hδ0
    · have h1 : θ = θ' + Real.pi + m * (2 * Real.pi) := by rw [hθ, hm]; push_cast; ring
      rw [h1, hF2.int_mul m (θ' + Real.pi)]
      exact hP θ'
  have hup1 : F θ' - F 0 ≤ Ku * t' ^ 2 * L * θ' ^ 2 := by
    have h1 := hup L hL hL4 t' μ T (θ' / L) ht htu1 hμ1 hT hTt
    rw [← hFtw, ← hF0] at h1
    refine h1.trans (le_of_eq ?_)
    field_simp
  refine ⟨(hP θ).trans hδK, ?_, ?_⟩
  · rw [hdist, sq_abs]
    change _ ≤ F θ - F 0
    have hlow : F θ' - F 0 - δ ≤ F θ - F 0 := by linarith [(abs_le.1 hshift).1]
    refine le_trans ?_ hlow
    set ϑ := T / t' ^ 2 with hϑ
    have hϑT : ϑ * t' ^ 2 = T := div_mul_cancel₀ _ ht2.ne'
    have hϑ0 : 0 ≤ ϑ := by positivity
    have hϑ1 : ϑ ≤ ϑb := (div_le_iff₀ ht2).2 hTb
    have hLb : Lb ≤ L := by exact_mod_cast hLbK.trans hKL
    obtain ⟨hb1, hb2⟩ := hbar L hL hLb hL4 t' μ ϑ θ' ht htb1 hμ hϑ0 hϑ1 hθ'
    rw [hϑT, ← hFtw, ← hF0] at hb1 hb2
    have hcb2 : c ≤ cb / 2 := min_le_right _ _
    split_ifs with hcase
    · have h1 : ((L : ℝ) ^ 3)⁻¹ ≤ ϑ := by
        rw [hϑ, le_div_iff₀ ht2]
        calc ((L : ℝ) ^ 3)⁻¹ * t' ^ 2 = t' ^ 2 / (L : ℝ) ^ 3 := by ring
          _ ≤ T := hcase
      have hinv : 0 < ((L : ℝ) ^ 3)⁻¹ := by positivity
      have h2 : 1 / 2 ≤ ϑ / (ϑ + ((L : ℝ) ^ 3)⁻¹) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      have h3 : c * t' ^ 2 * L * θ' ^ 2 ≤
          cb * t' ^ 2 * θ' ^ 2 * L * (ϑ / (ϑ + ((L : ℝ) ^ 3)⁻¹)) := by
        calc c * t' ^ 2 * L * θ' ^ 2 ≤ cb / 2 * t' ^ 2 * L * θ' ^ 2 := by gcongr
          _ = cb * t' ^ 2 * θ' ^ 2 * L * (1 / 2) := by ring
          _ ≤ _ := by gcongr
      linarith
    · push Not at hcase
      have h1 : ϑ ≤ ((L : ℝ) ^ 3)⁻¹ := by
        rw [hϑ, div_le_iff₀ ht2]
        calc T ≤ t' ^ 2 / (L : ℝ) ^ 3 := hcase.le
          _ = _ := by ring
      have hδ2 : δ ≤ 6 * Kp / cp ^ 3 * t' ^ 2 / (L : ℝ) ^ 3 := by
        have h2 := exp_neg_le_six_div (x := cp * L) (by positivity)
        rw [← neg_mul] at h2
        calc δ ≤ Kp * t' ^ 2 * (6 / (cp * L) ^ 3) := by rw [hδ]; gcongr
          _ = _ := by
            field_simp
      have hK2 : (2 * c * Kb + 6 * Kp / cp ^ 3) * t' ^ 2 / (L : ℝ) ^ 3 ≤
          K * t' ^ 2 / (L : ℝ) ^ 3 := by gcongr
      have hsplit : (2 * c * Kb + 6 * Kp / cp ^ 3) * t' ^ 2 / (L : ℝ) ^ 3 =
          2 * c * Kb * t' ^ 2 / (L : ℝ) ^ 3 + 6 * Kp / cp ^ 3 * t' ^ 2 / (L : ℝ) ^ 3 := by ring
      have hKb0 : 0 ≤ 2 * c * Kb * t' ^ 2 / (L : ℝ) ^ 3 := by positivity
      by_cases hθK : Kb * (ϑ / L + 1 / (L : ℝ) ^ 4) ≤ θ' ^ 2
      · have h3 := hb1 hθK
        have h4 : c * t' ^ 2 * L * θ' ^ 2 ≤ cb * t' ^ 2 * θ' ^ 2 * L := by
          calc c * t' ^ 2 * L * θ' ^ 2 ≤ cb * t' ^ 2 * L * θ' ^ 2 := by
                gcongr
                linarith
            _ = _ := by ring
        linarith
      · push Not at hθK
        have h3 : θ' ^ 2 ≤ 2 * Kb / (L : ℝ) ^ 4 := by
          refine hθK.le.trans ?_
          calc Kb * (ϑ / L + 1 / (L : ℝ) ^ 4) ≤
                Kb * (((L : ℝ) ^ 3)⁻¹ / L + 1 / (L : ℝ) ^ 4) := by gcongr
            _ = _ := by
              field_simp
              ring
        have h4 : c * t' ^ 2 * L * θ' ^ 2 ≤ 2 * c * Kb * t' ^ 2 / (L : ℝ) ^ 3 := by
          calc c * t' ^ 2 * L * θ' ^ 2 ≤ c * t' ^ 2 * L * (2 * Kb / (L : ℝ) ^ 4) := by gcongr
            _ = _ := by
              field_simp
        linarith [hFmin θ']
  · rw [hdist, sq_abs]
    change F θ - F 0 ≤ _
    have h1 : Ku * t' ^ 2 * L * θ' ^ 2 ≤ K * t' ^ 2 * L * θ' ^ 2 := by gcongr
    linarith [(abs_le.1 hshift).2]

/-! ### All theorems together -/

theorem HasPairOrder.mono {d : ℕ} [NeZero d] {S : CellData C} {T t' c c' : ℝ}
    (h : HasPairOrder d S T t' c) (hc : c' ≤ c) : HasPairOrder d S T t' c' :=
  (EReal.coe_le_coe_iff.2 hc).trans h

/-- **Theorems 1.3, 1.4 and 1.5** for the energies `ν₀ + μ` of the sites, with the same constants
in all of them. -/
theorem hubbard_theorems {S : CellData C} (G : GoodCell S) {d : ℕ} [NeZero d]
    (hd : d = 2 ∨ d = 3) :
    ∃ tmax c ϑ₀ K : ℝ, 0 < tmax ∧ 0 < c ∧ 0 < ϑ₀ ∧ 0 < K ∧
      ∀ t' μ : ℝ, 0 < t' → t' ≤ tmax → |μ + d / 2 * G.K1 * t' ^ 2| ≤ G.ξ₀ d * t' ^ 2 →
        MeissnerGround d (S.shift μ) t' c ∧
        (d = 3 → MeissnerThermal (S.shift μ) t' c ϑ₀ K) ∧
        HasPairOrder d (S.shift μ) 0 t' c ∧
        (d = 3 → ∀ T : ℝ, 0 ≤ T → T ≤ ϑ₀ * t' ^ 2 → HasPairOrder d (S.shift μ) T t' c) ∧
        (d = 3 → ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → K ≤ L → ∀ T : ℝ, 0 ≤ T →
          T ≤ ϑ₀ * t' ^ 2 → ∀ θ : ℝ,
          |fluxEnergy (S.shift μ) 3 L T t' (θ + Real.pi) - fluxEnergy (S.shift μ) 3 L T t' θ| ≤
            K * t' ^ 2 * Real.exp (-c * L) ∧
          c * t' ^ 2 * L * distPi θ ^ 2 -
              (if t' ^ 2 / (L : ℝ) ^ 3 ≤ T then K * t' ^ 2 * Real.exp (-c * L)
                else K * t' ^ 2 / (L : ℝ) ^ 3) ≤
            fluxEnergy (S.shift μ) 3 L T t' θ - fluxEnergy (S.shift μ) 3 L T t' 0 ∧
          fluxEnergy (S.shift μ) 3 L T t' θ - fluxEnergy (S.shift μ) 3 L T t' 0 ≤
            K * t' ^ 2 * L * distPi θ ^ 2 + K * t' ^ 2 * Real.exp (-c * L)) := by
  obtain ⟨c₁, hc₁, t₁, ht₁, h₁⟩ := meissner_ground G hd
  obtain ⟨c₂, hc₂, t₂, ht₂, ϑ₂, hϑ₂, K₂, hK₂, h₂⟩ := meissner_thermal G
  obtain ⟨c₃, hc₃, t₃, ht₃, ϑ₃, hϑ₃, h₃⟩ := pair_order G hd
  obtain ⟨c₄, hc₄, t₄, ht₄, ϑ₄, hϑ₄, K₄, hK₄, h₄⟩ := flux_quantization G
  set c := min (min c₁ c₂) (min c₃ c₄) with hc
  have hc1 : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ c₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hc4 : c ≤ c₄ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min (min t₁ t₂) (min t₃ t₄), c, min ϑ₂ (min ϑ₃ ϑ₄), max K₂ K₄, by positivity,
    by positivity, by positivity, by positivity, fun t' μ ht ht' hμ => ?_⟩
  have ht1 : t' ≤ t₁ := ht'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t' ≤ t₂ := ht'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht3 : t' ≤ t₃ := ht'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht4 : t' ≤ t₄ := ht'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsq : 0 ≤ t' ^ 2 := sq_nonneg _
  have hϑ : ∀ {T : ℝ}, T ≤ min ϑ₂ (min ϑ₃ ϑ₄) * t' ^ 2 →
      T ≤ ϑ₂ * t' ^ 2 ∧ T ≤ ϑ₃ * t' ^ 2 ∧ T ≤ ϑ₄ * t' ^ 2 := fun hT =>
    ⟨hT.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hsq),
      hT.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hsq),
      hT.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hsq)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_right hc1 hsq)).trans (h₁ t' μ ht ht1 hμ)
  · rintro rfl L _ hL hL4 hKL T hT hT1 k hk
    have hK : K₂ / (L : ℝ) ^ 3 ≤ T := le_trans (by gcongr; exact le_max_left _ _) hT
    exact (mul_le_mul_of_nonneg_right hc2 hsq).trans (h₂ t' μ ht ht2 (by exact_mod_cast hμ) L hL
      hL4 ((le_max_left _ _).trans hKL) T hK (hϑ hT1).1 k hk)
  · exact ((h₃ t' μ ht ht3 hμ).1).mono hc3
  · exact fun hd3 T hT hT1 => ((h₃ t' μ ht ht3 hμ).2 hd3 T hT (hϑ hT1).2.1).mono hc3
  · rintro rfl L _ hL hL4 hKL T hT hT1 θ
    obtain ⟨h5, h6, h7⟩ := h₄ L hL hL4 ((le_max_right _ _).trans hKL) t' μ T θ ht ht4
      (by exact_mod_cast hμ) hT (hϑ hT1).2.2
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hKK : K₄ ≤ max K₂ K₄ := le_max_right _ _
    have hexp : K₄ * t' ^ 2 * Real.exp (-c₄ * L) ≤ max K₂ K₄ * t' ^ 2 * Real.exp (-c * L) := by
      have h8 : c * (L : ℝ) ≤ c₄ * L := by gcongr
      have h9 : -c₄ * (L : ℝ) ≤ -c * L := by linarith
      gcongr
    refine ⟨h5.trans hexp, ?_, ?_⟩
    · refine le_trans (sub_le_sub ?_ ?_) h6
      · gcongr
      · split_ifs
        · exact hexp
        · gcongr
    · refine h7.trans (add_le_add ?_ hexp)
      gcongr

end MeissnerFlux
