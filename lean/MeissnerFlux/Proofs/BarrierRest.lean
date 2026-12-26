-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.BarrierTent
public import MeissnerFlux.Proofs.LatticeSums

/-!
# Sums over the wave vectors that are not near the axis (Section 12.5)
-/

@[expose] public section

namespace MeissnerFlux.Barrier

variable {L : ℕ} [NeZero L]

/-- The components of a wave vector perpendicular to `e_1`. -/
def perp (k : Torus 3 L) : Torus 2 L := fun j => k j.succ

/-- A wave vector as a pair of its components. -/
def perpEquiv (L : ℕ) : Torus 3 L ≃ ZMod L × Torus 2 L where
  toFun k := (k 0, perp k)
  invFun p := Fin.cons p.1 p.2
  left_inv k := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · rfl
  right_inv p := rfl

theorem sum_perp (g : ZMod L → Torus 2 L → ℝ) :
    ∑ k : Torus 3 L, g (k 0) (perp k) = ∑ a, ∑ p, g a p := by
  rw [Fintype.sum_equiv (perpEquiv L) (fun k => g (k 0) (perp k)) (fun p => g p.1 p.2) fun _ => rfl,
    Fintype.sum_prod_type]

theorem ee_re (κ : ZMod L) : (ee κ).re = Real.cos (2 * Real.pi / L * κ.val) := by
  have h1 : κ = ((κ.val : ℕ) : ℤ) := by
    push_cast
    exact (ZMod.natCast_zmod_val κ).symm
  conv_lhs => rw [h1]
  rw [ee, ZMod.stdAddChar_coe]
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((κ.val : ℕ) : ℤ) / L =
      ((2 * Real.pi / L * κ.val : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h2, Complex.exp_ofReal_mul_I_re]

theorem energy_term (κ : ZMod L) :
    2 - 2 * Real.cos (2 * Real.pi / L * κ.val) = ‖ee κ - 1‖ ^ 2 := by
  rw [norm_ee_sub_one_sq, ee_re]

theorem bigEperp_eq (k : Torus 3 L) : bigEperp k = bigE (perp k) := by
  have h : Finset.univ.filter (fun j : Fin 3 => j ≠ 0) = Finset.univ.map (Fin.succEmb 2) := by
    decide
  unfold bigEperp bigE perp
  rw [h, Finset.sum_map]
  rfl

theorem bigE_eq (k : Torus 3 L) : bigE k = ‖ee (k 0) - 1‖ ^ 2 + bigE (perp k) := by
  unfold bigE perp
  rw [Fin.sum_univ_succ, energy_term]

theorem bigE_nonneg {d : ℕ} (k : Torus d L) : 0 ≤ bigE k := by
  unfold bigE
  exact Finset.sum_nonneg fun j _ => by
    rw [energy_term]
    positivity

/-- The function `𝓔^{-1/2}` in two dimensions. It is zero for the wave vector zero. -/
noncomputable def invE (p : Torus 2 L) : ℝ := (bigE p).sqrt⁻¹

theorem invE_nonneg (p : Torus 2 L) : 0 ≤ invE p := inv_nonneg.2 (Real.sqrt_nonneg _)

theorem sum_invE_le : ∃ K > 0, ∀ (L : ℕ) [NeZero L], ∑ p : Torus 2 L, invE p ≤ K * (L : ℝ) ^ 2 := by
  obtain ⟨κ, hκ, h⟩ := sum_inv_sqrt_bigE (d := 2) (Or.inl rfl) (ε := 1) one_pos
  refine ⟨1 + (Real.sqrt (4 * κ))⁻¹, by positivity, fun L _ => ?_⟩
  have hL : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < L := Lpos
    positivity
  have h1 := h L
  rw [inv_mul_le_iff₀ hL, mul_one] at h1
  have hcard : (Finset.univ : Finset (Torus 2 L)).card = L ^ 2 := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Torus 2 L => k ≠ 0 ∧ 1 - κ < gam k), add_mul, one_mul]
  refine add_le_add h1 ?_
  have h2 : ∀ p ∈ Finset.univ.filter (fun k : Torus 2 L => ¬(k ≠ 0 ∧ 1 - κ < gam k)),
      invE p ≤ (Real.sqrt (4 * κ))⁻¹ := by
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).2
    by_cases h0 : p = 0
    · have h3 : bigE p = 0 := by
        rw [h0]
        simp [bigE]
      unfold invE
      rw [h3, Real.sqrt_zero, inv_zero]
      positivity
    · have h3 : gam p ≤ 1 - κ := by
        by_contra hcon
        exact hp' ⟨h0, not_le.1 hcon⟩
      have h4 : 4 * κ ≤ bigE p := by
        rw [bigE_eq_gam]
        push_cast
        linarith
      unfold invE
      exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt h4)
  refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
  rw [nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h5 := Finset.card_filter_le (Finset.univ : Finset (Torus 2 L))
    (fun k : Torus 2 L => ¬(k ≠ 0 ∧ 1 - κ < gam k))
  rw [hcard] at h5
  exact_mod_cast h5

/-- The number of the shell of a wave vector. -/
def shellOf (κ : ZMod L) : ℕ := Nat.log 2 (kabs κ)

theorem shellOf_spec {κ : ZMod L} (hκ : κ ≠ 0) :
    2 ^ shellOf κ ≤ kabs κ ∧ kabs κ < 2 * 2 ^ shellOf κ := by
  have h0 : kabs κ ≠ 0 := fun h => hκ (kabs_eq_zero.1 h)
  refine ⟨Nat.pow_log_le_self 2 h0, ?_⟩
  have := Nat.lt_pow_succ_log_self (b := 2) one_lt_two (kabs κ)
  rwa [pow_succ, mul_comm] at this

/-- A shell has few wave vectors. -/
theorem card_shell_le (i : ℕ) :
    ((Finset.univ.filter fun κ : ZMod L => κ ≠ 0 ∧ shellOf κ = i).card : ℝ) ≤ 4 * 2 ^ i := by
  have h1 : (Finset.univ.filter fun κ : ZMod L => κ ≠ 0 ∧ shellOf κ = i).card ≤
      (Finset.Ioo (-(2 * 2 ^ i : ℤ)) (2 * 2 ^ i)).card := by
    refine Finset.card_le_card_of_injOn (fun κ => κ.valMinAbs) ?_
      (ZMod.injective_valMinAbs.injOn)
    intro κ hκ
    obtain ⟨h0, h2⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hκ)).2
    have h3 := (shellOf_spec h0).2
    rw [h2] at h3
    unfold kabs at h3
    have h4 : (κ.valMinAbs.natAbs : ℤ) < 2 * 2 ^ i := by exact_mod_cast h3
    rw [Int.natCast_natAbs, abs_lt] at h4
    rw [Finset.mem_coe, Finset.mem_Ioo]
    exact h4
  have h2 : (Finset.Ioo (-(2 * 2 ^ i : ℤ)) (2 * 2 ^ i)).card ≤ 4 * 2 ^ i := by
    rw [Int.card_Ioo]
    have : (0 : ℤ) < 2 ^ i := by positivity
    have h3 : ((2 * 2 ^ i - -(2 * 2 ^ i) - 1 : ℤ)).toNat ≤ (4 * 2 ^ i : ℤ).toNat :=
      Int.toNat_le_toNat (by linarith)
    refine h3.trans (le_of_eq ?_)
    have h4 : (4 * 2 ^ i : ℤ) = ((4 * 2 ^ i : ℕ) : ℤ) := by push_cast; rfl
    rw [h4, Int.toNat_natCast]
  exact_mod_cast h1.trans h2

open scoped Classical in
/-- The small wave vectors that are not near the axis. The number `q i` is the size of the
squares of lines for the shell `i`. -/
noncomputable def restSet (L : ℕ) [NeZero L] (κ : ℝ) (q : ℕ → ℕ) : Finset (Torus 3 L) :=
  Finset.univ.filter fun k => (∃ j, j ≠ 0 ∧ k j ≠ 0) ∧ 1 - κ < gam k ∧
    (k 0 ≠ 0 → ¬(Near (q (shellOf (k 0))) (k 1) ∧ Near (q (shellOf (k 0))) (k 2)))

theorem mem_restSet {κ : ℝ} {q : ℕ → ℕ} {k : Torus 3 L} : k ∈ restSet L κ q ↔
    (∃ j, j ≠ 0 ∧ k j ≠ 0) ∧ 1 - κ < gam k ∧
      (k 0 ≠ 0 → ¬(Near (q (shellOf (k 0))) (k 1) ∧ Near (q (shellOf (k 0))) (k 2))) := by
  simp [restSet]

/-- The lower bound for `𝓔^{1/2}` depends on the shell. -/
noncomputable def shellQ (q : ℕ → ℕ) (κ : ZMod L) : ℝ := if κ = 0 then L else q (shellOf κ)

theorem perp_energy (k : Torus 3 L) :
    bigE (perp k) = ‖ee (k 1) - 1‖ ^ 2 + ‖ee (k 2) - 1‖ ^ 2 := by
  unfold bigE perp
  rw [Fin.sum_univ_two, energy_term, energy_term]
  rfl

theorem rest_energy {κ : ℝ} {q : ℕ → ℕ} (hq : ∀ i, 1 ≤ q i) {k : Torus 3 L}
    (hk : k ∈ restSet L κ q) : (bigE (perp k))⁻¹ ≤ shellQ q (k 0) * invE (perp k) := by
  have hL : (0 : ℝ) < L := Lpos
  obtain ⟨⟨j, hj, hkj⟩, -, hnear⟩ := mem_restSet.1 hk
  have hQ : 0 < shellQ q (k 0) := by
    unfold shellQ
    split_ifs
    · exact hL
    · exact_mod_cast hq _
  have hE : (shellQ q (k 0))⁻¹ ^ 2 ≤ bigE (perp k) := by
    rw [perp_energy]
    by_cases h0 : k 0 = 0
    · unfold shellQ
      rw [ite_eq_left h0]
      have h1 : ∀ κ : ZMod L, κ ≠ 0 → (L : ℝ)⁻¹ ^ 2 ≤ ‖ee κ - 1‖ ^ 2 := by
        intro κ hκ
        refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (ee_sub_one_ge κ)) 2
        have h2 : (1 : ℝ) ≤ kabs κ := by
          exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => hκ (kabs_eq_zero.1 h)
        rw [inv_eq_one_div]
        gcongr
        linarith
      fin_cases j
      · exact absurd rfl hj
      · exact (h1 _ hkj).trans (le_add_of_nonneg_right (sq_nonneg _))
      · exact (h1 _ hkj).trans (le_add_of_nonneg_left (sq_nonneg _))
    · unfold shellQ
      rw [ite_eq_right h0, inv_pow, ← one_div]
      rcases not_and_or.1 (hnear h0) with h | h
      · exact (not_near_le h).trans (le_add_of_nonneg_right (sq_nonneg _))
      · exact (not_near_le h).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hEpos : 0 < bigE (perp k) := lt_of_lt_of_le (by positivity) hE
  have hs : (shellQ q (k 0))⁻¹ ≤ Real.sqrt (bigE (perp k)) :=
    Real.le_sqrt_of_sq_le hE
  have hs' : invE (perp k) ≤ shellQ q (k 0) := by
    unfold invE
    exact inv_le_of_inv_le₀ hQ hs
  have h1 : (bigE (perp k))⁻¹ = invE (perp k) * invE (perp k) := by
    unfold invE
    rw [← mul_inv, Real.mul_self_sqrt hEpos.le]
  rw [h1]
  exact mul_le_mul_of_nonneg_right hs' (invE_nonneg _)

theorem sum_shellQ_le (q : ℕ → ℕ) (n : ℕ) (hn : ∀ κ : ZMod L, κ ≠ 0 → shellOf κ < n) :
    ∑ κ : ZMod L, shellQ q κ ≤ L + ∑ i ∈ Finset.range n, 4 * 2 ^ i * (q i : ℝ) := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod L))]
  refine add_le_add (le_of_eq (by simp [shellQ])) ?_
  have h1 : ∑ κ ∈ Finset.univ.erase (0 : ZMod L), shellQ q κ =
      ∑ i ∈ Finset.range n, ∑ κ ∈ (Finset.univ.erase (0 : ZMod L)).filter (fun κ => shellOf κ = i),
        shellQ q κ := by
    refine (Finset.sum_fiberwise_of_maps_to (fun κ hκ => ?_) _).symm
    exact Finset.mem_range.2 (hn κ (Finset.ne_of_mem_erase hκ))
  rw [h1]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 : ∀ κ ∈ (Finset.univ.erase (0 : ZMod L)).filter (fun κ => shellOf κ = i),
      shellQ q κ ≤ q i := by
    intro κ hκ
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hκ
    unfold shellQ
    rw [ite_eq_right (Finset.ne_of_mem_erase h3), h4]
  refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine le_trans (le_of_eq ?_) (card_shell_le (L := L) i)
  congr 2
  ext κ
  simp

/-- The sums of the infrared bound over the wave vectors that are not near the axis. -/
theorem rest_sum {ε : ℝ} (hε : 0 < ε) : ∃ κ > 0, ∃ K > 0, ∀ (L : ℕ) [NeZero L] (q : ℕ → ℕ) (n : ℕ),
    (∀ i, 1 ≤ q i) → (∀ κ : ZMod L, κ ≠ 0 → shellOf κ < n) → ∀ ϑ : ℝ, 0 ≤ ϑ →
      ((L : ℝ) ^ 3)⁻¹ * ∑ k ∈ restSet L κ q, ((bigEperp k).sqrt⁻¹ + ϑ * (bigEperp k)⁻¹) ≤
        ε + K * ϑ + K * ∑ i ∈ Finset.range n, ϑ * (2 ^ i / L) * q i := by
  obtain ⟨κ₂, hκ₂, hsmall⟩ := sum_inv_sqrt_bigE (d := 2) (Or.inl rfl) hε
  obtain ⟨K, hK, hsum⟩ := sum_invE_le
  refine ⟨2 / 3 * κ₂, by positivity, 4 * K, by positivity, fun L _ q n hq hn ϑ hϑ => ?_⟩
  have hL : (0 : ℝ) < L := Lpos
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hcardL : ((Finset.univ : Finset (ZMod L)).card : ℝ) = L := by
    rw [Finset.card_univ, ZMod.card]
  have hsub : ∀ k ∈ restSet L (2 / 3 * κ₂) q, perp k ≠ 0 ∧ 1 - κ₂ < gam (perp k) := by
    intro k hk
    obtain ⟨⟨j, hj, hkj⟩, hgam, -⟩ := mem_restSet.1 hk
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
      exact hkj (congrFun h i)
    · have h1 := bigE_eq k
      rw [bigE_eq_gam, bigE_eq_gam] at h1
      push_cast at h1
      have h2 := sq_nonneg ‖ee (k 0) - 1‖
      linarith
  classical
  have h1 : ∑ k ∈ restSet L (2 / 3 * κ₂) q, (bigEperp k).sqrt⁻¹ ≤ (L : ℝ) ^ 3 * ε := by
    have h2 := hsmall L
    rw [inv_mul_le_iff₀ hL2] at h2
    calc ∑ k ∈ restSet L (2 / 3 * κ₂) q, (bigEperp k).sqrt⁻¹
        ≤ ∑ k ∈ restSet L (2 / 3 * κ₂) q,
            (if perp k ≠ 0 ∧ 1 - κ₂ < gam (perp k) then invE (perp k) else 0) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [ite_eq_left (hsub k hk), bigEperp_eq]
          rfl
      _ ≤ ∑ k : Torus 3 L, (if perp k ≠ 0 ∧ 1 - κ₂ < gam (perp k) then invE (perp k) else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => ?_
          split_ifs
          · exact invE_nonneg _
          · exact le_rfl
      _ = ∑ _a : ZMod L, ∑ p : Torus 2 L, (if p ≠ 0 ∧ 1 - κ₂ < gam p then invE p else 0) :=
          sum_perp fun _ p => if p ≠ 0 ∧ 1 - κ₂ < gam p then invE p else 0
      _ = L * ∑ p ∈ Finset.univ.filter (fun p : Torus 2 L => p ≠ 0 ∧ 1 - κ₂ < gam p),
            (bigE p).sqrt⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardL, Finset.sum_filter]
          rfl
      _ ≤ L * ((L : ℝ) ^ 2 * ε) := mul_le_mul_of_nonneg_left h2 hL.le
      _ = _ := by ring
  have hQ0 : ∀ κ : ZMod L, 0 ≤ shellQ q κ := by
    intro κ
    unfold shellQ
    split_ifs <;> positivity
  have h2 : ∑ k ∈ restSet L (2 / 3 * κ₂) q, (bigEperp k)⁻¹ ≤
      (L + ∑ i ∈ Finset.range n, 4 * 2 ^ i * (q i : ℝ)) * (K * (L : ℝ) ^ 2) := by
    calc ∑ k ∈ restSet L (2 / 3 * κ₂) q, (bigEperp k)⁻¹
        ≤ ∑ k ∈ restSet L (2 / 3 * κ₂) q, shellQ q (k 0) * invE (perp k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [bigEperp_eq]
          exact rest_energy hq hk
      _ ≤ ∑ k : Torus 3 L, shellQ q (k 0) * invE (perp k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
            mul_nonneg (hQ0 _) (invE_nonneg _)
      _ = (∑ a : ZMod L, shellQ q a) * ∑ p : Torus 2 L, invE p := by
          rw [sum_perp fun a p => shellQ q a * invE p, Finset.sum_mul_sum]
      _ ≤ _ := mul_le_mul (sum_shellQ_le q n hn) (hsum L)
          (Finset.sum_nonneg fun p _ => invE_nonneg p) (by positivity)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, inv_mul_le_iff₀ (by positivity)]
  refine (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hϑ)).trans ?_
  have h3 : ∑ i ∈ Finset.range n, ϑ * (2 ^ i / (L : ℝ)) * (q i : ℝ) =
      ϑ / L * (∑ i ∈ Finset.range n, 4 * 2 ^ i * (q i : ℝ)) / 4 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h3]
  generalize ∑ i ∈ Finset.range n, 4 * 2 ^ i * (q i : ℝ) = X
  have h4 : (L : ℝ) ^ 3 * (ε + 4 * K * ϑ + 4 * K * (ϑ / L * X / 4)) =
      (L : ℝ) ^ 3 * ε + ϑ * ((4 * L + X) * (K * (L : ℝ) ^ 2)) := by
    field_simp
    ring
  rw [h4]
  have h5 : 0 ≤ ϑ * (3 * L * (K * (L : ℝ) ^ 2)) := by positivity
  nlinarith

end MeissnerFlux.Barrier
