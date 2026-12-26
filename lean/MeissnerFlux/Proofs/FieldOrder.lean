-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Defs
public import MeissnerFlux.Proofs.OrderField
public import MeissnerFlux.Proofs.PairNumber

/-!
# From long-range order to the order parameter (Proposition 9.1)
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator Topology ComplexOrder

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- The field in the Hamiltonian is `h N` times the mean pair field. -/
theorem hamGen_field (S : CellData C) (t' h : ℝ) (A : Bond d L → ℝ) : hamGen S t' h A =
    hamGen S t' 0 A - ((h * (L : ℝ) ^ d : ℝ) : ℂ) • meanField S d L := by
  rw [Complex.ofReal_mul, mul_smul, ← sum_pairField]
  unfold hamGen siteTerm
  simp only [Complex.ofReal_zero, zero_smul, sub_zero, Finset.sum_sub_distrib, Finset.smul_sum]
  abel

theorem hamiltonian_field (S : CellData C) (t' h : ℝ) :
    hamiltonian S t' h (0 : Torus d L → ℝ) = hamiltonian S t' 0 (0 : Torus d L → ℝ) -
      ((h * (L : ℝ) ^ d : ℝ) : ℂ) • meanField S d L := by
  have e : ∀ h : ℝ, hamiltonian S t' h (0 : Torus d L → ℝ) = hamGen S t' h (twist d L 0) :=
    fun h => (hamGen_twist S t' h 0).symm
  rw [e, e, ← hamGen_field]

theorem hamiltonian_isHermitian_zero (S : CellData C) (t' h : ℝ) :
    (hamiltonian S t' h (0 : Torus d L → ℝ)).IsHermitian := by
  rw [show hamiltonian S t' h (0 : Torus d L → ℝ) = hamGen S t' h (twist d L 0) from
    (hamGen_twist S t' h 0).symm]
  exact hamGen_isHermitian S t' h _

theorem rot_hamiltonian (S : CellData C) (t' : ℝ) :
    rot Complex.I (hamiltonian S t' 0 (0 : Torus d L → ℝ)) = hamiltonian S t' 0 (0 : Torus d L → ℝ) := by
  rw [show hamiltonian S t' 0 (0 : Torus d L → ℝ) = hamGen S t' 0 (twist d L 0) from
    (hamGen_twist S t' 0 0).symm]
  exact rot_hamGen conj_I_mul S t' _

theorem norm_doubleComm_hamiltonian_le (S : CellData C) (t' : ℝ) :
    ‖meanField S d L * (hamiltonian S t' 0 (0 : Torus d L → ℝ) * meanField S d L -
        meanField S d L * hamiltonian S t' 0 (0 : Torus d L → ℝ)) -
      (hamiltonian S t' 0 (0 : Torus d L → ℝ) * meanField S d L -
        meanField S d L * hamiltonian S t' 0 (0 : Torus d L → ℝ)) * meanField S d L‖ ≤
        commConst S d t' / (L : ℝ) ^ d := by
  rw [show hamiltonian S t' 0 (0 : Torus d L → ℝ) = hamGen S t' 0 (twist d L 0) from
    (hamGen_twist S t' 0 0).symm]
  exact norm_doubleComm_le S t' _

/-- The order parameter is not negative in a field `h > 0`. -/
theorem thermal_meanField_nonneg (S : CellData C) (t' : ℝ) {T h : ℝ} (hT : 0 ≤ T) (hh : 0 < h) :
    0 ≤ (thermal T (hamiltonian S t' h (0 : Torus d L → ℝ)) (meanField S d L)).re := by
  set H := hamiltonian S t' 0 (0 : Torus d L → ℝ) with hH
  set r : ℝ := h * (L : ℝ) ^ d with hr
  have hrpos : 0 < r := mul_pos hh (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d)
  set X : Op (Mode d L C) := (r : ℂ) • meanField S d L with hX
  have hHh : H.IsHermitian := hamiltonian_isHermitian_zero S t' 0
  have hXh : X.IsHermitian := isHermitian_real_smul (meanField_isHermitian S) r
  have hrot : rot Complex.I (H - X) = H + X := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ X, rot_add, rot_smul, hX, rot_smul, rot_meanField,
      hH, rot_hamiltonian]
    simp
  have h1 : freeEnergyAt T (H + X) = freeEnergyAt T (H - X) := by
    rw [← hrot]
    exact Exc.freeEnergyAt_unitary (hHh.sub hXh) (numPhase_unitary conj_I_mul) hT
  have h2 := freeEnergyAt_le_add hHh hXh hT
  have h3 := freeEnergyAt_le_add hHh hXh.neg hT
  rw [← sub_eq_add_neg, thermal_neg, Complex.neg_re] at h3
  have h4 := freeEnergyAt_le_add (hHh.sub hXh) hXh hT
  rw [sub_add_cancel] at h4
  have h5 : 0 ≤ (thermal T (H - X) X).re := by linarith
  have h6 : (thermal T (H - X) X).re = r * (thermal T (H - X) (meanField S d L)).re := by
    rw [hX, Exc.thermal_smul, Complex.re_ofReal_mul]
  rw [h6] at h5
  rw [hamiltonian_field]
  exact nonneg_of_mul_nonneg_right h5 hrpos

/-- Proposition 9.1 on one torus, with an error of the order `1 / L`. -/
theorem order_in_field_finite (S : CellData C) (d : ℕ) [NeZero d] (t' : ℝ) {T h r : ℝ}
    (hT : 0 ≤ T) (hh : 0 < h) (hr : 0 < r) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (L : ℕ) [NeZero L],
      r ≤ pairOrder S d L T t' → pairOrder S d L T t' - Q / L ≤
        (thermal T (hamiltonian S t' h (0 : Torus d L → ℝ)) (meanField S d L)).re := by
  set K := commConst S d t' + ‖cellPair S + (cellPair S)ᴴ‖ with hK
  have hc0 : 0 ≤ commConst S d t' := commConst_nonneg S d t'
  have hK0 : 0 ≤ K := add_nonneg hc0 (norm_nonneg _)
  have hcK : commConst S d t' ≤ K := le_add_of_nonneg_right (norm_nonneg _)
  have hbK : ‖cellPair S + (cellPair S)ᴴ‖ ≤ K := le_add_of_nonneg_left hc0
  -- the number of cells
  have hvol : ∀ (L : ℕ) [NeZero L], (1 : ℝ) ≤ L ∧ (L : ℝ) ≤ (L : ℝ) ^ d := by
    intro L _
    have h1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
    refine ⟨h1, ?_⟩
    calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ h1 (Nat.one_le_iff_ne_zero.2 (NeZero.ne d))
  have hsq : ∀ (L : ℕ) [NeZero L], pairOrder S d L T t' ^ 2 =
      (thermal T (hamiltonian S t' 0 (0 : Torus d L → ℝ)) (meanField S d L * meanField S d L)).re := by
    intro L _
    refine Real.sq_sqrt (Exc.thermal_re_nonneg (hamiltonian_isHermitian_zero S t' 0) T ?_)
    have h1 := Matrix.posSemidef_conjTranspose_mul_self (meanField S d L)
    rwa [(meanField_isHermitian S).eq] at h1
  rcases hT.eq_or_lt with rfl | hTpos
  · refine ⟨K / (4 * h * r ^ 2), by positivity, fun L _ hL => ?_⟩
    obtain ⟨hL1, hLN⟩ := hvol L
    set σ := pairOrder S d L 0 t' with hσ
    have hσpos : 0 < σ := hr.trans_le hL
    have hN : (0 : ℝ) < (L : ℝ) ^ d := by linarith
    have key := order_in_field_ground (hamiltonian_isHermitian_zero S t' 0)
      (meanField_isHermitian S) (numPhase_unitary conj_I_mul) (rot_hamiltonian S t') (rot_meanField S)
      hh hN hσpos (hsq L) (norm_doubleComm_hamiltonian_le S t')
    rw [← hamiltonian_field] at key
    refine le_trans (sub_le_sub_left ?_ σ) key
    rw [div_div]
    have h1 : (L : ℝ) ≤ ((L : ℝ) ^ d) ^ 2 := by nlinarith
    gcongr
  · set lg := Real.log ((1 + K / r) ^ 2 / 2) with hlg
    refine ⟨K / (8 * r * T) + T * |lg| / h, by positivity, fun L _ hL => ?_⟩
    obtain ⟨hL1, hLN⟩ := hvol L
    set σ := pairOrder S d L T t' with hσ
    have hσpos : 0 < σ := hr.trans_le hL
    have hLpos : (0 : ℝ) < L := by linarith
    have hN : (0 : ℝ) < (L : ℝ) ^ d := by linarith
    have hth : ∀ H X : Op (Mode d L C), thermal T H X = gibbs (1 / T) H X := fun H X => by
      rw [thermal, if_neg hTpos.ne']
    have h0 := hsq L
    rw [hth] at h0
    have key := order_in_field_pos (hamiltonian_isHermitian_zero S t' 0)
      (meanField_isHermitian S) (numPhase_unitary conj_I_mul) (rot_hamiltonian S t') (rot_meanField S)
      hTpos hh hN hσpos h0 ((norm_meanField_le S).trans hbK)
      ((norm_doubleComm_hamiltonian_le S t').trans (by gcongr))
    rw [← hamiltonian_field, ← hth] at key
    refine le_trans ?_ key
    have h1 : K / (8 * σ * T * (L : ℝ) ^ d) ≤ K / (8 * r * T) / L := by
      rw [div_div]
      gcongr
    have h2 : Real.log ((1 + K / σ) ^ 2 / 2) ≤ |lg| := by
      refine le_trans ?_ (le_abs_self lg)
      refine Real.log_le_log (by positivity) ?_
      gcongr
    have h3 : T * Real.log ((1 + K / σ) ^ 2 / 2) / (h * (L : ℝ) ^ d) ≤ T * |lg| / h / L := by
      calc T * Real.log ((1 + K / σ) ^ 2 / 2) / (h * (L : ℝ) ^ d) ≤
            T * |lg| / (h * (L : ℝ) ^ d) := by gcongr
        _ ≤ T * |lg| / (h * L) := by gcongr
        _ = _ := by rw [div_div]
    rw [add_div]
    linarith

/-- **Proposition 9.1.** For every temperature `T ≥ 0` and every field `h > 0` the order parameter
in the limit of large tori is at least the long-range order without a field. -/
theorem order_in_field (S : CellData C) (d : ℕ) [NeZero d] (t' : ℝ) {T h : ℝ} (hT : 0 ≤ T)
    (hh : 0 < h) :
    Filter.liminf (fun n : ℕ => ((pairOrder S d (evenSize n) T t' : ℝ) : EReal)) Filter.atTop ≤
      Filter.liminf (fun n : ℕ => (((thermal T
        (hamiltonian S t' h (0 : Torus d (evenSize n) → ℝ)) (meanField S d (evenSize n))).re : ℝ) :
          EReal)) Filter.atTop := by
  refine le_of_forall_lt fun a ha => ?_
  obtain ⟨r₂, har, hr₂⟩ := EReal.lt_iff_exists_real_btwn.1 ha
  obtain ⟨r₁, har₁, hr₁₂⟩ := EReal.lt_iff_exists_real_btwn.1 har
  refine har₁.trans_le (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
  have hr : r₁ < r₂ := EReal.coe_lt_coe_iff.1 hr₁₂
  rcases le_or_gt r₂ 0 with h0 | h0
  · filter_upwards with n
    exact EReal.coe_le_coe_iff.2 ((hr.le.trans h0).trans (thermal_meanField_nonneg S t' hT hh))
  · obtain ⟨Q, hQ, hfin⟩ := order_in_field_finite S d t' hT hh h0
    have hev := Filter.eventually_lt_of_lt_liminf hr₂
    filter_upwards [hev, Filter.eventually_ge_atTop (⌈Q / (r₂ - r₁)⌉₊ + 1)] with n h1 h2
    have h3 : r₂ < pairOrder S d (evenSize n) T t' := EReal.coe_lt_coe_iff.1 h1
    refine EReal.coe_le_coe_iff.2 (le_trans ?_ (hfin (evenSize n) h3.le))
    have hn : Q / (r₂ - r₁) ≤ (evenSize n : ℝ) := by
      calc Q / (r₂ - r₁) ≤ ⌈Q / (r₂ - r₁)⌉₊ := Nat.le_ceil _
        _ ≤ (evenSize n : ℝ) := by
          exact_mod_cast (by unfold evenSize; omega : ⌈Q / (r₂ - r₁)⌉₊ ≤ evenSize n)
    have hnpos : (0 : ℝ) < evenSize n := by
      exact_mod_cast (by unfold evenSize; omega : 0 < evenSize n)
    have h4 : Q / evenSize n ≤ r₂ - r₁ := by
      rw [div_le_iff₀ (by linarith)] at hn
      rw [div_le_iff₀ hnpos]
      linarith
    linarith

end MeissnerFlux
