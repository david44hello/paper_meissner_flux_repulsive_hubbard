-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Stiffness
public import MeissnerFlux.Proofs.StiffnessSurvive
public import MeissnerFlux.Proofs.TrialState

/-!
# The stiffness without a field (Section 4.3)
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Survive

section Lattice

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

theorem totalNum_eq_diagonal : totalNum d L C =
    Matrix.diagonal fun s : Finset (Mode d L C) => (s.card : ℂ) := by
  have h : ∀ m : Mode d L C, (cre m * ann m : Op (Mode d L C)) =
      Matrix.diagonal fun s => if m ∈ s then (1 : ℂ) else 0 := by
    intro m
    have h1 := number_eq_diagonal m
    have h2 : (cre m * ann m : Op (Mode d L C)) =
        (1 / 2 : ℂ) • (1 - ((1 : Op (Mode d L C)) - (2 : ℂ) • (cre m * ann m))) := by
      module
    rw [h2, h1, ← Matrix.diagonal_one, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
    congr 1
    funext s
    by_cases hm : m ∈ s <;> simp [hm]
    norm_num
  unfold totalNum
  ext s t
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  simp only [h, Matrix.diagonal_apply]
  by_cases hst : s = t
  · subst hst
    simp
  · simp [hst]

/-- An operator that removes two electrons changes its sign under `i^n`. -/
theorem rot_of_totalNum {p : Op (Mode d L C)}
    (h : totalNum d L C * p - p * totalNum d L C = (-2 : ℂ) • p) : rot Complex.I p = -p := by
  ext s t
  have h1 := congrFun (congrFun h s) t
  rw [totalNum_eq_diagonal, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul] at h1
  rw [rot, numPhase, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.neg_apply]
  by_cases hp : p s t = 0
  · simp [hp]
  · have h2 : (s.card : ℂ) + 2 = t.card := by
      have h3 : ((s.card : ℂ) + 2 - t.card) * p s t = 0 := by linear_combination h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hp)
    have h4 : t.card = s.card + 2 := by exact_mod_cast h2.symm
    have h5 : star (fun s : Finset (Mode d L C) => Complex.I ^ s.card) t =
        -starRingEnd ℂ (Complex.I ^ s.card) := by
      change starRingEnd ℂ (Complex.I ^ t.card) = _
      rw [h4, pow_add, Complex.I_sq, map_mul]
      simp
    have h6 : Complex.I ^ s.card * starRingEnd ℂ (Complex.I ^ s.card) = 1 := by
      rw [map_pow, ← mul_pow, conj_I_mul, one_pow]
    rw [h5]
    linear_combination (-p s t) * h6

/-- The free energy of a source, by the trial state of Section 12. -/
theorem source_le_trial (S : CellData C) (t' α : ℝ) {T η σ s K v : ℝ} (hT : 0 ≤ T) (hη : 0 < η)
    (hη1 : η ≤ 1) (hσ : 0 < σ)
    (hσO : σ ^ 2 = (thermal T (hamTwist S d L t' α) (meanField S d L * meanField S d L)).re)
    (hηO : η * ‖meanField S d L‖ ≤ σ) (hs : 0 < s) (hK : 0 < K) (hv : 0 ≤ v)
    (hσs : 0 ≤ σ - 2 * K * s) (p : Torus d L → Op (Mode d L C))
    (hp : ∀ x, ‖p x - ((s ^ 2 : ℝ) : ℂ) • pairMinus S x‖ ≤ K * s ^ 3)
    (hrot : ∀ x, rot Complex.I (p x) = -p x) :
    freeEnergyAt T (hamTwist S d L t' α - (v : ℂ) • ∑ x, (p x + (p x)ᴴ)) ≤
      freeEnergyAt T (hamTwist S d L t' α) +
        η ^ 2 / (2 * σ ^ 2) * (commConst S d t' / (L : ℝ) ^ d) + 5 * T * η ^ 2 -
          v * (η * s ^ 2 * (L : ℝ) ^ d * (σ - 2 * K * s)) := by
  have hN := volume_pos d L
  set N : ℝ := (L : ℝ) ^ d with hNdef
  set H := hamTwist S d L t' α with hH
  set O := meanField S d L with hO
  set Y := ∑ x, (p x + (p x)ᴴ) with hY
  have hHh : H.IsHermitian := hamGen_isHermitian _ _ _ _
  have hOh : O.IsHermitian := meanField_isHermitian S
  have hYh : Y.IsHermitian := by
    refine isHermitian_finset_sum _ _ fun x _ => ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hHr : rot Complex.I H = H := rot_hamGen conj_I_mul S t' _
  have hOr : rot Complex.I O = -O := rot_meanField S
  have hYr : rot Complex.I Y = -Y := by
    rw [hY, rot_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [rot_add, rot_adjoint, hrot, Matrix.conjTranspose_neg, neg_add]
  have hodd : ∀ X : Op (Mode d L C), rot Complex.I X = -X → thermal T H X = 0 := fun X hX =>
    thermal_eq_zero_of_rot conj_I_mul hHh hHr (w := -1) (by norm_num) (by rw [hX, neg_one_smul]) T
  have hO1 : thermal T H O = 0 := hodd O hOr
  have hO3 : thermal T H (O * O * O) = 0 := by
    refine hodd _ ?_
    rw [rot_mul conj_I_mul, rot_mul conj_I_mul, hOr]
    noncomm_ring
  have key := freeEnergyAt_sub_le_trial hHh hOh (isHermitian_real_smul hYh v) hT hη hη1 hσ hσO hηO
    hO1 hO3
  -- the double commutator
  have hcomm : (thermal T H (O * (H * O - O * H) - (H * O - O * H) * O)).re ≤
      commConst S d t' / N :=
    (Complex.re_le_norm _).trans ((norm_thermal_le hHh _ T).trans (norm_doubleComm_le S t' _))
  -- the source in the trial state
  have hOY : s ^ 2 * N * σ * (σ - 2 * K * s) ≤ (thermal T H (O * Y)).re := by
    set E := Y - ((s ^ 2 * N : ℝ) : ℂ) • O with hE
    have hEn : ‖E‖ ≤ 2 * K * s ^ 3 * N := sum_smeared_close S p hp
    have h1 : O * Y = ((s ^ 2 * N : ℝ) : ℂ) • (O * O) + O * E := by
      rw [hE, Matrix.mul_sub, Matrix.mul_smul]
      abel
    have h2 : ‖thermal T H (O * E)‖ ≤ σ * (2 * K * s ^ 3 * N) := by
      have h3 := Exc.thermal_cauchy hHh T O E
      rw [hOh.eq, ← hσO] at h3
      have h4 : (thermal T H (Eᴴ * E)).re ≤ (2 * K * s ^ 3 * N) ^ 2 := by
        refine (Complex.re_le_norm _).trans ((norm_thermal_le hHh _ T).trans ?_)
        rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← sq]
        exact pow_le_pow_left₀ (norm_nonneg _) hEn 2
      refine le_of_sq_le_sq (h3.trans ?_) (by positivity)
      rw [mul_pow]
      gcongr
    rw [h1, Exc.thermal_add, Exc.thermal_smul, Complex.add_re, Complex.re_ofReal_mul, ← hσO]
    have h5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h2)).1
    nlinarith
  have hYO : (thermal T H (Y * O)).re = (thermal T H (O * Y)).re := by
    have h1 := Exc.thermal_adjoint hHh T (O * Y)
    rw [Matrix.conjTranspose_mul, hOh.eq, hYh.eq] at h1
    rw [h1, Complex.conj_re]
  have hD : v * (η * s ^ 2 * N * (σ - 2 * K * s)) ≤
      (thermal T H (trialD O η σ * ((v : ℂ) • Y) * trialD O η σ)).re := by
    set c : ℝ := (1 + η ^ 2).sqrt⁻¹ with hc
    set r : ℝ := η / σ with hr
    have hDe : trialD O η σ = (c : ℂ) • (1 + (r : ℂ) • O) := rfl
    have hexp : trialD O η σ * ((v : ℂ) • Y) * trialD O η σ = ((v * c ^ 2 : ℝ) : ℂ) • Y +
        ((v * c ^ 2 * r : ℝ) : ℂ) • (O * Y + Y * O) +
          ((v * c ^ 2 * r ^ 2 : ℝ) : ℂ) • (O * Y * O) := by
      rw [hDe]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one, smul_add, smul_smul]
      push_cast
      module
    have hY1 : thermal T H Y = 0 := hodd Y hYr
    have hOYO : thermal T H (O * Y * O) = 0 := by
      refine hodd _ ?_
      rw [rot_mul conj_I_mul, rot_mul conj_I_mul, hOr, hYr]
      noncomm_ring
    rw [hexp, Exc.thermal_add, Exc.thermal_add, Exc.thermal_smul, Exc.thermal_smul,
      Exc.thermal_smul, hY1, hOYO, mul_zero, mul_zero, zero_add, add_zero, Complex.re_ofReal_mul,
      Exc.thermal_add, Complex.add_re, hYO]
    have hcsq : c ^ 2 = (1 + η ^ 2)⁻¹ := by rw [hc, inv_pow, Real.sq_sqrt (by positivity)]
    have h1 : η / (2 * σ) ≤ c ^ 2 * r := by
      rw [hcsq, hr, inv_mul_eq_div, div_div, mul_comm σ]
      have : 1 + η ^ 2 ≤ 2 := by nlinarith
      gcongr
    calc v * (η * s ^ 2 * N * (σ - 2 * K * s)) =
          v * (η / (2 * σ)) * (2 * (s ^ 2 * N * σ * (σ - 2 * K * s))) := by
          field_simp
      _ ≤ v * (c ^ 2 * r) * (2 * (thermal T H (O * Y)).re) := by gcongr
      _ = _ := by ring
  have h2 : η ^ 2 / (2 * σ ^ 2) * (thermal T H (O * (H * O - O * H) - (H * O - O * H) * O)).re ≤
      η ^ 2 / (2 * σ ^ 2) * (commConst S d t' / N) := by gcongr
  linarith

theorem freeEnergyAt_hamGen (S : CellData C) {β : ℝ} (hβ : 0 < β) (t' : ℝ) (A : Bond d L → ℝ) :
    freeEnergyAt (1 / β) (hamGen S t' 0 A) = -(1 / β) * Real.log (partitionGen S β t' 0 A) := by
  rw [Exc.freeEnergyAt_of_pos _ (by positivity), one_div_one_div]
  rfl

/-- The free energy of the flux in terms of the quotient of the partition functions. -/
theorem freeEnergy_flux (S : CellData C) {β : ℝ} (hβ : 0 < β) (t' α : ℝ) :
    freeEnergyAt (1 / β) (hamTwist S d L t' α) -
      freeEnergyAt (1 / β) (hamGen S t' 0 (0 : Bond d L → ℝ)) =
        -(1 / β) * Real.log (fluxRatio S d L β t' (L * α)) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [hamTwist, freeEnergyAt_hamGen S hβ, freeEnergyAt_hamGen S hβ, fluxRatio,
    mul_div_cancel_left₀ α hL, Real.log_div (partitionGen_pos S β t' 0 _).ne'
      (partitionGen_pos S β t' 0 _).ne']
  ring

theorem fluxRatio_doubling_pow (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) {β t' : ℝ}
    (hβ : 0 < β) (ht' : 0 < t') (θ : ℝ) (j : ℕ) :
    1 - fluxRatio S d L β t' (2 ^ j * θ) ≤ 4 ^ j * (1 - fluxRatio S d L β t' θ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := fluxRatio_doubling (d := d) S hL hL4 hβ ht' (2 ^ j * θ)
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    linarith

end Lattice

/-- The final inequality of the gain. -/
theorem gain_no_field_real {s K σ σ' η l z N D T C : ℝ} (hs : 0 < s) (hK : 0 < K) (hσ : 0 < σ)
    (hσ' : σ ^ 2 / 2 ≤ σ' ^ 2) (hσ'0 : 0 < σ') (hsσ : 8 * K * s ≤ σ) (hη : 0 < η) (hN : 0 < N)
    (hC : 0 ≤ C) (hNT : 1 / N ≤ T)
    (h1 : ∀ v, v = l / s * (2 * z * (l * s ^ 2 * η * σ / (4 * K) * z)) →
      v * (η * s ^ 2 * N * (σ' - 2 * K * s)) ≤
        K / s * (N * (l * s ^ 2 * η * σ / (4 * K) * z) ^ 2) + D +
          η ^ 2 / (2 * σ' ^ 2) * (C / N) + 5 * T * η ^ 2) :
    η ^ 2 * (l ^ 2 * s ^ 3 * σ ^ 2 * N * z ^ 2 / (16 * K) - (C / σ ^ 2 + 5) * T) ≤ D := by
  have h2 := h1 _ rfl
  have hσ4 : σ / 4 ≤ σ' - 2 * K * s := by
    have h3 : σ / 2 ≤ σ' := by
      refine le_of_sq_le_sq ?_ hσ'0.le
      nlinarith [sq_nonneg σ]
    linarith
  have hv : 0 ≤ l / s * (2 * z * (l * s ^ 2 * η * σ / (4 * K) * z)) := by
    have : l / s * (2 * z * (l * s ^ 2 * η * σ / (4 * K) * z)) =
        l ^ 2 * z ^ 2 * (s * η * σ / (2 * K)) := by
      field_simp
      ring
    rw [this]
    positivity
  have h4 : l / s * (2 * z * (l * s ^ 2 * η * σ / (4 * K) * z)) * (η * s ^ 2 * N * (σ / 4)) ≤
      l / s * (2 * z * (l * s ^ 2 * η * σ / (4 * K) * z)) *
        (η * s ^ 2 * N * (σ' - 2 * K * s)) := by gcongr
  have h5 : l / s * (2 * z * (l * s ^ 2 * η * σ / (4 * K) * z)) * (η * s ^ 2 * N * (σ / 4)) =
      2 * (η ^ 2 * (l ^ 2 * s ^ 3 * σ ^ 2 * N * z ^ 2 / (16 * K))) := by
    field_simp
    ring
  have h6 : K / s * (N * (l * s ^ 2 * η * σ / (4 * K) * z) ^ 2) =
      η ^ 2 * (l ^ 2 * s ^ 3 * σ ^ 2 * N * z ^ 2 / (16 * K)) := by
    field_simp
    ring
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hNT
  have h7 : η ^ 2 / (2 * σ' ^ 2) * (C / N) ≤ η ^ 2 * (C / σ ^ 2 * T) := by
    calc η ^ 2 / (2 * σ' ^ 2) * (C / N) = η ^ 2 * (C / (2 * σ' ^ 2) * (1 / N)) := by ring
      _ ≤ η ^ 2 * (C / σ ^ 2 * T) := by
        have h8 : σ ^ 2 ≤ 2 * σ' ^ 2 := by linarith
        gcongr
  rw [h5] at h4
  rw [h6] at h2
  linarith

/-- The first smallness condition of the source theorem. -/
theorem cond_one_real {t s F K σ η m c N z : ℝ} (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1) (hF : 0 < F)
    (hK : 0 < K) (hσ : 0 < σ) (hη : 0 < η) (hm : 0 < m) (hN : 0 < N)
    (hηc : η ≤ 8 * F ^ 2 * K * c / (σ * m)) (hz : t ^ 2 * N * z ^ 2 ≤ 4 * m) :
    t / (4 * s * F) * s ^ 2 * (N * |2 * z * (t / (4 * s * F) * s ^ 2 * η * σ / (4 * K) * z)|) ≤
      c := by
  have h1 : 2 * z * (t / (4 * s * F) * s ^ 2 * η * σ / (4 * K) * z) =
      z ^ 2 * (t * s * η * σ / (8 * F * K)) := by
    field_simp
    ring
  rw [h1, abs_of_nonneg (by positivity)]
  have h2 : η * (σ * m) ≤ 8 * F ^ 2 * K * c := (le_div_iff₀ (by positivity)).1 hηc
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
  calc t / (4 * s * F) * s ^ 2 * (N * (z ^ 2 * (t * s * η * σ / (8 * F * K)))) =
        t ^ 2 * N * z ^ 2 * (s ^ 2 * (η * σ / (32 * F ^ 2 * K))) := by
        field_simp
        ring
    _ ≤ 4 * m * (1 * (η * σ / (32 * F ^ 2 * K))) := by gcongr
    _ = η * (σ * m) / (8 * F ^ 2 * K) := by
      field_simp
      ring
    _ ≤ c := by
      rw [div_le_iff₀ (by positivity)]
      linarith

/-- The second smallness condition of the source theorem. -/
theorem cond_two_real {t s F K σ η m c N z : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hF : 0 < F) (hK : 0 < K) (hσ : 0 < σ) (hη : 0 < η) (hη1 : η ≤ 1) (hm : 0 < m) (hN : 0 < N)
    (hηc : η ≤ 1024 * F ^ 4 * K ^ 2 * c / (σ ^ 2 * m)) (hz : t ^ 2 * N * z ^ 2 ≤ 4 * m) :
    (t / (4 * s * F)) ^ 2 * s ^ 4 * (N * (t / (4 * s * F) * s ^ 2 * η * σ / (4 * K) * z) ^ 2) ≤
      c := by
  have h2 : η * (σ ^ 2 * m) ≤ 1024 * F ^ 4 * K ^ 2 * c := (le_div_iff₀ (by positivity)).1 hηc
  have hs2 : s ^ 4 ≤ 1 := pow_le_one₀ hs.le hs1
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht1
  have hη2 : η ^ 2 ≤ η := by nlinarith
  calc (t / (4 * s * F)) ^ 2 * s ^ 4 * (N * (t / (4 * s * F) * s ^ 2 * η * σ / (4 * K) * z) ^ 2) =
        t ^ 2 * N * z ^ 2 * (t ^ 2 * s ^ 4 * (η ^ 2 * (σ ^ 2 / (4096 * F ^ 4 * K ^ 2)))) := by
        field_simp
        ring
    _ ≤ 4 * m * (1 * 1 * (η * (σ ^ 2 / (4096 * F ^ 4 * K ^ 2)))) := by gcongr
    _ = η * (σ ^ 2 * m) / (1024 * F ^ 4 * K ^ 2) := by
      field_simp
      ring
    _ ≤ c := by
      rw [div_le_iff₀ (by positivity)]
      linarith

/-- The gain is larger than the cost on the scale of the twist. -/
theorem growth_real {t s s₁ F K σ m c C T N z α : ℝ} (hs : 0 < s) (hs₁ : 0 < s₁)
    (hs₁s : s₁ / 2 ≤ s) (hF : 0 < F) (hK : 0 < K) (hσ : 0 < σ) (hN : 0 < N)
    (hc : c = s₁ * σ ^ 2 / (2048 * K * F ^ 2)) (hm : m = (C + 1) / c)
    (hα : m * T ≤ t ^ 2 * N * α ^ 2) (hz : α ^ 2 / 4 ≤ z ^ 2) :
    (C + 1) * T ≤ (t / (4 * s * F)) ^ 2 * s ^ 3 * σ ^ 2 * N * z ^ 2 / (16 * K) := by
  have hcpos : 0 < c := by
    rw [hc]
    positivity
  calc (C + 1) * T = c * (m * T) := by
        rw [hm]
        field_simp
    _ ≤ c * (t ^ 2 * N * α ^ 2) := by gcongr
    _ = t ^ 2 * (s₁ / 2) * σ ^ 2 * N * (α ^ 2 / 4) / (256 * K * F ^ 2) := by
      rw [hc]
      field_simp
      ring
    _ ≤ t ^ 2 * s * σ ^ 2 * N * z ^ 2 / (256 * K * F ^ 2) := by gcongr
    _ = _ := by
      field_simp
      ring

/-- The order on the scale of the twist, with explicit constants. -/
theorem survive_half {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] (S : CellData C)
    (hL : Even L) (hL4 : 4 ≤ L) {β t' : ℝ} (hβ : 0 < β) (ht : 0 < t') {σ α Bp : ℝ} (hσ : 0 < σ)
    (hBp : 0 < Bp) (hB : 2 * ‖cellPair S‖ ^ 2 ≤ Bp)
    (hord : σ ^ 2 ≤ (gibbs β (hamGen S t' 0 (0 : Bond d L → ℝ))
      (meanField S d L * meanField S d L)).re)
    (hz : 1 / 2 ≤ fluxRatio S d L β t' (L * α))
    (hz1 : 1 - fluxRatio S d L β t' (L * α) ≤ (σ ^ 2 / (24 * Bp)) ^ 2)
    (hθ : |L * α| ≤ σ ^ 2 / (12 * Bp)) (hLB : 12 * Bp / σ ^ 2 ≤ L) :
    σ ^ 2 / 2 ≤ (gibbs β (hamTwist S d L t' α) (meanField S d L * meanField S d L)).re := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hsurv := order_survives (d := d) S hL hL4 hβ ht (L * α) hz
  rw [mul_div_cancel_left₀ α hLpos.ne'] at hsurv
  have h1 : Real.sqrt (1 - fluxRatio S d L β t' (L * α)) ≤ σ ^ 2 / (24 * Bp) :=
    (Real.sqrt_le_sqrt hz1).trans_eq (Real.sqrt_sq (by positivity))
  have h2 : 2 / (L : ℝ) ≤ σ ^ 2 / (6 * Bp) := by
    rw [div_le_iff₀ (by positivity)] at hLB
    rw [div_le_div_iff₀ hLpos (by positivity)]
    linarith
  have h4 : 2 * ‖cellPair S‖ ^ 2 * (4 * Real.sqrt (1 - fluxRatio S d L β t' (L * α)) +
      2 * |L * α| + 2 / L) ≤
        Bp * (4 * (σ ^ 2 / (24 * Bp)) + 2 * (σ ^ 2 / (12 * Bp)) + σ ^ 2 / (6 * Bp)) := by gcongr
  have h6 : Bp * (4 * (σ ^ 2 / (24 * Bp)) + 2 * (σ ^ 2 / (12 * Bp)) + σ ^ 2 / (6 * Bp)) =
      σ ^ 2 / 2 := by
    field_simp
    norm_num
  linarith

set_option maxHeartbeats 800000 in
-- one long chain of explicit constants
/-- **Steps 2 and 3.** There is a scale of the twist on which the free energy grows by more than the
temperature: the quotient of the partition functions is not close to one. -/
theorem exists_flux_scale {d : ℕ} [NeZero d] (hd : 2 ≤ d) {C : Type} [Fintype C] (κ : C → ℤˣ)
    {f : C → C → ℝ} (hf : f ≠ 0) (R : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ m₁ > 0, ∃ c₆ > 0, ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ S : CellData C, S.kappa = κ → S.f = f →
      cellNorm S ≤ R → ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L → ∀ β t' : ℝ, 0 < β → 0 < t' → t' ≤ 1 →
        σ ^ 2 ≤ (gibbs β (hamGen S t' 0 (0 : Bond d L → ℝ))
          (meanField S d L * meanField S d L)).re →
        K₀ ≤ L → K₀ / (L : ℝ) ^ d ≤ 1 / β → 1 / β ≤ 1 → 1 / β ≤ t' ^ 2 * (L : ℝ) ^ (d - 2) / K₀ →
          ∀ α : ℝ, m₁ * (1 / β) ≤ t' ^ 2 * (L : ℝ) ^ d * α ^ 2 →
            t' ^ 2 * (L : ℝ) ^ d * α ^ 2 ≤ 4 * m₁ * (1 / β) →
              c₆ ≤ 1 - fluxRatio S d L β t' (L * α) := by
  obtain ⟨s₀, hs₀, c₀, hc₀, K, hK, -, hsrc⟩ := exists_sources hd κ f R
  -- the constants
  set F₀ : ℝ := ∑ i : C, ∑ j : C, |f i j| with hF₀
  have hF₀pos : 0 < F₀ := by
    have h0 : 0 ≤ F₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    refine lt_of_le_of_ne h0 fun h => hf ?_
    funext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => abs_nonneg _).1 h.symm i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg _).1 h1 j
      (Finset.mem_univ j)
    exact abs_eq_zero.1 h2
  set P : CellOp C := ∑ i : C, ∑ j : C, (f i j : ℂ) •
    (ann (⟨0, i, Spin.up⟩ : Mode 0 1 C) * ann (⟨0, j, Spin.down⟩ : Mode 0 1 C)) with hP
  set B₀ : ℝ := 1 + ‖P + Pᴴ‖ with hB₀
  have hB₀pos : 0 < B₀ := by positivity
  set Cc : ℝ := 4 * |R| * B₀ ^ 2 + d * (4 * (4 * Fintype.card C) * (2 * B₀) ^ 2) with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  set s₁ : ℝ := min s₀ (min (1 / 2) (σ / (8 * K))) with hs₁
  have hs₁pos : 0 < s₁ := by positivity
  set c₅ : ℝ := s₁ * σ ^ 2 / (2048 * K * F₀ ^ 2) with hc₅
  have hc₅pos : 0 < c₅ := by positivity
  set C₂ : ℝ := Cc / σ ^ 2 + 5 with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set m₁ : ℝ := (C₂ + 1) / c₅ with hm₁
  have hm₁pos : 0 < m₁ := by positivity
  set Bp : ℝ := 2 * ‖P‖ ^ 2 + 1 with hBp
  have hBppos : 0 < Bp := by positivity
  set ε₀ : ℝ := min (1 / 2) ((σ ^ 2 / (24 * Bp)) ^ 2) with hε₀
  have hε₀pos : 0 < ε₀ := by positivity
  set θ₀ : ℝ := σ ^ 2 / (12 * Bp) with hθ₀
  have hθ₀pos : 0 < θ₀ := by positivity
  set η : ℝ := min (min 1 (σ / (2 * B₀))) (min (8 * F₀ ^ 2 * K * c₀ / (σ * m₁))
    (1024 * F₀ ^ 4 * K ^ 2 * c₀ / (σ ^ 2 * m₁))) with hη
  have hηpos : 0 < η := by positivity
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hηB : η ≤ σ / (2 * B₀) := (min_le_left _ _).trans (min_le_right _ _)
  have hηc1 : η ≤ 8 * F₀ ^ 2 * K * c₀ / (σ * m₁) := (min_le_right _ _).trans (min_le_left _ _)
  have hηc2 : η ≤ 1024 * F₀ ^ 4 * K ^ 2 * c₀ / (σ ^ 2 * m₁) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hexp : 0 < 1 - Real.exp (-η ^ 2) := by
    have h1 : -η ^ 2 < 0 := by
      rw [neg_lt_zero]
      positivity
    have h2 := Real.exp_lt_exp.2 h1
    rw [Real.exp_zero] at h2
    linarith
  set K₀ : ℝ := 1 + 4 * m₁ / θ₀ ^ 2 + 12 * Bp / σ ^ 2 + 4 * m₁ with hK₀
  have hK₀a : 0 ≤ 4 * m₁ / θ₀ ^ 2 := by positivity
  have hK₀b : 0 ≤ 12 * Bp / σ ^ 2 := by positivity
  have hK₀1 : 1 ≤ K₀ := by linarith
  have hK₀pos : 0 < K₀ := by linarith
  refine ⟨m₁, hm₁pos, min ε₀ (1 - Real.exp (-η ^ 2)), lt_min hε₀pos hexp, K₀, hK₀1, ?_⟩
  intro S hSκ hSf hSR L _ hL4 hL β t' hβ ht ht1 hord hKL hKN hT1 hTL α hα1 hα2
  have hN := volume_pos d L
  set N : ℝ := (L : ℝ) ^ d with hNdef
  set T : ℝ := 1 / β with hT
  have hTpos : 0 < T := by positivity
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have ht2 : 0 < t' ^ 2 := by positivity
  have ht21 : t' ^ 2 ≤ 1 := pow_le_one₀ ht.le ht1
  have hcP : cellPair S = P := by rw [cellPair, hSf]
  have hNT : 1 / N ≤ T := le_trans (by gcongr) hKN
  -- the angle is small
  have hθ : (L * α) ^ 2 ≤ 4 * m₁ / K₀ := by
    have hsplit : N = (L : ℝ) ^ 2 * (L : ℝ) ^ (d - 2) := by
      rw [hNdef, ← pow_add]
      congr 1
      omega
    have hq : 0 < t' ^ 2 * (L : ℝ) ^ (d - 2) := by positivity
    have h1 : t' ^ 2 * (L : ℝ) ^ (d - 2) * (L * α) ^ 2 ≤
        t' ^ 2 * (L : ℝ) ^ (d - 2) * (4 * m₁ / K₀) := by
      calc t' ^ 2 * (L : ℝ) ^ (d - 2) * (L * α) ^ 2 = t' ^ 2 * N * α ^ 2 := by
            rw [hsplit]
            ring
        _ ≤ 4 * m₁ * T := hα2
        _ ≤ 4 * m₁ * (t' ^ 2 * (L : ℝ) ^ (d - 2) / K₀) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h1 hq
  have hθ1 : |L * α| ≤ θ₀ := by
    refine abs_le_of_sq_le_sq (hθ.trans ?_) hθ₀pos.le
    rw [div_le_iff₀ hK₀pos]
    have h1 : 4 * m₁ / θ₀ ^ 2 ≤ K₀ := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hα : |α| ≤ 1 := by
    have h1 : (L * α) ^ 2 ≤ 1 ^ 2 := by
      refine hθ.trans ?_
      rw [div_le_iff₀ hK₀pos]
      linarith
    have h2 : |L * α| ≤ 1 := abs_le_of_sq_le_sq h1 zero_le_one
    rw [abs_mul, abs_of_pos hLpos] at h2
    have h3 : (1 : ℝ) ≤ L := by linarith
    nlinarith [abs_nonneg α]
  by_cases hcase : 1 - fluxRatio S d L β t' (L * α) ≤ ε₀
  swap
  · exact (min_le_left _ _).trans (not_le.1 hcase).le
  refine (min_le_right _ _).trans ?_
  -- the order survives
  have hεh : ε₀ ≤ 1 / 2 := min_le_left _ _
  have hσlow := survive_half S hL hL4 hβ ht hσ hBppos (by rw [hcP]; linarith) hord
    (by linarith) (hcase.trans (min_le_right _ _)) hθ1 (by linarith)
  set H := hamTwist S d L t' α with hH
  have hHh : H.IsHermitian := hamGen_isHermitian _ _ _ _
  set σ' := Real.sqrt (gibbs β H (meanField S d L * meanField S d L)).re with hσ'
  have hσ'low : σ ^ 2 / 2 ≤ (gibbs β H (meanField S d L * meanField S d L)).re := hσlow
  have hσ'sq : σ' ^ 2 = (gibbs β H (meanField S d L * meanField S d L)).re :=
    Real.sq_sqrt (le_trans (by positivity) hσ'low)
  have hσ'pos : 0 < σ' := Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) hσ'low)
  have hσ'half : σ / 2 ≤ σ' := by
    refine le_of_sq_le_sq ?_ hσ'pos.le
    rw [hσ'sq]
    nlinarith [sq_nonneg σ]
  -- the windows
  have hβ1 : 1 ≤ β := by
    rw [hT, div_le_one hβ] at hT1
    exact hT1
  have hs₁half : s₁ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨n, hn2, hsle, hsge, hns⟩ := exists_window hs₁pos (by linarith : 2 * s₁ ≤ β)
  set s : ℝ := β / n with hs
  have hspos : 0 < s := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hsσ : 8 * K * s ≤ σ := by
    have h1 : s ≤ σ / (8 * K) := hsle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨q, -, -, -, hq⟩ := hsrc S hSκ hSf hSR s hspos (hsle.trans (min_le_left _ _))
  obtain ⟨p, hp, hcomm, -, hgain⟩ := hq L hL hL4 t' 0 0 α ht ht1 le_rfl zero_le_one (by simp)
  have hfS : fSum S = F₀ := by rw [fSum, hSf]
  set l : ℝ := t' / (4 * s * F₀) with hl
  have hlpos : 0 < l := by positivity
  set z := Real.sin α with hz
  have hzα : z ^ 2 ≤ α ^ 2 := by
    have := Real.abs_sin_le_abs (x := α)
    exact sq_le_sq.2 this
  set y : ℝ := l * s ^ 2 * η * σ / (4 * K) * z with hy
  have hm : t' ^ 2 * N * z ^ 2 ≤ 4 * m₁ := by
    calc t' ^ 2 * N * z ^ 2 ≤ t' ^ 2 * N * α ^ 2 := by gcongr
      _ ≤ 4 * m₁ * T := hα2
      _ ≤ 4 * m₁ * 1 := by gcongr
      _ = _ := mul_one _
  have hg := (hgain n hn2).2.2 (Real.pi / 2) Finset.univ (fun _ => y) (by simp)
  have hsc : srcCoeff (L := L) (Real.pi / 2) α (fun _ => y) =
      fun _ => ((2 * z * y : ℝ) : ℂ) := funext fun r => srcCoeff_uniform α y r
  simp only [hsc, Finset.sum_const, nsmul_eq_mul, card_torus, hfS] at hg
  have hcond1 : l * s ^ 2 * (N * ‖((2 * z * y : ℝ) : ℂ)‖) ≤ c₀ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact cond_one_real ht hspos hs1 hF₀pos hK hσ hηpos hm₁pos hN hηc1 hm
  have hcond2 : l ^ 2 * s ^ 4 * (N * y ^ 2) ≤ c₀ :=
    cond_two_real ht ht1 hspos hs1 hF₀pos hK hσ hηpos hη1 hm₁pos hN hηc2 hm
  have hg' := hg hcond1 hcond2
  rw [hns, shift_zero, div_self hN.ne', one_mul, srcOp_uniform, smul_smul, ← Complex.ofReal_mul]
    at hg'
  have hHdef : hamGen S t' 0 (twist d L α) = H := rfl
  rw [hHdef] at hg'
  -- the trial state
  have hv : 0 ≤ l / s * (2 * z * y) := by
    have h1 : 2 * z * y = z ^ 2 * (l * s ^ 2 * η * σ / (2 * K)) := by
      rw [hy]
      field_simp
      ring
    rw [h1]
    positivity
  have hηO : η * ‖meanField S d L‖ ≤ σ' := by
    have h1 := norm_meanField_le (d := d) (L := L) S
    rw [hcP] at h1
    have h2 : ‖meanField S d L‖ ≤ B₀ := by linarith
    calc η * ‖meanField S d L‖ ≤ σ / (2 * B₀) * B₀ := by gcongr
      _ = σ / 2 := by field_simp
      _ ≤ σ' := hσ'half
  have htrial := source_le_trial S t' α hTpos.le hηpos hη1 hσ'pos (by
    rw [hσ'sq, ← thermal_eq_gibbs hβ]) hηO hspos hK hv (by linarith) p hp
    fun x => rot_of_totalNum (hcomm rfl x)
  have hcC : commConst S d t' ≤ Cc := by
    unfold commConst
    rw [hcP, hCc]
    have h1 : cellNorm S ≤ |R| := hSR.trans (le_abs_self R)
    have h2 : ‖P + Pᴴ‖ ≤ B₀ := by linarith
    have h3 : |t'| ≤ 1 := by rwa [abs_of_pos ht]
    refine add_le_add (by gcongr) ?_
    calc |t'| * d * (4 * (4 * Fintype.card C) * (2 * ‖P + Pᴴ‖) ^ 2) ≤
          1 * d * (4 * (4 * Fintype.card C) * (2 * B₀) ^ 2) := by gcongr
      _ = _ := by rw [one_mul]
  have hcC' : η ^ 2 / (2 * σ' ^ 2) * (commConst S d t' / N) ≤
      η ^ 2 / (2 * σ' ^ 2) * (Cc / N) := by gcongr
  set D := freeEnergyAt (1 / β) H - freeEnergyAt (1 / β) (hamGen S t' 0 (0 : Bond d L → ℝ)) with hD
  have hreal := gain_no_field_real (z := z) (l := l) (D := D) hspos hK hσ (by
    rw [hσ'sq]
    exact hσ'low) hσ'pos hsσ hηpos hN hCc0 hNT (by
      intro v hvdef
      rw [← hy] at hvdef
      rw [hvdef, ← hy]
      linarith)
  have hgrow := growth_real (t := t') (z := z) hspos hs₁pos hsge hF₀pos hK hσ hN hc₅ hm₁ hα1
    (sq_div_four_le_sin_sq hα)
  have hDlow : η ^ 2 * T ≤ D := by
    refine le_trans ?_ hreal
    gcongr
    linarith
  rw [hD, hH, freeEnergy_flux S hβ, ← hT] at hDlow
  have hzpos := fluxRatio_pos (d := d) (L := L) S β t' (L * α)
  have hlog : Real.log (fluxRatio S d L β t' (L * α)) ≤ -η ^ 2 := by
    have h1 : T * Real.log (fluxRatio S d L β t' (L * α)) ≤ T * -η ^ 2 := by linarith
    exact le_of_mul_le_mul_left h1 hTpos
  have := (Real.log_le_iff_le_exp hzpos).1 hlog
  linarith

end Survive

open Survive

/-- **Theorem 1.2 (b).** -/
theorem stiffness_no_field {d : ℕ} [NeZero d] (hd : 2 ≤ d) {C : Type} [Fintype C] (κ : C → ℤˣ)
    (f : C → C → ℝ) (R : ℝ) (σ : ℝ) (hσ : 0 < σ) :
    ∃ c > 0, ∃ K : ℝ, 0 < K ∧ ∀ S : CellData C, S.kappa = κ → S.f = f → cellNorm S ≤ R →
      ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L → ∀ β t' : ℝ, 0 < β → 0 < t' → t' ≤ 1 →
        σ ^ 2 ≤ (gibbs β (hamiltonian S t' 0 (0 : Torus d L → ℝ))
          (meanField S d L * meanField S d L)).re →
        K ≤ L → K / cellCount d L ≤ 1 / β → 1 / β ≤ 1 → 1 / β ≤ t' ^ 2 * (L : ℝ) ^ (d - 2) / K →
          c * t' ^ 2 ≤ stiffness S d L β t' 0 := by
  by_cases hf : f = 0
  · refine ⟨1, one_pos, 1, one_pos, fun S _ hSf => ?_⟩
    exact absurd (hSf.trans hf) S.f_ne_zero
  obtain ⟨m₁, hm₁, c₆, hc₆, K₀, hK₀, hscale⟩ := exists_flux_scale hd κ hf R hσ
  refine ⟨c₆ / (2 * m₁), by positivity, K₀, by linarith, ?_⟩
  intro S hSκ hSf hSR L _ hL4 hL β t' hβ ht ht1 hord hKL hKN hT1 hTL
  have hN := volume_pos d L
  set N : ℝ := (L : ℝ) ^ d with hNdef
  have hham : hamiltonian S t' 0 (0 : Torus d L → ℝ) = hamGen S t' 0 (0 : Bond d L → ℝ) := by
    rw [← twist_zero, hamGen_twist]
    rfl
  rw [hham] at hord
  have hlow := hscale S hSκ hSf hSR L hL4 hL β t' hβ ht ht1 hord hKL hKN hT1 hTL
  set T : ℝ := 1 / β with hT
  have hTpos : 0 < T := by positivity
  have ht2 : 0 < t' ^ 2 := by positivity
  have hkey : ∀ᶠ α in 𝓝 (0 : ℝ), c₆ * t' ^ 2 * N / (4 * m₁) * α ^ 2 ≤
      freeEnergy S β t' 0 (fun _ : Torus d L => α) - freeEnergy S β t' 0 fun _ : Torus d L => 0 := by
    have h1 : Continuous fun α : ℝ => t' ^ 2 * N * α ^ 2 := by fun_prop
    have h2 : ∀ᶠ α in 𝓝 (0 : ℝ), t' ^ 2 * N * α ^ 2 ≤ m₁ * T :=
      h1.continuousAt.eventually_le_const (by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        positivity)
    filter_upwards [h2] with α hα
    rcases eq_or_ne α 0 with rfl | hα0
    · simp
    have hαsq : 0 < α ^ 2 := by positivity
    have hq : 0 < t' ^ 2 * N * α ^ 2 := by positivity
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ((one_le_div hq).2 hα) (by norm_num : (1 : ℝ) < 4)
    rw [le_div_iff₀ hq] at hn1
    rw [div_lt_iff₀ hq] at hn2
    set j := n + 1 with hj
    have hsq : (2 ^ j * α) ^ 2 = 4 ^ j * α ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
      norm_num
    have h4j : (0 : ℝ) < 4 ^ j := by positivity
    have hup : 4 ^ j * (t' ^ 2 * N * α ^ 2) ≤ 4 * m₁ * T := by
      rw [hj, pow_succ]
      linarith
    have h3 := hlow (2 ^ j * α) (by rw [hsq]; linarith) (by rw [hsq]; linarith)
    have h4 := fluxRatio_doubling_pow (d := d) S hL hL4 hβ ht (L * α) j
    rw [show (L : ℝ) * (2 ^ j * α) = 2 ^ j * (L * α) by ring] at h3
    have h5 : c₆ * (t' ^ 2 * N * α ^ 2) / (4 * m₁ * T) ≤
        1 - fluxRatio S d L β t' (L * α) := by
      rw [div_le_iff₀ (by positivity)]
      have h6 : 0 ≤ 1 - fluxRatio S d L β t' (L * α) :=
        sub_nonneg.2 (fluxRatio_le_one S hL hL4 β t' _)
      calc c₆ * (t' ^ 2 * N * α ^ 2) ≤
            4 ^ j * (1 - fluxRatio S d L β t' (L * α)) * (t' ^ 2 * N * α ^ 2) := by
            gcongr
            exact h3.trans h4
        _ = (1 - fluxRatio S d L β t' (L * α)) * (4 ^ j * (t' ^ 2 * N * α ^ 2)) := by ring
        _ ≤ _ := by gcongr
    have hzpos := fluxRatio_pos (d := d) (L := L) S β t' (L * α)
    have h7 := Real.log_le_sub_one_of_pos hzpos
    have h8 := freeEnergy_flux (d := d) (L := L) S hβ t' α
    have h9 : ∀ α : ℝ, freeEnergy S β t' 0 (fun _ : Torus d L => α) =
        freeEnergyAt (1 / β) (hamTwist S d L t' α) := fun α => by
      rw [← freeEnergyAt_eq S hβ, ← hamGen_twist]
      rfl
    have h10 : hamGen S t' 0 (0 : Bond d L → ℝ) = hamTwist S d L t' 0 := by
      rw [hamTwist, twist_zero]
    rw [h9, h9, ← h10, h8, ← hT]
    calc c₆ * t' ^ 2 * N / (4 * m₁) * α ^ 2 =
          T * (c₆ * (t' ^ 2 * N * α ^ 2) / (4 * m₁ * T)) := by
          field_simp
      _ ≤ T * (1 - fluxRatio S d L β t' (L * α)) := by gcongr
      _ ≤ T * -Real.log (fluxRatio S d L β t' (L * α)) := by
        gcongr
        linarith
      _ = _ := by ring
  refine le_trans (le_of_eq ?_) (stiffness_ge S hkey)
  rw [← hNdef]
  field_simp
  norm_num

end MeissnerFlux
