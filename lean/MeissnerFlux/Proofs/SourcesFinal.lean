-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SourcesFourier
public import MeissnerFlux.Proofs.SourcesField

/-!
# The operators `p_x` and `q` and the free energies
-/

@[expose] public section

namespace MeissnerFlux.Src

open scoped Matrix Matrix.Norms.L2Operator Topology

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-! ### The operator of one cell -/

theorem tendsto_bound {s K : ℝ} (a b : ℝ) :
    Filter.Tendsto (fun M : ℕ => a * (b + s ^ 2 * K ^ 2 / M)) 𝒰 (𝓝 (a * b)) := by
  have h1 : Filter.Tendsto (fun M : ℕ => a * (b + s ^ 2 * K ^ 2 * (1 / M))) 𝒰
      (𝓝 (a * (b + s ^ 2 * K ^ 2 * 0))) :=
    (tendsto_const_nhds.add (tendsto_one_div.const_mul _)).const_mul _
  rw [mul_zero, add_zero] at h1
  refine h1.congr fun M => ?_
  rw [mul_one_div]

theorem inv_nat_le_one {M : ℕ} (hM : 0 < M) (r : ℝ) (hr : 0 ≤ r) : r / M ≤ r :=
  div_le_self hr (by exact_mod_cast hM)

theorem exists_qlim (S : CellData C) {R₀ s K : ℝ} (hR : cellNorm S ≤ R₀) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hK1 : 1 ≤ K) (hK2 : Real.exp (2 * R₀) ≤ K) (hK3 : Real.exp (2 * R₀) * (2 * R₀) ≤ K) :
    ∃ q : CellOp C, Filter.Tendsto (fun M => qM S s M) 𝒰 (𝓝 q) ∧
      cellNum C * q - q * cellNum C = (-2 : ℂ) • q ∧ q.map (starRingEnd ℂ) = q ∧
      ‖q - ((s ^ 2 : ℝ) : ℂ) • cellPair S‖ ≤ fSum S * (s ^ 2 * (2 * K * (K * s))) := by
  have hF := fSum_nonneg S
  have hb := fun (M : ℕ) (hM : 0 < M) => norm_qM_sub_le S hR hM hs hs1 hK1 hK2 hK3
  obtain ⟨q, hq⟩ := exists_lim (fun M => qM S s M) (‖((s ^ 2 : ℝ) : ℂ) • cellPair S‖ +
    fSum S * (s ^ 2 * (2 * K * (K * s)) + s ^ 2 * K ^ 2)) (by
      intro M hM
      have h1 := hb M hM
      have h2 := norm_le_norm_add_norm_sub' (qM S s M) (((s ^ 2 : ℝ) : ℂ) • cellPair S)
      have h3 := mul_le_mul_of_nonneg_left (add_le_add_right
        (inv_nat_le_one hM (s ^ 2 * K ^ 2) (by positivity)) (s ^ 2 * (2 * K * (K * s)))) hF
      linarith)
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique ((hq.const_mul (cellNum C)).sub (hq.mul_const (cellNum C)))
      ((hq.const_smul (-2 : ℂ)).congr fun M => ?_)
    exact (qM_charge S s M).symm
  · have hct : Continuous fun X : CellOp C => X.map (starRingEnd ℂ) :=
      continuous_id.matrix_map Complex.continuous_conj
    refine tendsto_nhds_unique ((hct.tendsto q).comp hq) (hq.congr fun M => ?_)
    exact (isReal_qM S s M).symm
  · refine le_of_tendsto_of_tendsto (hq.sub_const _).norm (tendsto_bound (s := s) (K := K) _ _) ?_
    filter_upwards [eventually_pos] with M hM
    exact hb M hM

/-! ### The operators of the lattice -/

theorem exists_plim (S : CellData C) {H : Op (Mode d L C)} {s K : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K)
    (h1 : ∀ (M : ℕ) (τ : Fin M) (l : PLetter d L C), ‖evo H (tm s τ) (letterOp l)‖ ≤ K)
    (h2 : ∀ (M : ℕ) (τ : Fin M) (l : PLetter d L C),
      ‖evo H (tm s τ) (letterOp l) - letterOp l‖ ≤ K * s) :
    ∃ p : Torus d L → Op (Mode d L C), IsPairLimit S H s p ∧
      ∀ x, ‖p x - ((s ^ 2 : ℝ) : ℂ) • ((eps x : ℤ) : ℂ) • pairOp S x‖ ≤
        fSum S * (s ^ 2 * (2 * K * (K * s))) := by
  have hF := fSum_nonneg S
  have hb : ∀ (M : ℕ) (_ : 0 < M) (x : Torus d L), ‖((eps x : ℤ) : ℂ) • psum S H s M x false -
      ((s ^ 2 : ℝ) : ℂ) • ((eps x : ℤ) : ℂ) • pairOp S x‖ ≤
        fSum S * (s ^ 2 * (2 * K * (K * s)) + s ^ 2 * K ^ 2 / M) := by
    intro M hM x
    have h3 := norm_psum_sub_le S hs hM hK (h1 M) (h2 M) x false
    rw [smul_comm, ← smul_sub, norm_unit_smul]
    exact h3
  have hex : ∀ x, ∃ Y, Filter.Tendsto (fun M : ℕ => ((eps x : ℤ) : ℂ) • psum S H s M x false) 𝒰
      (𝓝 Y) := by
    intro x
    refine exists_lim _ (‖((s ^ 2 : ℝ) : ℂ) • ((eps x : ℤ) : ℂ) • pairOp S x‖ +
      fSum S * (s ^ 2 * (2 * K * (K * s)) + s ^ 2 * K ^ 2)) fun M hM => ?_
    have h3 := hb M hM x
    have h4 := norm_le_norm_add_norm_sub' (((eps x : ℤ) : ℂ) • psum S H s M x false)
      (((s ^ 2 : ℝ) : ℂ) • ((eps x : ℤ) : ℂ) • pairOp S x)
    have h5 := mul_le_mul_of_nonneg_left (add_le_add_right
      (inv_nat_le_one hM (s ^ 2 * K ^ 2) (by positivity)) (s ^ 2 * (2 * K * (K * s)))) hF
    linarith
  choose p hp using hex
  refine ⟨p, hp, fun x => ?_⟩
  refine le_of_tendsto_of_tendsto ((hp x).sub_const _).norm (tendsto_bound (s := s) (K := K) _ _) ?_
  filter_upwards [eventually_pos] with M hM
  exact hb M hM x

theorem plim_charge {S : CellData C} {H : Op (Mode d L C)} {s : ℝ}
    {p : Torus d L → Op (Mode d L C)} (hp : IsPairLimit S H s p)
    (hH : Commute (totalNum d L C) H) (x : Torus d L) :
    totalNum d L C * p x - p x * totalNum d L C = (-2 : ℂ) • p x := by
  refine tendsto_nhds_unique (((hp x).const_mul (totalNum d L C)).sub
    ((hp x).mul_const (totalNum d L C))) (((hp x).const_smul (-2 : ℂ)).congr fun M => ?_)
  have h := psum_charge S hH s M x
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, h, smul_comm]

/-- Without hopping, field and shift `p_x + p_x†` is the image of the operator of one cell. -/
theorem plim_sub_cell_le (S : CellData C) (μ : ℝ) {H : Op (Mode d L C)} (hHh : H.IsHermitian)
    {s K δ : ℝ} (hδ : 0 ≤ δ) (hB : ∀ M, 0 < M → LetterBounds H s M K)
    (h1 : ∀ (M : ℕ) (τ : Fin M) (l : PLetter d L C), ‖evo H (tm s τ) (letterOp l)‖ ≤ K)
    (h2 : ∀ (M : ℕ) (τ : Fin M) (l : PLetter d L C),
      ‖evo H (tm s τ) (letterOp l) - evo (cellHam S (lcell l)) (tm s τ) (letterOp l)‖ ≤ δ)
    {p : Torus d L → Op (Mode d L C)} (hp : IsPairLimit (S.shift μ) H s p) {q : CellOp C}
    (hq : Filter.Tendsto (fun M => qM S s M) 𝒰 (𝓝 q)) (x : Torus d L) :
    ‖p x + (p x)ᴴ - ((eps x : ℤ) : ℂ) • cellMap S x (q + qᴴ)‖ ≤
      2 * (fSum S * (s ^ 2 * (2 * (K + δ) * δ))) := by
  have hct : Continuous fun X : Op (Mode d L C) => Xᴴ := continuous_star
  have hctq : Continuous fun X : CellOp C => Xᴴ := continuous_star
  have hcm : Continuous fun X : CellOp C => cellMap S x X :=
    (cellMap S x).toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hlim := (((hp x).add ((hct.tendsto _).comp (hp x))).sub
    (((hcm.tendsto _).comp (hq.add ((hctq.tendsto _).comp hq))).const_smul
      (((eps x : ℤ) : ℂ)))).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_pos] with M hM
  simp only [Function.comp]
  set B := fSum S * (s ^ 2 * (2 * (K + δ) * δ)) with hBdef
  set P := ((eps x : ℤ) : ℂ) • psum (S.shift μ) H s M x false with hP
  set Q := ((eps x : ℤ) : ℂ) • cellMap S x (qM S s M) with hQ
  have hcmp : ∀ b, ‖psum (S.shift μ) H s M x b - psum S (cellHam S x) s M x b‖ ≤ B := by
    intro b
    exact norm_psum_sub_psum_le S hM hδ x (h1 M) (fun τ l hl => hl ▸ h2 M τ l) b
  have hreal : starRingEnd ℂ ((eps x : ℤ) : ℂ) = ((eps x : ℤ) : ℂ) := by simp
  have hQs : ((eps x : ℤ) : ℂ) • cellMap S x (qM S s M + (qM S s M)ᴴ) = Q + Qᴴ := by
    have h3 : cellMap S x (qM S s M)ᴴ = (cellMap S x (qM S s M))ᴴ := map_star (cellMap S x) _
    rw [map_add, h3, smul_add, hQ, Matrix.conjTranspose_smul]
    congr 2
    exact hreal.symm
  have hPs : Pᴴ = (((eps x : ℤ) : ℂ) * -1) • psum (S.shift μ) H s M x true := by
    have h3 := W_Q_conjTranspose (S.shift μ) hHh hM (hB M hM) x false
    rw [W_Q_eq_psum, W_Q_eq_psum] at h3
    have h4 : Pᴴ = ((eps x : ℤ) : ℂ) • (psum (S.shift μ) H s M x false)ᴴ := by
      rw [hP, Matrix.conjTranspose_smul]
      congr 1
    rw [h4]
    simpa using h3
  have hadj : ∀ D : Op (Mode d L C), ‖D‖ ≤ B → ‖D + Dᴴ‖ ≤ 2 * B := by
    intro D hD
    refine (norm_add_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    linarith
  rw [hQs]
  by_cases hx : eps x = 1
  · have h3 : P + Pᴴ - (Q + Qᴴ) = (P - Q) + (P - Q)ᴴ := by
      rw [Matrix.conjTranspose_sub]
      abel
    rw [h3]
    refine hadj _ ?_
    rw [hP, hQ, ← smul_sub, norm_unit_smul, cellMap_qM_even S hx]
    exact hcmp false
  · have h3 : P + Pᴴ - (Q + Qᴴ) = (Pᴴ - Q) + (Pᴴ - Q)ᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
      abel
    rw [h3]
    refine hadj _ ?_
    rw [hPs, hQ, cellMap_qM_odd S hx, mul_smul, neg_one_smul, ← smul_sub, norm_unit_smul,
      neg_sub_neg, norm_sub_rev]
    exact hcmp true

/-! ### Free energies -/

theorem freeEnergyAt_eq (H : Op (Mode d L C)) {β : ℝ} (hβ : 0 < β) :
    freeEnergyAt (1 / β) H = -(1 / β) * Real.log (reTr (ex H (-β))) := by
  unfold freeEnergyAt ex
  rw [ite_eq_right (by positivity), reTr_apply]
  congr 5
  push_cast
  rw [one_div_one_div]

/-- The logarithm of the bound for the field. -/
theorem free_energy_gain {H H₀ O : Op (Mode d L C)} (hH : H.IsHermitian) (hH₀ : H₀.IsHermitian)
    (hO : O.IsHermitian) {s lam a b r : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n)
    (h : Real.exp (-(n * a)) * reTr (NormedSpace.exp ((n : ℂ) • (((lam : ℝ) : ℂ) • O -
      ((s : ℝ) : ℂ) • H))) * Real.exp (-(n * b)) ≤ reTr (ex H (-(n * s))) *
        (reTr (ex H₀ (-(n * s))) / reTr (ex H (-(n * s)))) ^ r) :
    freeEnergyAt (1 / (n * s)) H - freeEnergyAt (1 / (n * s)) (H - ((lam / s : ℝ) : ℂ) • O) ≤
      1 / s * (a + b) +
        r * (freeEnergyAt (1 / (n * s)) H - freeEnergyAt (1 / (n * s)) H₀) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hβ : 0 < n * s := by positivity
  have hZ : 0 < reTr (ex H (-(n * s))) := trace_exp_pos (IsHermitian.real_smul_complex hH _)
  have hZ₀ : 0 < reTr (ex H₀ (-(n * s))) := trace_exp_pos (IsHermitian.real_smul_complex hH₀ _)
  have hH' : (H - ((lam / s : ℝ) : ℂ) • O).IsHermitian :=
    hH.sub (IsHermitian.real_smul_complex hO _)
  have hZ' : 0 < reTr (ex (H - ((lam / s : ℝ) : ℂ) • O) (-(n * s))) :=
    trace_exp_pos (IsHermitian.real_smul_complex hH' _)
  have hexp : NormedSpace.exp ((n : ℂ) • (((lam : ℝ) : ℂ) • O - ((s : ℝ) : ℂ) • H)) =
      ex (H - ((lam / s : ℝ) : ℂ) • O) (-(n * s)) := by
    unfold ex
    congr 1
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
    have e1 : (((-(n * s) : ℝ)) : ℂ) * ((lam / s : ℝ) : ℂ) = -((n : ℂ) * (lam : ℝ)) := by
      push_cast
      field_simp
    have e2 : (((-(n * s) : ℝ)) : ℂ) = -((n : ℂ) * (s : ℝ)) := by
      push_cast
      ring
    rw [e1, e2, neg_smul, neg_smul]
    abel
  rw [hexp] at h
  set Z := reTr (ex H (-(n * s)))
  set Z₀ := reTr (ex H₀ (-(n * s)))
  set Z' := reTr (ex (H - ((lam / s : ℝ) : ℂ) • O) (-(n * s)))
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hZ'.ne',
    Real.log_exp, Real.log_exp, Real.log_mul hZ.ne' (by positivity),
    Real.log_rpow (by positivity), Real.log_div hZ₀.ne' hZ.ne'] at hlog
  rw [freeEnergyAt_eq _ hβ, freeEnergyAt_eq _ hβ, freeEnergyAt_eq _ hβ]
  have h1 : Real.log Z' - Real.log Z ≤ n * (a + b) + r * (Real.log Z₀ - Real.log Z) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (n * s) by positivity)
  have h3 : 1 / (n * s) * (n * (a + b)) = 1 / s * (a + b) := by field_simp
  calc _ = 1 / (n * s) * (Real.log Z' - Real.log Z) := by ring
    _ ≤ 1 / (n * s) * (n * (a + b) + r * (Real.log Z₀ - Real.log Z)) := h2
    _ = 1 / (n * s) * (n * (a + b)) + r * (1 / (n * s) * (Real.log Z₀ - Real.log Z)) := by ring
    _ = _ := by
        rw [h3]
        ring

/-! ### Wave vectors -/

omit [NeZero d] in
theorem cos_term_nonneg (k : Torus d L) (j : Fin d) :
    0 ≤ 2 - 2 * Real.cos (2 * Real.pi / L * (k j).val) := by
  linarith [Real.cos_le_one (2 * Real.pi / L * (k j).val)]

omit [NeZero d] in
theorem cos_term_pos (k : Torus d L) {j : Fin d} (hj : k j ≠ 0) :
    0 < 2 - 2 * Real.cos (2 * Real.pi / L * (k j).val) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have h1 : (0 : ℝ) < (k j).val := by
    exact_mod_cast Nat.pos_of_ne_zero fun h => hj ((ZMod.val_eq_zero (k j)).1 h)
  have h2 : ((k j).val : ℝ) < L := by exact_mod_cast ZMod.val_lt (k j)
  have hpi := Real.pi_pos
  have h3 : 0 < 2 * Real.pi / L * (k j).val := by positivity
  have h4 : 2 * Real.pi / L * (k j).val < 2 * Real.pi := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
    exact mul_lt_mul_of_pos_left h2 (by positivity)
  have h5 : Real.cos (2 * Real.pi / L * (k j).val) ≠ 1 := fun h =>
    h3.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h4).1 h)
  have h6 := lt_of_le_of_ne (Real.cos_le_one _) h5
  linarith

omit [NeZero d] in
theorem sum_cos_pos (k : Torus d L) (D : Finset (Fin d)) {j : Fin d} (hjD : j ∈ D) (hj : k j ≠ 0) :
    0 < ∑ j ∈ D, (2 - 2 * Real.cos (2 * Real.pi / L * (k j).val)) :=
  Finset.sum_pos' (fun j _ => cos_term_nonneg k j) ⟨j, hjD, cos_term_pos k hj⟩

end MeissnerFlux.Src
