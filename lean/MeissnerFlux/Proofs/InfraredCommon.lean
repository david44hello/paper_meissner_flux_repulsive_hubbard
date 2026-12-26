-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.InfraredEnergy
public import MeissnerFlux.Proofs.InfraredComm
public import MeissnerFlux.Proofs.LatticeSums

/-!
# The infrared bound at positive temperatures, for one wave vector and for sums (Section 6)
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

namespace IR

open scoped Matrix Matrix.Norms.L2Operator

/-- The inequality for the weight `ϱ²` of one wave vector, `r = e^{-1/2}`. -/
theorem scalar_bound {a₀ ϱ r t T c₁ K x y z τ v c R Q : ℝ} (ha : 0 < a₀) (hϱ : 0 ≤ ϱ) (ht : 0 < t)
    (hr : 0 ≤ r) (hT : 0 ≤ T) (hc₁ : 0 ≤ c₁) (hK : 0 ≤ K)
    (h : a₀ * ϱ ^ 2 ≤ Real.sqrt R * Real.sqrt Q + τ * v + ϱ * (x + y + z) + c)
    (hR : R ≤ c₁ * t ^ 2 + 6 * T * ϱ ^ 2) (hQ : Q ≤ K * r ^ 2 / t ^ 2) :
    ϱ ^ 2 ≤ 2 / a₀ * (Real.sqrt (c₁ * K) * r + 6 * K / a₀ * (T / t ^ 2 * r ^ 2) +
      (τ ^ 2 / t + t * v ^ 2) / 2 + c + 3 / a₀ * (x ^ 2 + y ^ 2 + z ^ 2)) := by
  -- the first product
  have h1 : Real.sqrt R ≤ Real.sqrt c₁ * t + Real.sqrt (6 * T) * ϱ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hR.trans ?_⟩
    have p1 := Real.sq_sqrt hc₁
    have p2 := Real.sq_sqrt (by positivity : 0 ≤ 6 * T)
    have p3 : 0 ≤ Real.sqrt c₁ * t * (Real.sqrt (6 * T) * ϱ) := by positivity
    calc c₁ * t ^ 2 + 6 * T * ϱ ^ 2 =
          (Real.sqrt c₁ * t) ^ 2 + (Real.sqrt (6 * T) * ϱ) ^ 2 := by rw [mul_pow, mul_pow, p1, p2]
      _ ≤ _ := by nlinarith
  have h2 : Real.sqrt Q ≤ Real.sqrt K * (r / t) := by
    refine (Real.sqrt_le_sqrt hQ).trans (le_of_eq ?_)
    rw [mul_div_assoc, ← div_pow, Real.sqrt_mul hK, Real.sqrt_sq (by positivity)]
  have h3 : Real.sqrt R * Real.sqrt Q ≤
      Real.sqrt (c₁ * K) * r + Real.sqrt (6 * T) * Real.sqrt K * (r / t) * ϱ := by
    refine (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hc₁]
    field_simp
  -- completing squares
  have sq1 : ∀ u : ℝ, u * ϱ ≤ a₀ / 4 * ϱ ^ 2 + u ^ 2 / a₀ := by
    intro u
    have h4 : a₀ / 4 * ϱ ^ 2 + u ^ 2 / a₀ - u * ϱ = (a₀ * ϱ / 2 - u) ^ 2 / a₀ := by
      field_simp
      ring
    have h5 : 0 ≤ (a₀ * ϱ / 2 - u) ^ 2 / a₀ := by positivity
    linarith
  have h4 := sq1 (Real.sqrt (6 * T) * Real.sqrt K * (r / t))
  have h5 : (Real.sqrt (6 * T) * Real.sqrt K * (r / t)) ^ 2 / a₀ =
      6 * K / a₀ * (T / t ^ 2 * r ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hK]
    field_simp
  have h6 := sq1 (x + y + z)
  have h7 : (x + y + z) ^ 2 / a₀ ≤ 3 / a₀ * (x ^ 2 + y ^ 2 + z ^ 2) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ ha.le
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
  have h8 : τ * v ≤ (τ ^ 2 / t + t * v ^ 2) / 2 := by
    have h9 : (τ ^ 2 / t + t * v ^ 2) / 2 - τ * v = (τ - t * v) ^ 2 / (2 * t) := by
      field_simp
      ring
    have h10 : 0 ≤ (τ - t * v) ^ 2 / (2 * t) := by positivity
    linarith
  rw [h5] at h4
  have h9 : a₀ / 2 * ϱ ^ 2 ≤ Real.sqrt (c₁ * K) * r + 6 * K / a₀ * (T / t ^ 2 * r ^ 2) +
      (τ ^ 2 / t + t * v ^ 2) / 2 + c + 3 / a₀ * (x ^ 2 + y ^ 2 + z ^ 2) := by
    linarith
  calc ϱ ^ 2 = 2 / a₀ * (a₀ / 2 * ϱ ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h9 (by positivity)

section Lattice

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] {S : CellData C}

/-- The bound for the weight of one wave vector. -/
theorem weight_one (G : GoodCell S) {H : Op (Mode d L C)} (hH : H.IsHermitian) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) {n : ℕ} (hn : 2 ≤ n) {D : CellOp C} {a a₀ η t c₁ K e : ℝ} (ha₀ : 0 < a₀)
    (ha : a₀ ≤ |a|) (ht : 0 < t) (hc₁ : 0 ≤ c₁) (hK : 0 ≤ K) (he : 0 < e)
    (hη : ∀ x : Torus d L, stateNorm (1 / (n * s)) H (excited G x) ≤ η)
    {ph Z : Torus d L → Op (Mode d L C)}
    (hph : ∀ x, ph x = (a : ℂ) • pairP G x + (exX G D x + exY G D x + Z x)) (k : Torus d L)
    (hdbl : (thermal (1 / (n * s)) H (dbl G k H)).re ≤ c₁ * t ^ 2)
    (hq : qForm H s n (fourierOp ph k) ≤ K / (t ^ 2 * e)) :
    stateNorm (1 / (n * s)) H (fourierOp (pairP G) k) ^ 2 ≤
      2 / a₀ * (Real.sqrt (2 * c₁ * K) * (Real.sqrt e)⁻¹ +
        6 * K / a₀ * (1 / (n * s) / t ^ 2 * e⁻¹) +
        (stateNorm (1 / (n * s)) H
            (fourierOp (fun x => H * pairP G x - pairP G x * H) k) ^ 2 / t +
          t * stateNorm (1 / (n * s)) H (fourierOp ph k) ^ 2) / 2 + ‖D‖ * ‖G.flip‖ * η +
        3 / a₀ * (stateNorm (1 / (n * s)) H (fourierOp (exX G D) k)ᴴ ^ 2 +
          stateNorm (1 / (n * s)) H (fourierOp (exY G D) k) ^ 2 +
          stateNorm (1 / (n * s)) H (fourierOp Z k) ^ 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr : (Real.sqrt e)⁻¹ ^ 2 = e⁻¹ := by rw [inv_pow, Real.sq_sqrt he.le]
  have hT0 : (0 : ℝ) ≤ 1 / (n * s) := by positivity
  set T : ℝ := 1 / (n * s) with hT
  set A := fourierOp (pairP G) k with hA
  have h1 := weight_le hH T G hη hph k
  have h2 := energy_split hH hs hn A (fourierOp ph k)
  rw [← hT] at h2
  have h3 : H * A - A * H = fourierOp (fun x => H * pairP G x - pairP G x * H) k :=
    fourierOp_comm_left H (pairP G) k
  have h4 : 2 * s * (thermal T H (Aᴴ * (H * A - A * H) - (H * A - A * H) * Aᴴ)).re +
      6 / n * stateNorm T H A ^ 2 ≤ 2 * c₁ * t ^ 2 + 6 * T * stateNorm T H A ^ 2 := by
    have h5 : (6 : ℝ) / n ≤ 6 * T := by
      rw [hT, mul_one_div]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      exact mul_le_of_le_one_right hn0.le hs1
    have h6 : 2 * s * (thermal T H (dbl G k H)).re ≤ 2 * c₁ * t ^ 2 := by
      have h7 : 0 ≤ c₁ * t ^ 2 := by positivity
      calc 2 * s * (thermal T H (dbl G k H)).re ≤ 2 * s * (c₁ * t ^ 2) :=
            mul_le_mul_of_nonneg_left hdbl (by positivity)
        _ ≤ 2 * 1 * (c₁ * t ^ 2) := by gcongr
        _ = _ := by ring
    exact add_le_add h6 (mul_le_mul_of_nonneg_right h5 (sq_nonneg _))
  have h5 : wForm H s n (fourierOp ph k) ≤ K * (Real.sqrt e)⁻¹ ^ 2 / t ^ 2 := by
    refine le_trans (show wForm H s n (fourierOp ph k) ≤ K / (t ^ 2 * e) from hq) (le_of_eq ?_)
    rw [hr]
    field_simp
  rw [h3] at h2 h4
  have hτ0 := stateNorm_nonneg T H (fourierOp (fun x => H * pairP G x - pairP G x * H) k)
  have hv0 := stateNorm_nonneg T H (fourierOp ph k)
  have h7 : a₀ * stateNorm T H A ^ 2 ≤ |a| * stateNorm T H A ^ 2 :=
    mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have h8 : s * stateNorm T H (fourierOp (fun x => H * pairP G x - pairP G x * H) k) *
      stateNorm T H (fourierOp ph k) ≤
      stateNorm T H (fourierOp (fun x => H * pairP G x - pairP G x * H) k) *
        stateNorm T H (fourierOp ph k) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hτ0 hs1) hv0
  have h9 := scalar_bound (x := stateNorm T H (fourierOp (exX G D) k)ᴴ)
    (y := stateNorm T H (fourierOp (exY G D) k)) (z := stateNorm T H (fourierOp Z k))
    (τ := stateNorm T H (fourierOp (fun x => H * pairP G x - pairP G x * H) k))
    (v := stateNorm T H (fourierOp ph k)) (c := ‖D‖ * ‖G.flip‖ * η)
    ha₀ (stateNorm_nonneg T H A) ht (inv_nonneg.2 (Real.sqrt_nonneg e)) hT0
    (by positivity : 0 ≤ 2 * c₁) hK (by linarith) h4 h5
  rwa [hr] at h9

/-- The sum over a set of wave vectors is at most the sum over all. -/
theorem mean_subset_le (𝒦 : Finset (Torus d L)) {f : Torus d L → ℝ} (hf : ∀ k, 0 ≤ f k) {b : ℝ}
    (hb : ((L : ℝ) ^ d)⁻¹ * ∑ k, f k ≤ b) : ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, f k ≤ b :=
  (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun k _ _ => hf k) (inv_nonneg.2 (volume_pos d L).le)).trans hb

theorem mean_const_le (𝒦 : Finset (Torus d L)) {b : ℝ} (hb : 0 ≤ b) :
    ((L : ℝ) ^ d)⁻¹ * ∑ _k ∈ 𝒦, b ≤ b := by
  refine mean_subset_le 𝒦 (fun _ => hb) (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, card_torus, ← mul_assoc,
    inv_mul_cancel₀ (volume_pos d L).ne', one_mul]

/-- The sum of the bounds for the wave vectors. -/
theorem sum_bound (𝒦 : Finset (Torus d L)) {w r₁ r₂ τ v x y z : Torus d L → ℝ}
    {A₁ A₂ A₃ A₄ c t b₁ b₂ b₃ b₄ b₅ : ℝ} (hA₃ : 0 ≤ A₃) (hA₄ : 0 ≤ A₄) (hc : 0 ≤ c) (ht : 0 < t)
    (h : ∀ k ∈ 𝒦, w k ≤ A₃ * (A₁ * r₁ k + A₂ * r₂ k + (τ k ^ 2 / t + t * v k ^ 2) / 2 + c +
      A₄ * (x k ^ 2 + y k ^ 2 + z k ^ 2)))
    (hτ : ((L : ℝ) ^ d)⁻¹ * ∑ k, τ k ^ 2 ≤ b₁) (hv : ((L : ℝ) ^ d)⁻¹ * ∑ k, v k ^ 2 ≤ b₂)
    (hx : ((L : ℝ) ^ d)⁻¹ * ∑ k, x k ^ 2 ≤ b₃) (hy : ((L : ℝ) ^ d)⁻¹ * ∑ k, y k ^ 2 ≤ b₄)
    (hz : ((L : ℝ) ^ d)⁻¹ * ∑ k, z k ^ 2 ≤ b₅) :
    ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, w k ≤ A₃ * (A₁ * (((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, r₁ k) +
      A₂ * (((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, r₂ k) + (b₁ / t + t * b₂) / 2 + c + A₄ * (b₃ + b₄ + b₅)) := by
  set N : ℝ := ((L : ℝ) ^ d)⁻¹ with hN
  have hN0 : 0 ≤ N := inv_nonneg.2 (volume_pos d L).le
  have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) hN0
  have e1 : N * ∑ k ∈ 𝒦, A₃ * (A₁ * r₁ k + A₂ * r₂ k + (τ k ^ 2 / t + t * v k ^ 2) / 2 + c +
      A₄ * (x k ^ 2 + y k ^ 2 + z k ^ 2)) = A₃ * (A₁ * (N * ∑ k ∈ 𝒦, r₁ k) +
        A₂ * (N * ∑ k ∈ 𝒦, r₂ k) + ((N * ∑ k ∈ 𝒦, τ k ^ 2) / t + t * (N * ∑ k ∈ 𝒦, v k ^ 2)) / 2 +
        N * ∑ _k ∈ 𝒦, c + A₄ * (N * ∑ k ∈ 𝒦, x k ^ 2 + N * ∑ k ∈ 𝒦, y k ^ 2 +
          N * ∑ k ∈ 𝒦, z k ^ 2)) := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
    ring
  rw [e1] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hA₃)
  have t1 := mean_subset_le 𝒦 (fun k => sq_nonneg (τ k)) hτ
  have t2 := mean_subset_le 𝒦 (fun k => sq_nonneg (v k)) hv
  have t3 := mean_subset_le 𝒦 (fun k => sq_nonneg (x k)) hx
  have t4 := mean_subset_le 𝒦 (fun k => sq_nonneg (y k)) hy
  have t5 := mean_subset_le 𝒦 (fun k => sq_nonneg (z k)) hz
  have t6 := mean_const_le 𝒦 hc
  rw [← hN] at t1 t2 t3 t4 t5 t6
  have t7 := div_le_div_of_nonneg_right t1 ht.le
  have t8 := mul_le_mul_of_nonneg_left t2 ht.le
  have t9 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add t3 t4) t5) hA₄
  linarith

/-- The bound for a sum over wave vectors, in one state. The constant is independent of the
size of the torus. -/
theorem lattice_bound (G : GoodCell S) {H : Op (Mode d L C)} (hH : H.IsHermitian) {s T : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) {n : ℕ} (hn : 2 ≤ n) (hTs : 1 / (n * s) = T) {D : CellOp C}
    (hDh : Dᴴ = D) {a a₀ t Db cη cZ cH Kd K : ℝ} (hDn : ‖D‖ ≤ Db) (ha₀ : 0 < a₀) (ha : a₀ ≤ |a|)
    (hDa : G.proj * D * G.proj = (a : ℂ) • G.flip) (ht : 0 < t) (ht1 : t ≤ 1) (hcη : 0 ≤ cη)
    (hcZ : 0 ≤ cZ) (hKd : 0 ≤ Kd) (hK : 0 ≤ K) {ph : Torus d L → Op (Mode d L C)}
    (hph : ∀ x, ‖ph x - ((eps x : ℤ) : ℂ) • cellMap S x D‖ ≤ cZ * t)
    (hη : ∀ x : Torus d L, stateNorm T H (excited G x) ≤ cη * t)
    (hcomm : ∀ x : Torus d L, ‖H * pairP G x - pairP G x * H‖ ≤ cH * t)
    (hdbl : ∀ k : Torus d L, (thermal T H (dbl G k H)).re ≤ Kd * t ^ 2)
    (𝒦 : Finset (Torus d L)) (e : Torus d L → ℝ) (he : ∀ k ∈ 𝒦, 0 < e k)
    (hq : ∀ k ∈ 𝒦, qForm H s n (fourierOp ph k) ≤ K / (t ^ 2 * e k)) :
    ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, stateNorm T H (fourierOp (pairP G) k) ^ 2 ≤
      2 / a₀ * (Real.sqrt (2 * Kd * K) * (((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, (Real.sqrt (e k))⁻¹) +
        6 * K / a₀ * (((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, T / t ^ 2 * (e k)⁻¹) +
        ((cH * t) ^ 2 / t + t * (Db + cZ) ^ 2) / 2 + Db * ‖G.flip‖ * (cη * t) +
        3 / a₀ * ((Db * cη * t) ^ 2 + (Db * cη * t) ^ 2 + (cZ * t) ^ 2)) := by
  have hDb0 : 0 ≤ Db := (norm_nonneg _).trans hDn
  have hsplit : ∀ x, ph x = (a : ℂ) • pairP G x +
      (exX G D x + exY G D x + (ph x - ((eps x : ℤ) : ℂ) • cellMap S x D)) := by
    intro x
    rw [← add_assoc, ← cell_split G hDa x]
    abel
  have hZn : ∀ x, stateNorm T H (ph x - ((eps x : ℤ) : ℂ) • cellMap S x D) ≤ cZ * t := fun x =>
    (stateNorm_le_norm hH T _).trans (hph x)
  have hηD : ∀ x : Torus d L, ‖D‖ * stateNorm T H (excited G x) ≤ Db * cη * t := by
    intro x
    rw [mul_assoc]
    exact mul_le_mul hDn (hη x) (stateNorm_nonneg _ _ _) hDb0
  have hphn : ∀ x, stateNorm T H (ph x) ≤ Db + cZ := by
    intro x
    refine (stateNorm_le_norm hH T _).trans ?_
    have h1 : ph x = ((eps x : ℤ) : ℂ) • cellMap S x D +
        (ph x - ((eps x : ℤ) : ℂ) • cellMap S x D) := by abel
    rw [h1]
    refine (norm_add_le _ _).trans
      (add_le_add ?_ ((hph x).trans (mul_le_of_le_one_right hcZ ht1)))
    rw [norm_smul, Exc.norm_unit, one_mul, norm_cellMap]
    exact hDn
  have hcommn : ∀ x : Torus d L, stateNorm T H (H * pairP G x - pairP G x * H) ≤ cH * t := fun x =>
    (stateNorm_le_norm hH T _).trans (hcomm x)
  refine sum_bound 𝒦 (by positivity) (by positivity) (by positivity) ht ?_
    (mean_stateNorm_le hH T _ hcommn) (mean_stateNorm_le hH T _ hphn)
    (mean_stateNorm_adjoint_le hH T _ fun x => (stateNorm_exX_adjoint_le hH T G hDh x).trans (hηD x))
    (mean_stateNorm_le hH T _ fun x => (stateNorm_exY_le hH T G D x).trans (hηD x))
    (mean_stateNorm_le hH T _ hZn)
  intro k hk
  have h1 := weight_one G hH hs hs1 hn (D := D) (η := cη * t) ha₀ ha ht hKd hK (he k hk)
    (by rw [hTs]; exact hη) hsplit k (by rw [hTs]; exact hdbl k) (hq k hk)
  rw [hTs] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h3 : ‖D‖ * ‖G.flip‖ * (cη * t) ≤ Db * ‖G.flip‖ * (cη * t) := by gcongr
  linarith

end Lattice

/-- The pair operators of windows of a fixed length. -/
theorem exists_pair_ops {C : Type} [Fintype C] {S : CellData C} (G : GoodCell S) {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) : ∃ s₁ > 0, ∃ a₀ > 0, ∃ Db > 0, ∃ K > 0, s₁ ≤ 1 ∧ ∀ s : ℝ, s₁ / 2 ≤ s → s ≤ s₁ →
      ∃ (D : CellOp C) (a : ℝ), Dᴴ = D ∧ ‖D‖ ≤ Db ∧ a₀ ≤ |a| ∧
        G.proj * D * G.proj = (a : ℂ) • G.flip ∧
        ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → ∀ t' μ α : ℝ, 0 < t' → t' ≤ 1 → |μ| ≤ 1 →
          ∃ ph : Torus d L → Op (Mode d L C),
            (∀ x, ‖ph x - ((eps x : ℤ) : ℂ) • cellMap S x D‖ ≤ K * (t' + |μ|)) ∧
            ∀ n : ℕ, 2 ≤ n →
              (∀ k : Torus d L, (∃ j, j ≠ 0 ∧ k j ≠ 0) →
                qForm (hamTwist (S.shift μ) d L t' α) s n (fourierOp ph k) ≤
                  K / (t' ^ 2 * bigEperp k)) ∧
              (α = 0 → ∀ k : Torus d L, k ≠ 0 →
                qForm (hamTwist (S.shift μ) d L t' α) s n (fourierOp ph k) ≤
                  K / (t' ^ 2 * bigE k)) := by
  obtain ⟨s₀, hs₀, c₀, -, K, hK, hs₀1, hsrc⟩ := exists_sources hd S.kappa S.f (cellNorm S)
  have hα : 0 < |G.α| := abs_pos.2 (α_ne_zero G)
  have hP := norm_nonneg (cellPair S)
  set s₁ : ℝ := min s₀ (|G.α| / (2 * K)) with hs₁
  have hs₁0 : 0 < s₁ := lt_min hs₀ (by positivity)
  have hs₁1 : s₁ ≤ 1 := (min_le_left _ _).trans hs₀1
  refine ⟨s₁, hs₁0, |G.α| * s₁ ^ 2 / 8, by positivity, 2 * (‖cellPair S‖ + K), by positivity, K, hK,
    hs₁1, ?_⟩
  intro s hs_ge hs_le
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 := hs_le.trans hs₁1
  obtain ⟨q, hqnum, hqreal, hqs, hqp⟩ :=
    hsrc S rfl rfl le_rfl s hs0 (hs_le.trans (min_le_left _ _))
  refine ⟨q + qᴴ, (matElt G.p q G.o).re, ?_, ?_, ?_, proj_lower_proj G hqnum hqreal, ?_⟩
  · rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  · have hs3 : s ^ 3 ≤ 1 := pow_le_one₀ hs0.le hs1
    have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
    have hqn : ‖q‖ ≤ ‖cellPair S‖ + K := by
      have h1 : q = ((s ^ 2 : ℝ) : ℂ) • cellPair S + (q - ((s ^ 2 : ℝ) : ℂ) • cellPair S) := by
        abel
      rw [h1]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hqs.trans (mul_le_of_le_one_right hK.le hs3)))
      rw [norm_smul, Complex.norm_of_nonneg (sq_nonneg s)]
      exact mul_le_of_le_one_left (norm_nonneg _) hs2
    refine (norm_add_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    linarith
  · have h1 := (abs_matElt_sub_le G q (s ^ 2)).trans hqs
    have h2 : |s ^ 2 * G.α| - |(matElt G.p q G.o).re| ≤ K * s ^ 3 := by
      refine (abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [abs_sub_comm]
      exact h1
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)] at h2
    have h3 : K * s ≤ |G.α| / 2 := by
      have h4 : s ≤ |G.α| / (2 * K) := hs_le.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h4
      linarith
    have h5 : K * s ^ 3 ≤ |G.α| / 2 * s ^ 2 := by nlinarith [sq_nonneg s]
    have h6 : (s₁ / 2) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hs_ge 2
    have h7 := mul_le_mul_of_nonneg_left h6 hα.le
    nlinarith
  · intro L _ hL hL4 t' μ α ht' ht1 hμ
    obtain ⟨p, -, -, hpq, hpn⟩ := hqp L hL hL4 t' 0 μ α ht' ht1 le_rfl zero_le_one hμ
    refine ⟨fun x => p x + (p x)ᴴ, fun x => ?_, fun n hn => ?_⟩
    · have h1 := hpq x
      rwa [add_zero] at h1
    · obtain ⟨h1, h2, -⟩ := hpn n hn
      exact ⟨h1 rfl, h2 rfl⟩

/-- The last step with the constants. -/
theorem final_const {a₀ A₁ A₂ cH b₂ cX B₃ cZ t R₁ R₂ : ℝ} (ha₀ : 0 < a₀) (hA₁ : 0 ≤ A₁)
    (hA₂ : 0 ≤ A₂) (hb₂ : 0 ≤ b₂) (hcX : 0 ≤ cX) (ht : 0 < t) (ht1 : t ≤ 1) (hR₁ : 0 ≤ R₁)
    (hR₂ : 0 ≤ R₂) :
    2 / a₀ * (A₁ * R₁ + A₂ * R₂ + ((cH * t) ^ 2 / t + t * b₂) / 2 + cX * t +
      3 / a₀ * ((B₃ * t) ^ 2 + (B₃ * t) ^ 2 + (cZ * t) ^ 2)) ≤
    (2 / a₀ * (A₁ + A₂ + ((cH ^ 2 + b₂) / 2 + cX + 3 / a₀ * (B₃ ^ 2 + B₃ ^ 2 + cZ ^ 2))) + 1) *
      (R₁ + R₂ + t) := by
  set A₅ : ℝ := (cH ^ 2 + b₂) / 2 + cX + 3 / a₀ * (B₃ ^ 2 + B₃ ^ 2 + cZ ^ 2) with hA₅
  have hA₅0 : 0 ≤ A₅ := by positivity
  have hsq : t ^ 2 ≤ t := by nlinarith
  have h1 : ((cH * t) ^ 2 / t + t * b₂) / 2 + cX * t +
      3 / a₀ * ((B₃ * t) ^ 2 + (B₃ * t) ^ 2 + (cZ * t) ^ 2) ≤ A₅ * t := by
    have h2 : (cH * t) ^ 2 / t = cH ^ 2 * t := by field_simp
    have h3 : 3 / a₀ * ((B₃ * t) ^ 2 + (B₃ * t) ^ 2 + (cZ * t) ^ 2) =
        3 / a₀ * (B₃ ^ 2 + B₃ ^ 2 + cZ ^ 2) * t ^ 2 := by ring
    have h4 : 0 ≤ 3 / a₀ * (B₃ ^ 2 + B₃ ^ 2 + cZ ^ 2) := by positivity
    have h5 := mul_le_mul_of_nonneg_left hsq h4
    rw [h2, h3, hA₅]
    linarith
  have h6 : A₁ * R₁ + A₂ * R₂ + A₅ * t ≤ (A₁ + A₂ + A₅) * (R₁ + R₂ + t) := by
    have p1 := mul_nonneg hA₁ hR₂
    have p2 := mul_nonneg hA₁ ht.le
    have p3 := mul_nonneg hA₂ hR₁
    have p4 := mul_nonneg hA₂ ht.le
    have p5 := mul_nonneg hA₅0 hR₁
    have p6 := mul_nonneg hA₅0 hR₂
    linarith
  refine (mul_le_mul_of_nonneg_left (by linarith : _ ≤ (A₁ + A₂ + A₅) * (R₁ + R₂ + t))
    (by positivity : 0 ≤ 2 / a₀)).trans ?_
  have h7 : (2 / a₀ * (A₁ + A₂ + A₅) + 1) * (R₁ + R₂ + t) =
      2 / a₀ * ((A₁ + A₂ + A₅) * (R₁ + R₂ + t)) + (R₁ + R₂ + t) := by ring
  rw [h7]
  linarith

/-- Both infrared bounds at positive temperatures. -/
theorem infrared_pos {C : Type} [Fintype C] {S : CellData C} (G : GoodCell S) {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) (Cν : ℝ) :
    ∃ K > 0, ∃ t₁ > 0, ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → ∀ t' μ T α : ℝ, 0 < t' → t' ≤ t₁ →
      |μ| ≤ Cν * t' ^ 2 → 0 < T → T ≤ t' ^ 2 → ∀ (𝒦 : Finset (Torus d L)) (e : Torus d L → ℝ),
        (∀ k ∈ 𝒦, ((∃ j, j ≠ 0 ∧ k j ≠ 0) ∧ e k = bigEperp k) ∨
          (α = 0 ∧ k ≠ 0 ∧ e k = bigE k)) →
        ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, pairWeight G T t' μ α k ≤
          K * ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, ((e k).sqrt⁻¹ + T / t' ^ 2 * (e k)⁻¹) + K * t' := by
  obtain ⟨Ke, hKe, te, hte, hex⟩ := excited_le G d Cν
  obtain ⟨Kd, hKd, td, htd, hdb⟩ := dbl_mean_le G d Cν
  obtain ⟨s₁, hs₁0, a₀, ha₀, Db, hDb, K, hK, hs₁1, hops⟩ := exists_pair_ops G hd
  have hF0 : 0 ≤ ‖G.flip‖ := norm_nonneg _
  refine ⟨2 / a₀ * (Real.sqrt (2 * Kd * K) + 6 * K / a₀ +
      (((2 * d * (2 * (4 * Fintype.card C) * ‖G.flip‖) + |Cν| * (2 * ‖Exc.numDev C‖ * ‖G.flip‖)) ^ 2 +
        (Db + K * (1 + |Cν|)) ^ 2) / 2 + Db * ‖G.flip‖ * Real.sqrt Ke +
        3 / a₀ * ((Db * Real.sqrt Ke) ^ 2 + (Db * Real.sqrt Ke) ^ 2 + (K * (1 + |Cν|)) ^ 2))) + 1,
    by positivity, min (min te td) (min (1 / 2) (1 / (1 + |Cν|))), by positivity, ?_⟩
  intro L _ hL hL4 t' μ T α ht' ht1 hμ hT hTt 𝒦 e he
  have hN := volume_pos d L
  have ht_e : t' ≤ te := ht1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht_d : t' ≤ td := ht1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht_2 : t' ≤ 1 / 2 := ht1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_ν : t' ≤ 1 / (1 + |Cν|) := ht1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht_1 : t' ≤ 1 := by linarith
  have hsq : t' ^ 2 ≤ t' := by nlinarith
  have hμ1 : |μ| ≤ |Cν| * t' :=
    hμ.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)))
  have hμ2 : |μ| ≤ 1 := by
    refine hμ1.trans ?_
    rw [le_div_iff₀ (by positivity)] at ht_ν
    nlinarith [abs_nonneg Cν]
  -- the windows
  have hβ : 2 * s₁ ≤ 1 / T := by
    rw [le_div_iff₀ hT]
    have h1 : T ≤ 1 / 4 := hTt.trans (by nlinarith)
    nlinarith
  obtain ⟨n, hn, hs_le, hs_ge, hns⟩ := exists_window hs₁0 hβ
  have hs0 : 0 < 1 / T / n := by linarith
  have hTs : 1 / (n * (1 / T / n)) = T := by rw [hns, one_div_one_div]
  obtain ⟨D, a, hDh, hDn, haa, hDa, hlat⟩ := hops _ hs_ge hs_le
  obtain ⟨ph, hph, hir⟩ := hlat L hL hL4 t' μ α ht' ht_1 hμ2
  obtain ⟨hir1, hir2⟩ := hir n hn
  have hH : (hamTwist (S.shift μ) d L t' α).IsHermitian := hamGen_isHermitian _ t' 0 _
  have hpos : ∀ k ∈ 𝒦, 0 < e k := by
    intro k hk
    rcases he k hk with ⟨h1, h2⟩ | ⟨-, h1, h2⟩
    · rw [h2]
      exact bigEperp_pos h1
    · rw [h2]
      exact bigE_pos h1
  have hη : ∀ x : Torus d L, stateNorm T (hamTwist (S.shift μ) d L t' α) (excited G x) ≤
      Real.sqrt Ke * t' := by
    intro x
    have h1 := (hex L hL hL4 t' μ T α ht' ht_e hμ hT.le hTt x).2
    unfold stateNorm
    rw [(Exc.excited_isHermitian G x).eq, Exc.excited_sq]
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hKe.le, Real.sqrt_sq ht'.le]
  have key := lattice_bound G hH hs0 (hs_le.trans hs₁1) hn hTs hDh hDn ha₀ haa hDa ht' ht_1
    (cη := Real.sqrt Ke) (cZ := K * (1 + |Cν|))
    (cH := 2 * d * (2 * (4 * Fintype.card C) * ‖G.flip‖) + |Cν| * (2 * ‖Exc.numDev C‖ * ‖G.flip‖))
    (Real.sqrt_nonneg _) (by positivity) hKd.le hK.le (ph := ph)
    (fun x => (hph x).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hK.le)) hη
    (fun x => (norm_comm_pairP_le G t' μ α x).trans (by
      rw [abs_of_pos ht']
      have h1 := mul_le_mul_of_nonneg_right hμ1
        (by positivity : 0 ≤ 2 * ‖Exc.numDev C‖ * ‖G.flip‖)
      linarith))
    (hdb L hL hL4 t' μ T α ht' ht_d hμ hT.le hTt) 𝒦 e hpos (fun k hk => by
      rcases he k hk with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩
      · rw [h2]
        exact hir1 k h1
      · rw [h2]
        exact hir2 h0 k h1)
  have hw : ∀ k, pairWeight G T t' μ α k =
      stateNorm T (hamTwist (S.shift μ) d L t' α) (fourierOp (pairP G) k) ^ 2 := fun k =>
    (stateNorm_sq hH T _).symm
  simp only [hw]
  refine key.trans ?_
  have hR₁ : 0 ≤ ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, (Real.sqrt (e k))⁻¹ :=
    mul_nonneg (inv_nonneg.2 hN.le) (Finset.sum_nonneg fun k _ => inv_nonneg.2 (Real.sqrt_nonneg _))
  have hR₂ : 0 ≤ ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ 𝒦, T / t' ^ 2 * (e k)⁻¹ :=
    mul_nonneg (inv_nonneg.2 hN.le) (Finset.sum_nonneg fun k hk =>
      mul_nonneg (by positivity) (inv_nonneg.2 (hpos k hk).le))
  rw [← mul_assoc (Db * ‖G.flip‖)]
  refine (final_const ha₀ (Real.sqrt_nonneg _) (by positivity) (sq_nonneg _) (by positivity) ht'
    ht_1 hR₁ hR₂).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib]
  ring

end IR

end MeissnerFlux
