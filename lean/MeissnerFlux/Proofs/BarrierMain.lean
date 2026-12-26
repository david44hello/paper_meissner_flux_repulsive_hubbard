-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.BarrierShell
public import MeissnerFlux.Proofs.BarrierRest
public import MeissnerFlux.Proofs.Infrared
public import MeissnerFlux.Proofs.OneScale
public import MeissnerFlux.Proofs.Law

/-!
# The barrier (Sections 12.4 and 12.5)
-/

@[expose] public section

namespace MeissnerFlux.Barrier

open scoped Matrix Matrix.Norms.L2Operator Topology

variable {L : ℕ} [NeZero L] {C : Type} [Fintype C] {S : CellData C}

/-! ### The size of the squares of lines -/

/-- The size `q` of the square of lines for the shell `i`, at the temperature `T = σ² t'²`. -/
noncomputable def lineSize (L : ℕ) (σ : ℝ) (i : ℕ) : ℕ :=
  min L ⌈(σ * (((2 : ℝ) ^ i / L) ^ (1 / 4 : ℝ)) ^ 3)⁻¹⌉₊

/-- The bounds for `q`, in terms of `y = (2^i / L)^{1/4}`. -/
private lemma line_real {σ y : ℝ} {L q : ℕ} (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hy : 0 < y)
    (hy1 : y ≤ 1) (hL : 2 ≤ L) (hq : q = min L ⌈(σ * y ^ 3)⁻¹⌉₊) :
    2 ≤ q ∧ q ≤ L ∧ (1 / y ^ 2 + σ ^ 2 * (1 / y ^ 4)) / (q : ℝ) ^ 2 ≤
      2 / ((L : ℝ) ^ 2 * y ^ 4) + 2 * σ * y ∧ σ ^ 2 * y ^ 4 * q ≤ 2 * σ * y := by
  have hy3 : y ^ 3 ≤ 1 := pow_le_one₀ hy.le hy1
  have hz : 0 < σ * y ^ 3 := by positivity
  have hz2 : 2 ≤ (σ * y ^ 3)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hz]
    calc σ * y ^ 3 ≤ 1 / 2 * 1 := by gcongr
      _ = 2⁻¹ := by norm_num
  have hc1 : (σ * y ^ 3)⁻¹ ≤ ⌈(σ * y ^ 3)⁻¹⌉₊ := Nat.le_ceil _
  have hc2 : (⌈(σ * y ^ 3)⁻¹⌉₊ : ℝ) ≤ (σ * y ^ 3)⁻¹ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hLr : (0 : ℝ) < L := by
    have : 0 < L := by omega
    exact_mod_cast this
  have h2q : 2 ≤ q := by
    rw [hq]
    refine le_min hL ?_
    exact_mod_cast hz2.trans hc1
  have hq0 : (0 : ℝ) < q := by
    have : 0 < q := by omega
    exact_mod_cast this
  have hσ2 : σ ^ 2 ≤ σ := by nlinarith
  have hσ4 : σ ^ 4 ≤ σ := by
    calc σ ^ 4 = σ * σ ^ 3 := by ring
      _ ≤ σ * 1 := by gcongr; exact pow_le_one₀ hσ.le (by linarith)
      _ = σ := mul_one _
  have hy2 : y ^ 2 ≤ y := by nlinarith
  have hy4 : y ^ 4 ≤ y := by
    calc y ^ 4 = y * y ^ 3 := by ring
      _ ≤ y * 1 := by gcongr
      _ = y := mul_one _
  have hy2' : y ^ 2 ≤ 1 := pow_le_one₀ hy.le hy1
  refine ⟨h2q, hq ▸ min_le_left _ _, ?_, ?_⟩
  · have hnum : 1 / y ^ 2 + σ ^ 2 * (1 / y ^ 4) ≤ 2 / y ^ 4 := by
      have h1 : 1 / y ^ 2 + σ ^ 2 * (1 / y ^ 4) = (y ^ 2 + σ ^ 2) / y ^ 4 := by
        field_simp
      rw [h1]
      gcongr
      nlinarith
    rcases min_choice L ⌈(σ * y ^ 3)⁻¹⌉₊ with h | h
    · rw [h] at hq
      rw [hq]
      calc _ ≤ 2 / y ^ 4 / (L : ℝ) ^ 2 := by gcongr
        _ = 2 / ((L : ℝ) ^ 2 * y ^ 4) := by
          rw [div_div, mul_comm]
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · rw [h] at hq
      have h1 : (σ * y ^ 3)⁻¹ ≤ q := by
        rw [hq]
        exact hc1
      calc (1 / y ^ 2 + σ ^ 2 * (1 / y ^ 4)) / (q : ℝ) ^ 2
          ≤ (1 / y ^ 2 + σ ^ 2 * (1 / y ^ 4)) / ((σ * y ^ 3)⁻¹) ^ 2 := by gcongr
        _ = σ ^ 2 * y ^ 4 + σ ^ 4 * y ^ 2 := by
          field_simp
        _ ≤ σ * y + σ * y := by gcongr
        _ = 2 * σ * y := by ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have h1 : (q : ℝ) ≤ (σ * y ^ 3)⁻¹ + 1 := by
      refine le_trans ?_ hc2
      rw [hq]
      exact_mod_cast min_le_right _ _
    calc σ ^ 2 * y ^ 4 * q ≤ σ ^ 2 * y ^ 4 * ((σ * y ^ 3)⁻¹ + 1) := by gcongr
      _ = σ * y + σ ^ 2 * y ^ 4 := by
        field_simp
      _ ≤ σ * y + σ * y := by gcongr
      _ = _ := by ring

theorem lineSize_spec {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2) {i : ℕ} (hi : 2 * 2 ^ i ≤ L) :
    2 ≤ lineSize L σ i ∧ lineSize L σ i ≤ L ∧
      (Real.sqrt (L / 2 ^ i) + σ ^ 2 * (L / 2 ^ i)) / (lineSize L σ i : ℝ) ^ 2 ≤
        2 / L * Real.sqrt (((2 : ℝ) ^ i)⁻¹) + 2 * σ * ((2 : ℝ) ^ i / L) ^ (1 / 4 : ℝ) ∧
      σ ^ 2 * (2 ^ i / L) * lineSize L σ i ≤ 2 * σ * ((2 : ℝ) ^ i / L) ^ (1 / 4 : ℝ) := by
  have hL : (0 : ℝ) < L := Lpos
  have hJ : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hJ0 : (0 : ℝ) < 2 ^ i := by positivity
  have hiL : (2 : ℝ) * 2 ^ i ≤ L := by exact_mod_cast hi
  have hx : 0 < (2 : ℝ) ^ i / L := by positivity
  have hx1 : (2 : ℝ) ^ i / L ≤ 1 := by
    rw [div_le_one hL]
    linarith
  set y : ℝ := ((2 : ℝ) ^ i / L) ^ (1 / 4 : ℝ) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx _
  have hy1 : y ≤ 1 := Real.rpow_le_one hx.le hx1 (by norm_num)
  have hy4 : y ^ 4 = 2 ^ i / L := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hL2 : 2 ≤ L := by
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    omega
  obtain ⟨h1, h2, h3, h4⟩ := line_real hσ hσ1 hy0 hy1 hL2 (q := lineSize L σ i) rfl
  refine ⟨h1, h2, ?_, ?_⟩
  · have e1 : (L : ℝ) / 2 ^ i = 1 / y ^ 4 := by
      rw [hy4, one_div_div]
    have e2 : Real.sqrt (L / 2 ^ i) = 1 / y ^ 2 := by
      rw [e1, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      field_simp
    rw [e2, e1]
    refine h3.trans (add_le_add ?_ le_rfl)
    have e3 : 2 / ((L : ℝ) ^ 2 * y ^ 4) = 2 / L * ((2 : ℝ) ^ i)⁻¹ := by
      rw [hy4]
      field_simp
    rw [e3]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h5 : ((2 : ℝ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ
    have h6 : (0 : ℝ) ≤ ((2 : ℝ) ^ i)⁻¹ := by positivity
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  · rw [← hy4]
    exact h4

/-! ### Collecting all wave vectors -/

/-- The number of shells. -/
def shellCount (L : ℕ) : ℕ := Nat.log 2 (L / 2) + 1

theorem shellCount_spec {L : ℕ} (hL : 4 ≤ L) {i : ℕ} (hi : i < shellCount L) : 2 * 2 ^ i ≤ L := by
  have h1 : i ≤ Nat.log 2 (L / 2) := Nat.lt_succ_iff.1 hi
  have h2 : 2 ^ i ≤ L / 2 := (Nat.pow_le_pow_right (by norm_num) h1).trans
    (Nat.pow_log_le_self 2 (by omega))
  omega

theorem shellOf_lt (κ : ZMod L) : shellOf κ < shellCount L :=
  Nat.lt_succ_of_le (Nat.log_mono_right (ZMod.natAbs_valMinAbs_le κ))

/-- Each small wave vector is zero, or near the axis, or in the rest. -/
theorem sum_split (κ : ℝ) (q : ℕ → ℕ) (w : Torus 3 L → ℝ) (hw : ∀ k, 0 ≤ w k) :
    ∑ k ∈ Finset.univ.filter (fun k : Torus 3 L => 1 - κ < gam k), w k ≤
      w 0 + ∑ i ∈ Finset.range (shellCount L), ∑ k ∈ shellNear L i (q i), w k +
        ∑ k ∈ restSet L κ q, w k := by
  classical
  have h1 : ∀ s : Finset (Torus 3 L), ∑ k ∈ s, w k = ∑ k, if k ∈ s then w k else 0 := fun s => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have h0 : w 0 = ∑ k : Torus 3 L, if k = 0 then w k else 0 := by simp
  rw [h1, h1, h0]
  simp only [h1 (shellNear L _ _)]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have p1 : 0 ≤ if k = 0 then w k else 0 := by
    split_ifs
    · exact hw k
    · exact le_rfl
  have p2' : ∀ i ∈ Finset.range (shellCount L), 0 ≤ if k ∈ shellNear L i (q i) then w k else 0 := by
    intro i _
    split_ifs
    · exact hw k
    · exact le_rfl
  have p2 := Finset.sum_nonneg p2'
  have p3 : 0 ≤ if k ∈ restSet L κ q then w k else 0 := by
    split_ifs
    · exact hw k
    · exact le_rfl
  by_cases hk : k ∈ Finset.univ.filter (fun k : Torus 3 L => 1 - κ < gam k)
  swap
  · rw [ite_eq_right hk]
    linarith
  rw [ite_eq_left hk]
  have hgam := (Finset.mem_filter.1 hk).2
  by_cases hk0 : k = 0
  · rw [ite_eq_left hk0] at p1 ⊢
    linarith
  by_cases hrest : k ∈ restSet L κ q
  · rw [ite_eq_left hrest]
    linarith
  -- the wave vector is near the axis
  have hnear : k 0 ≠ 0 ∧ Near (q (shellOf (k 0))) (k 1) ∧ Near (q (shellOf (k 0))) (k 2) := by
    by_contra hcon
    refine hrest (mem_restSet.2 ⟨?_, hgam, fun h h' => hcon ⟨h, h'⟩⟩)
    by_contra hzero
    push Not at hzero
    have z1 : k 1 = 0 := hzero 1 (by decide)
    have z2 : k 2 = 0 := hzero 2 (by decide)
    by_cases h00 : k 0 = 0
    · refine hk0 (funext fun j => ?_)
      fin_cases j
      · exact h00
      · exact z1
      · exact z2
    · exact hcon ⟨h00, by rw [z1]; exact near_zero _, by rw [z2]; exact near_zero _⟩
  have hmem : k ∈ shellNear L (shellOf (k 0)) (q (shellOf (k 0))) :=
    mem_shellNear.2 ⟨shellOf_spec hnear.1, hnear.2⟩
  have h2 := Finset.single_le_sum p2' (Finset.mem_range.2 (shellOf_lt (k 0)))
  rw [ite_eq_left hmem] at h2
  linarith

theorem abs_mu_le (G : GoodCell S) {μ t' : ℝ}
    (h : |μ + 3 / 2 * G.K1 * t' ^ 2| ≤ G.ξ₀ 3 * t' ^ 2) :
    |μ| ≤ (G.ξ₀ 3 + 3 / 2 * |G.K1|) * t' ^ 2 := by
  have h1 : μ = (μ + 3 / 2 * G.K1 * t' ^ 2) - 3 / 2 * G.K1 * t' ^ 2 := by ring
  have h2 : |3 / 2 * G.K1 * t' ^ 2| = 3 / 2 * |G.K1| * t' ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t')]
    norm_num
  rw [h1]
  refine (abs_sub _ _).trans ?_
  rw [h2]
  linarith

/-- The sum over the shells near the axis. -/
private lemma near_sum {Ks r C₄ σ τ : ℝ} {n : ℕ} {W s : ℕ → ℝ} (hL4 : 4 ≤ L) (hKs : 0 ≤ Ks)
    (hr : 0 ≤ r) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hn : ∀ i ∈ Finset.range n, 2 * 2 ^ i ≤ L)
    (hgeom : ∑ i ∈ Finset.range n, ((2 : ℝ) ^ i / L) ^ (1 / 4 : ℝ) ≤ C₄)
    (hs : ∑ i ∈ Finset.range n, s i ≤ Ks * τ)
    (hW : ∀ i ∈ Finset.range n, W i ≤ Ks * (Real.sqrt (r ^ 2 / 2 ^ i) +
      (Real.sqrt (L / 2 ^ i) + σ ^ 2 * (L / 2 ^ i)) / (lineSize L σ i : ℝ) ^ 2 + s i)) :
    ∑ i ∈ Finset.range n, W i ≤ Ks * (4 * r + 8 / L + 2 * C₄ * σ + Ks * τ) := by
  have hLpos : (0 : ℝ) < L := Lpos
  have h1 : ∀ i ∈ Finset.range n, W i ≤
      Ks * (r * Real.sqrt (((2 : ℝ) ^ i)⁻¹) + (2 / L * Real.sqrt (((2 : ℝ) ^ i)⁻¹) +
        2 * σ * ((2 : ℝ) ^ i / L) ^ (1 / 4 : ℝ)) + s i) := by
    intro i hi
    obtain ⟨-, -, q3, -⟩ := lineSize_spec hσ hσ1 (hn i hi)
    refine (hW i hi).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_of_eq ?_) q3) le_rfl) hKs
    rw [div_eq_mul_inv, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hKs
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hsqrt := sum_sqrt_inv_two_pow_le n
  have h3 := mul_le_mul_of_nonneg_left hsqrt hr
  have h4 := mul_le_mul_of_nonneg_left hsqrt (by positivity : (0 : ℝ) ≤ 2 / L)
  have h5 := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 2 * σ)
  have h6 : 2 / (L : ℝ) * 4 = 8 / L := by ring
  linarith

/-- The factor of the wave vectors that are not near the axis. -/
private lemma far_sum {ε KR C₄ σ : ℝ} {n : ℕ} (hKR : 0 ≤ KR) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hn : ∀ i ∈ Finset.range n, 2 * 2 ^ i ≤ L)
    (hgeom : ∑ i ∈ Finset.range n, ((2 : ℝ) ^ i / L) ^ (1 / 4 : ℝ) ≤ C₄) :
    ε + KR * σ ^ 2 + KR * ∑ i ∈ Finset.range n, σ ^ 2 * (2 ^ i / (L : ℝ)) * (lineSize L σ i : ℝ) ≤
      ε + KR * σ + KR * (2 * C₄ * σ) := by
  have h1 : σ ^ 2 ≤ σ := by nlinarith
  have h2 : ∑ i ∈ Finset.range n, σ ^ 2 * (2 ^ i / (L : ℝ)) * (lineSize L σ i : ℝ) ≤
      2 * C₄ * σ := by
    refine (Finset.sum_le_sum fun i hi => (lineSize_spec hσ hσ1 (hn i hi)).2.2.2).trans ?_
    rw [← Finset.mul_sum]
    have h3 := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 2 * σ)
    linarith
  have h3 := mul_le_mul_of_nonneg_left h1 hKR
  have h4 := mul_le_mul_of_nonneg_left h2 hKR
  linarith

/-- The real numbers at the end of the proof of `barrier_pos`. -/
private lemma collect_real {η Ks Kr KR C₄ B σ σ₀ r t' tq ℓ x y z : ℝ} (hη : 0 < η)
    (hη2 : 2 * η = 1 / 2000) (hKr : 0 < Kr) (hB : 0 < B)
    (hBdef : B = Ks * (2 * C₄) + Kr * (KR + KR * (2 * C₄))) (hr2 : Ks * (4 * r) = η / 8)
    (hσσ₀ : σ ≤ σ₀) (hσ₀2 : B * σ₀ ≤ η / 8) (ht : 0 < t') (ht1 : t' ≤ 1) (htq : t' ≤ tq)
    (htq2 : (Ks ^ 2 + Kr) * tq ≤ η / 8) (hℓ : 0 < ℓ) (hLKs : 64 * Ks / η ≤ ℓ)
    (hnear : y ≤ Ks * (4 * r + 8 / ℓ + 2 * C₄ * σ + Ks * t' ^ 2))
    (hfar : z ≤ Kr * (η / (8 * Kr) + KR * σ + KR * (2 * C₄ * σ)) + Kr * t')
    (hall : 1 / 2000 ≤ x + y + z) : η ≤ x := by
  have b1 : Ks * (8 / ℓ) ≤ η / 8 := by
    rw [div_le_iff₀ hη] at hLKs
    rw [mul_div_assoc', div_le_iff₀ hℓ]
    linarith
  have b2 : B * σ ≤ η / 8 := (mul_le_mul_of_nonneg_left hσσ₀ hB.le).trans hσ₀2
  have b3 : Ks * (Ks * t' ^ 2) + Kr * t' ≤ η / 8 := by
    have h1 : t' ^ 2 ≤ t' := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg Ks)
    have h3 := mul_le_mul_of_nonneg_left htq (by positivity : 0 ≤ Ks ^ 2 + Kr)
    linarith
  have b4 : Kr * (η / (8 * Kr)) = η / 8 := by field_simp
  have b5 : B * σ = Ks * (2 * C₄ * σ) + Kr * (KR * σ + KR * (2 * C₄ * σ)) := by
    rw [hBdef]
    ring
  rw [b5] at b2
  have e1 : Ks * (4 * r + 8 / ℓ + 2 * C₄ * σ + Ks * t' ^ 2) = Ks * (4 * r) + Ks * (8 / ℓ) +
      Ks * (2 * C₄ * σ) + Ks * (Ks * t' ^ 2) := by ring
  have e2 : Kr * (η / (8 * Kr) + KR * σ + KR * (2 * C₄ * σ)) + Kr * t' =
      Kr * (η / (8 * Kr)) + Kr * (KR * σ + KR * (2 * C₄ * σ)) + Kr * t' := by ring
  rw [e1] at hnear
  rw [e2, b4] at hfar
  linarith

/-- **Equation (barrier) at positive temperature.** -/
theorem barrier_pos (G : GoodCell S) :
    ∃ c > 0, ∃ ϑ₀ > 0, ϑ₀ ≤ 1 ∧ ∃ t₁ > 0, ∃ K > 0, ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], Even L →
      L₁ ≤ L → 4 ≤ L → ∀ t' μ T θ : ℝ, 0 < t' → t' ≤ t₁ →
        |μ + 3 / 2 * G.K1 * t' ^ 2| ≤ G.ξ₀ 3 * t' ^ 2 → 0 < T → T ≤ ϑ₀ * t' ^ 2 →
          |θ| ≤ Real.pi / 2 → K * (T / t' ^ 2 / L + 1 / (L : ℝ) ^ 4) ≤ θ ^ 2 →
            c * t' ^ 2 * θ ^ 2 * L ≤ twistCost (S.shift μ) L T t' (θ / L) := by
  obtain ⟨Kr, hKr, tr, htr, hinf⟩ :=
    infrared_sum_twist G (d := 3) (by norm_num) (G.ξ₀ 3 + 3 / 2 * |G.K1|)
  obtain ⟨Ks, hKs, ts, hts, -, hshell⟩ := shell_weight G (G.ξ₀ 3 + 3 / 2 * |G.K1|)
  obtain ⟨η, hη, hη2⟩ : ∃ η : ℝ, 0 < η ∧ 2 * η = 1 / 2000 := ⟨1 / 4000, by norm_num, by norm_num⟩
  obtain ⟨κg, hκg, KR, hKR, hrest⟩ := rest_sum (ε := η / (8 * Kr)) (by positivity)
  obtain ⟨t₂, ht₂, ϑ₂, hϑ₂, L₂, hone⟩ := one_scale G (d := 3) (Or.inr rfl) hκg
  obtain ⟨cz, hcz, Kz, hKz, tz, htz, Lz, hzero⟩ :=
    zero_weight G (G.ξ₀ 3 + 3 / 2 * |G.K1|) hη
  obtain ⟨C₄, hC₄, hgeom⟩ := sum_two_pow_div_le (p := 1 / 4) (by norm_num)
  -- the constants
  obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 < r ∧ Ks * (4 * r) = η / 8 := by
    refine ⟨η / (32 * Ks), by positivity, ?_⟩
    field_simp
    norm_num
  obtain ⟨B, hB, hBdef⟩ : ∃ B : ℝ, 0 < B ∧ B = Ks * (2 * C₄) + Kr * (KR + KR * (2 * C₄)) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨σ₀, hσ₀, hσ₀1, hσ₀2⟩ : ∃ σ₀ : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 / 2 ∧ B * σ₀ ≤ η / 8 := by
    refine ⟨min (1 / 2) (η / 8 / B), by positivity, min_le_left _ _, ?_⟩
    have := min_le_right (1 / 2) (η / 8 / B)
    rwa [le_div_iff₀ hB, mul_comm] at this
  obtain ⟨tq, htq, htq1, htq2⟩ : ∃ tq : ℝ, 0 < tq ∧ tq ≤ 1 ∧ (Ks ^ 2 + Kr) * tq ≤ η / 8 := by
    have hq : 0 < Ks ^ 2 + Kr := by positivity
    refine ⟨min 1 (η / 8 / (Ks ^ 2 + Kr)), by positivity, min_le_left _ _, ?_⟩
    have := min_le_right 1 (η / 8 / (Ks ^ 2 + Kr))
    rwa [le_div_iff₀ hq, mul_comm] at this
  refine ⟨min cz (r ^ 2 / 3), by positivity, min ϑ₂ (σ₀ ^ 2), by positivity,
    (min_le_right _ _).trans (pow_le_one₀ hσ₀.le (by linarith)),
    min (min tr ts) (min (min t₂ tz) tq), by positivity, Kz, hKz,
    max (max L₂ Lz) ⌈64 * Ks / η⌉₊, ?_⟩
  intro L _ hL hL₁ hL4 t' μ T θ ht ht1 hμ hT hT1 hθ hθK
  have htr' : t' ≤ tr := ht1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hts' : t' ≤ ts := ht1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht₂' : t' ≤ t₂ :=
    ht1.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have htz' : t' ≤ tz :=
    ht1.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have htq' : t' ≤ tq := ht1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht1' : t' ≤ 1 := htq'.trans htq1
  have hL₂ : L₂ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL₁
  have hLz : Lz ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL₁
  have hLpos : (0 : ℝ) < L := Lpos
  have hL3 := cube_pos (L := L)
  have hLKs : 64 * Ks / η ≤ L :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL₁)
  have ht2 : 0 < t' ^ 2 := by positivity
  have hϑ1 : T / t' ^ 2 ≤ σ₀ ^ 2 := by
    rw [div_le_iff₀ ht2]
    exact hT1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht2.le)
  have hTϑ₂ : T ≤ ϑ₂ * t' ^ 2 := hT1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht2.le)
  have hTt : T ≤ t' ^ 2 := by
    have h1 : σ₀ ^ 2 ≤ 1 := pow_le_one₀ hσ₀.le (by linarith)
    calc T ≤ σ₀ ^ 2 * t' ^ 2 := by rwa [div_le_iff₀ ht2] at hϑ1
      _ ≤ 1 * t' ^ 2 := by gcongr
      _ = _ := one_mul _
  have hμ' := abs_mu_le G hμ
  -- the first case: the free energy of the twist is large
  by_cases hbig : r ^ 2 * t' ^ 2 * L ≤ twistCost (S.shift μ) L T t' (θ / L)
  · refine le_trans ?_ hbig
    have h1 : θ ^ 2 ≤ 3 := by
      rw [← sq_abs]
      have h2 := Real.pi_lt_d2
      have h3 : |θ| ≤ 1.575 := by linarith
      calc |θ| ^ 2 ≤ 1.575 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        _ ≤ 3 := by norm_num
    calc min cz (r ^ 2 / 3) * t' ^ 2 * θ ^ 2 * L ≤ r ^ 2 / 3 * t' ^ 2 * 3 * L := by
          have := min_le_right cz (r ^ 2 / 3)
          gcongr
      _ = _ := by ring
  have hcost : twistCost (S.shift μ) L T t' (θ / L) ≤ r ^ 2 * t' ^ 2 * L := (not_le.1 hbig).le
  -- the second case: the weight at the wave vector zero is large
  have hzero' := hzero L hL hL4 hLz t' μ T θ ht htz' hμ' hT hTt hθ hθK
  suffices hw : η ≤ ((L : ℝ) ^ 3)⁻¹ * pairWeight G T t' μ (θ / L) (0 : Torus 3 L) by
    refine le_trans ?_ (hzero' hw)
    have := min_le_left cz (r ^ 2 / 3)
    gcongr
  obtain ⟨σ, hσ, hσT, hσσ₀⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ^ 2 = T / t' ^ 2 ∧ σ ≤ σ₀ := by
    have hϑ0 : 0 < T / t' ^ 2 := by positivity
    exact ⟨Real.sqrt (T / t' ^ 2), Real.sqrt_pos.2 hϑ0, Real.sq_sqrt hϑ0.le,
      Real.sqrt_le_iff.2 ⟨hσ₀.le, hϑ1⟩⟩
  have hσ1 : σ ≤ 1 / 2 := hσσ₀.trans hσ₀1
  have hα : |θ / L| ≤ Real.pi / (2 * L) := by
    rw [abs_div, abs_of_pos hLpos, div_le_div_iff₀ hLpos (by positivity)]
    calc |θ| * (2 * L) ≤ Real.pi / 2 * (2 * L) := by gcongr
      _ = _ := by ring
  have hscale := hone L hL hL₂ hL4 t' μ T θ ht ht₂' (by exact_mod_cast hμ) hT.le hTϑ₂
    (hθ.trans (by linarith [Real.pi_pos]))
  obtain ⟨s, hs0, hssum, hsh⟩ := hshell L hL hL4 t' μ T (θ / L) ht hts' hμ' hT hTt hα
  have hsplit := sum_split κg (lineSize L σ) (pairWeight (d := 3) (L := L) G T t' μ (θ / L))
    (pairWeight_nonneg G T t' μ (θ / L))
  have hn : ∀ i ∈ Finset.range (shellCount L), 2 * 2 ^ i ≤ L := fun i hi =>
    shellCount_spec hL4 (Finset.mem_range.1 hi)
  have hgeom' : ∑ i ∈ Finset.range (shellCount L), ((2 : ℝ) ^ i / L) ^ (1 / 4 : ℝ) ≤ C₄ := by
    refine hgeom L _ hLpos fun i hi => ?_
    have h1 : 2 * 2 ^ i ≤ L := shellCount_spec hL4 hi
    have h2 : 2 ^ i ≤ L := by omega
    exact_mod_cast h2
  -- the shells near the axis
  have hnear : ((L : ℝ) ^ 3)⁻¹ * ∑ i ∈ Finset.range (shellCount L),
      ∑ k ∈ shellNear L i (lineSize L σ i), pairWeight G T t' μ (θ / L) k ≤
      Ks * (4 * r + 8 / L + 2 * C₄ * σ + Ks * t' ^ 2) := by
    rw [Finset.mul_sum]
    refine near_sum hL4 hKs.le hr.le hσ hσ1 hn hgeom'
      (hssum (shellCount L) fun i hi => shellCount_spec hL4 hi) fun i hi => ?_
    obtain ⟨q1, q2, -, -⟩ := lineSize_spec hσ hσ1 (hn i hi)
    rw [hσT]
    exact hsh i (lineSize L σ i) (r ^ 2) (hn i hi) q1 q2 (sq_nonneg r) hcost
  -- the other wave vectors
  have hq1 : ∀ i, 1 ≤ lineSize L σ i := by
    intro i
    unfold lineSize
    refine le_min (by omega) (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 ?_).ne')
    positivity
  have hfar : ((L : ℝ) ^ 3)⁻¹ * ∑ k ∈ restSet L κg (lineSize L σ), pairWeight G T t' μ (θ / L) k ≤
      Kr * (η / (8 * Kr) + KR * σ + KR * (2 * C₄ * σ)) + Kr * t' := by
    refine (hinf L hL hL4 t' μ T (θ / L) ht htr' hμ' hT.le hTt _ fun k hk =>
      (mem_restSet.1 hk).1).trans (add_le_add ?_ le_rfl)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hKr.le
    refine (hrest L (lineSize L σ) (shellCount L) hq1 (fun κ _ => shellOf_lt κ) (T / t' ^ 2)
      (by positivity)).trans ?_
    rw [← hσT]
    exact far_sum hKR.le hσ hσ1 hn hgeom'
  -- all together
  have hall := hscale.trans (mul_le_mul_of_nonneg_left hsplit (inv_nonneg.2 hL3.le))
  rw [mul_add, mul_add] at hall
  exact collect_real hη hη2 hKr hB hBdef hr2 hσσ₀ hσ₀2 ht ht1' htq' htq2 hLpos hLKs hnear hfar hall

/-! ### Temperature zero -/

theorem twistCost_nonneg (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) {T : ℝ} (hT : 0 ≤ T)
    (t' θ : ℝ) : 0 ≤ twistCost S L T t' (θ / L) :=
  sub_nonneg.2 (flux_symmetries S 3 L hL hL4 t' hT θ).2.2

theorem tendsto_twistCost (S : CellData C) (L : ℕ) [NeZero L] (t' α : ℝ) :
    Filter.Tendsto (fun T => twistCost S L T t' α) (𝓝[>] 0) (𝓝 (twistCost S L 0 t' α)) :=
  (tendsto_freeEnergyAt (hamTwist_isHermitian S t' α)).sub
    (tendsto_freeEnergyAt (hamTwist_isHermitian S t' 0))

/-- **Equation (barrier) at all low temperatures.** -/
theorem barrier_all (G : GoodCell S) :
    ∃ c > 0, ∃ ϑ₀ > 0, ϑ₀ ≤ 1 ∧ ∃ t₁ > 0, ∃ K > 0, ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], Even L →
      L₁ ≤ L → 4 ≤ L → ∀ t' μ ϑ θ : ℝ, 0 < t' → t' ≤ t₁ →
        |μ + 3 / 2 * G.K1 * t' ^ 2| ≤ G.ξ₀ 3 * t' ^ 2 → 0 ≤ ϑ → ϑ ≤ ϑ₀ →
          |θ| ≤ Real.pi / 2 → K * (ϑ / L + 1 / (L : ℝ) ^ 4) ≤ θ ^ 2 →
            c * t' ^ 2 * θ ^ 2 * L ≤ twistCost (S.shift μ) L (ϑ * t' ^ 2) t' (θ / L) := by
  obtain ⟨c, hc, ϑ₀, hϑ₀, hϑ₀1, t₁, ht₁, K, hK, L₁, h⟩ := barrier_pos G
  refine ⟨c, hc, ϑ₀, hϑ₀, hϑ₀1, t₁, ht₁, 2 * K, by positivity, L₁, ?_⟩
  intro L _ hL hL₁ hL4 t' μ ϑ θ ht ht1 hμ hϑ hϑ1 hθ hθK
  have hLpos : (0 : ℝ) < L := Lpos
  have ht2 : 0 < t' ^ 2 := by positivity
  rcases hϑ.eq_or_lt with h0 | hpos
  · subst h0
    rw [zero_mul]
    rw [zero_div, zero_add] at hθK
    have hθ2 : 0 < θ ^ 2 := lt_of_lt_of_le (by positivity) hθK
    refine ge_of_tendsto (tendsto_twistCost (S.shift μ) L t' (θ / L)) ?_
    obtain ⟨T₁, hT₁, hT₁a, hT₁b⟩ : ∃ T₁ : ℝ, 0 < T₁ ∧ T₁ ≤ ϑ₀ * t' ^ 2 ∧
        T₁ ≤ θ ^ 2 * t' ^ 2 * L / (2 * K) :=
      ⟨min (ϑ₀ * t' ^ 2) (θ ^ 2 * t' ^ 2 * L / (2 * K)), by positivity, min_le_left _ _,
        min_le_right _ _⟩
    filter_upwards [Ioo_mem_nhdsGT hT₁] with T hT
    refine h L hL hL₁ hL4 t' μ T θ ht ht1 hμ hT.1 (hT.2.le.trans hT₁a) hθ ?_
    have h1 : K * (T / t' ^ 2 / L) ≤ θ ^ 2 / 2 := by
      have h2 := hT.2.le.trans hT₁b
      rw [le_div_iff₀ (by positivity)] at h2
      rw [div_div, mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    rw [mul_add]
    linarith
  · refine h L hL hL₁ hL4 t' μ (ϑ * t' ^ 2) θ ht ht1 hμ (by positivity)
      (mul_le_mul_of_nonneg_right hϑ1 ht2.le) hθ (le_trans ?_ hθK)
    rw [mul_div_assoc, div_self ht2.ne', mul_one]
    have h1 : 0 ≤ K * (ϑ / L + 1 / (L : ℝ) ^ 4) := by positivity
    linarith

/-! ### Small fluxes -/

theorem twistCost_eq_log (S : CellData C) {T : ℝ} (hT : 0 < T) (t' θ : ℝ) :
    twistCost S L T t' (θ / L) = -T * Real.log (fluxRatio S 3 L (1 / T) t' θ) := by
  have h1 : ∀ α : ℝ, freeEnergyAt T (hamTwist S 3 L t' α) =
      -T * Real.log (partitionGen S (1 / T) t' 0 (twist 3 L α)) := by
    intro α
    unfold freeEnergyAt partitionGen hamTwist
    rw [ite_eq_right hT.ne']
    push_cast
    rfl
  unfold twistCost fluxRatio
  rw [h1, h1, twist_zero, Real.log_div (partitionGen_pos _ _ _ _ _).ne'
    (partitionGen_pos _ _ _ _ _).ne']
  ring

theorem fluxRatio_doubling_pow (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) {β t' : ℝ} (hβ : 0 < β)
    (ht : 0 < t') (θ : ℝ) (j : ℕ) :
    1 - fluxRatio S 3 L β t' (2 ^ j * θ) ≤ 4 ^ j * (1 - fluxRatio S 3 L β t' θ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := fluxRatio_doubling (d := 3) S hL hL4 hβ ht (2 ^ j * θ)
    have h2 : 2 * (2 ^ j * θ) = 2 ^ (j + 1) * θ := by ring
    rw [h2] at h1
    calc _ ≤ 4 * (1 - fluxRatio S 3 L β t' (2 ^ j * θ)) := h1
      _ ≤ 4 * (4 ^ j * (1 - fluxRatio S 3 L β t' θ)) := by linarith
      _ = _ := by ring

/-- From fluxes of the size `θ₁` to smaller fluxes. -/
theorem flux_small (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) {β t' θ₁ c : ℝ} (hβ : 0 < β)
    (ht : 0 < t') (hθ₁ : 0 < θ₁)
    (h : ∀ θ' : ℝ, θ₁ ≤ |θ'| → |θ'| ≤ 2 * θ₁ → c ≤ 1 - fluxRatio S 3 L β t' θ') {θ : ℝ}
    (hθ : 0 < |θ|) (hθ1 : |θ| ≤ θ₁) :
    c * θ ^ 2 / (4 * θ₁ ^ 2) ≤ 1 - fluxRatio S 3 L β t' θ := by
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (x := θ₁ / |θ|) (y := 2)
    ((one_le_div hθ).2 hθ1) one_lt_two
  rw [le_div_iff₀ hθ] at hm1
  rw [div_lt_iff₀ hθ] at hm2
  have habs : |2 ^ (m + 1) * θ| = 2 ^ (m + 1) * |θ| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  have h1 := h (2 ^ (m + 1) * θ) (by rw [habs]; exact hm2.le) (by
    rw [habs, pow_succ]
    linarith)
  have h2 := h1.trans (fluxRatio_doubling_pow S hL hL4 hβ ht θ (m + 1))
  have h3 : (4 : ℝ) ^ (m + 1) * θ ^ 2 ≤ 4 * θ₁ ^ 2 := by
    have h4 : (4 : ℝ) ^ (m + 1) * θ ^ 2 = 4 * (2 ^ m * |θ|) ^ 2 := by
      rw [mul_pow, sq_abs, ← pow_mul, mul_comm m 2, pow_mul, pow_succ]
      norm_num
      ring
    rw [h4]
    gcongr
  have h5 : 0 ≤ 1 - fluxRatio S 3 L β t' θ := sub_nonneg.2 (fluxRatio_le_one S hL hL4 β t' θ)
  rw [div_le_iff₀ (by positivity)]
  calc c * θ ^ 2 ≤ 4 ^ (m + 1) * (1 - fluxRatio S 3 L β t' θ) * θ ^ 2 := by gcongr
    _ = (1 - fluxRatio S 3 L β t' θ) * (4 ^ (m + 1) * θ ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- **Proposition 12.1.** -/
theorem barrier_main (G : GoodCell S) :
    ∃ c > 0, ∃ ϑ₀ > 0, ∃ t₁ > 0, ∃ K > 0, ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₁ ≤ L → 4 ≤ L →
      ∀ t' μ ϑ θ : ℝ, 0 < t' → t' ≤ t₁ → |μ + 3 / 2 * G.K1 * t' ^ 2| ≤ G.ξ₀ 3 * t' ^ 2 → 0 ≤ ϑ →
        ϑ ≤ ϑ₀ → |θ| ≤ Real.pi / 2 →
        (K * (ϑ / L + 1 / (L : ℝ) ^ 4) ≤ θ ^ 2 → c * t' ^ 2 * θ ^ 2 * L ≤
          twistCost (S.shift μ) L (ϑ * t' ^ 2) t' (θ / L)) ∧
        c * t' ^ 2 * θ ^ 2 * L * (ϑ / (ϑ + ((L : ℝ) ^ 3)⁻¹)) ≤
          twistCost (S.shift μ) L (ϑ * t' ^ 2) t' (θ / L) := by
  obtain ⟨c, hc, ϑ₀, hϑ₀, hϑ₀1, t₁, ht₁, K, hK, L₁, h⟩ := barrier_all G
  obtain ⟨c₈, hc₈, hc₈def⟩ : ∃ c₈ : ℝ, 0 < c₈ ∧ c₈ = 1 - Real.exp (-(c * K)) := by
    refine ⟨_, ?_, rfl⟩
    have h1 : 0 < c * K := by positivity
    have h2 : Real.exp (-(c * K)) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by linarith)
    linarith
  refine ⟨min c (c₈ / (4 * K)), by positivity, ϑ₀, hϑ₀, t₁, ht₁, K, hK, max L₁ ⌈4 * K⌉₊, ?_⟩
  intro L _ hL hL₁ hL4 t' μ ϑ θ ht ht1 hμ hϑ hϑ1 hθ
  have hLpos : (0 : ℝ) < L := Lpos
  have ht2 : 0 < t' ^ 2 := by positivity
  have hL₁' : L₁ ≤ L := (le_max_left _ _).trans hL₁
  have hLK : 4 * K ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL₁)
  have hcost0 := twistCost_nonneg (S.shift μ) hL hL4 (mul_nonneg hϑ ht2.le) t' θ
  have hfirst : K * (ϑ / L + 1 / (L : ℝ) ^ 4) ≤ θ ^ 2 → min c (c₈ / (4 * K)) * t' ^ 2 * θ ^ 2 * L ≤
      twistCost (S.shift μ) L (ϑ * t' ^ 2) t' (θ / L) := by
    intro hθK
    refine le_trans ?_ (h L hL hL₁' hL4 t' μ ϑ θ ht ht1 hμ hϑ hϑ1 hθ hθK)
    have := min_le_left c (c₈ / (4 * K))
    gcongr
  refine ⟨hfirst, ?_⟩
  rcases hϑ.eq_or_lt with h0 | hpos
  · subst h0
    rw [zero_div, mul_zero]
    exact hcost0
  have hfrac : ϑ / (ϑ + ((L : ℝ) ^ 3)⁻¹) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  by_cases hθK : K * (ϑ / L + 1 / (L : ℝ) ^ 4) ≤ θ ^ 2
  · refine le_trans ?_ (hfirst hθK)
    exact mul_le_of_le_one_right (by positivity) hfrac
  have hθK' := (not_le.1 hθK).le
  by_cases hθ0 : θ = 0
  · rw [hθ0] at hcost0 ⊢
    simpa using hcost0
  -- the flux `θ₁`
  obtain ⟨θ₁, hθ₁, hθ₁2⟩ : ∃ θ₁ : ℝ, 0 < θ₁ ∧ θ₁ ^ 2 = K * (ϑ / L + 1 / (L : ℝ) ^ 4) := by
    have h1 : 0 < K * (ϑ / L + 1 / (L : ℝ) ^ 4) := by positivity
    exact ⟨Real.sqrt _, Real.sqrt_pos.2 h1, Real.sq_sqrt h1.le⟩
  have hθ₁le : 2 * θ₁ ≤ Real.pi / 2 := by
    have h1 : ϑ / L + 1 / (L : ℝ) ^ 4 ≤ 2 / L := by
      have h2 : ϑ / L ≤ 1 / L := by
        have := hϑ1.trans hϑ₀1
        gcongr
      have h3 : 1 / (L : ℝ) ^ 4 ≤ 1 / L := by
        have hL1 : (1 : ℝ) ≤ L := by
          have : (4 : ℝ) ≤ L := by exact_mod_cast hL4
          linarith
        refine one_div_le_one_div_of_le hLpos ?_
        exact le_self_pow₀ hL1 (by norm_num)
      have h4 : (2 : ℝ) / L = 1 / L + 1 / L := by ring
      linarith
    have h2 : θ₁ ^ 2 ≤ 1 / 2 := by
      rw [hθ₁2]
      calc K * (ϑ / L + 1 / (L : ℝ) ^ 4) ≤ K * (2 / L) := by gcongr
        _ ≤ 1 / 2 := by
          rw [mul_div_assoc', div_le_iff₀ hLpos]
          linarith
    have h3 := Real.pi_gt_three
    nlinarith
  have hT : 0 < ϑ * t' ^ 2 := by positivity
  have hlarge : ∀ θ' : ℝ, θ₁ ≤ |θ'| → |θ'| ≤ 2 * θ₁ →
      c₈ ≤ 1 - fluxRatio (S.shift μ) 3 L (1 / (ϑ * t' ^ 2)) t' θ' := by
    intro θ' h1 h2
    have h3 : θ₁ ^ 2 ≤ θ' ^ 2 := by
      rw [← sq_abs θ']
      exact pow_le_pow_left₀ hθ₁.le h1 2
    have h4 := h L hL hL₁' hL4 t' μ ϑ θ' ht ht1 hμ hϑ hϑ1 (h2.trans hθ₁le) (hθ₁2 ▸ h3)
    rw [twistCost_eq_log _ hT] at h4
    have hz := fluxRatio_pos (d := 3) (L := L) (S.shift μ) (1 / (ϑ * t' ^ 2)) t' θ'
    generalize fluxRatio (S.shift μ) 3 L (1 / (ϑ * t' ^ 2)) t' θ' = z at h4 hz ⊢
    have h5 : c * K ≤ -Real.log z := by
      have h6 : ϑ * t' ^ 2 * (c * K) ≤ ϑ * t' ^ 2 * -Real.log z := by
        calc ϑ * t' ^ 2 * (c * K) ≤ c * t' ^ 2 * θ₁ ^ 2 * L := by
              rw [hθ₁2]
              have h7 : c * t' ^ 2 * (K * (ϑ / L + 1 / (L : ℝ) ^ 4)) * L =
                  ϑ * t' ^ 2 * (c * K) + c * t' ^ 2 * K * (1 / (L : ℝ) ^ 3) := by
                field_simp
              rw [h7]
              exact le_add_of_nonneg_right (by positivity)
          _ ≤ c * t' ^ 2 * θ' ^ 2 * L := by gcongr
          _ ≤ _ := h4
          _ = _ := by ring
      exact le_of_mul_le_mul_left h6 hT
    have h8 : z ≤ Real.exp (-(c * K)) := by
      rw [← Real.exp_log hz]
      exact Real.exp_le_exp.2 (by linarith)
    rw [hc₈def]
    linarith
  have hθpos : 0 < |θ| := abs_pos.2 hθ0
  have hθle : |θ| ≤ θ₁ := by
    refine le_of_sq_le_sq ?_ hθ₁.le
    rw [sq_abs, hθ₁2]
    exact hθK'
  have key := flux_small (S.shift μ) hL hL4 (one_div_pos.2 hT) ht hθ₁ hlarge hθpos hθle
  rw [twistCost_eq_log _ hT]
  have hz := fluxRatio_pos (d := 3) (L := L) (S.shift μ) (1 / (ϑ * t' ^ 2)) t' θ
  generalize fluxRatio (S.shift μ) 3 L (1 / (ϑ * t' ^ 2)) t' θ = z at key hz ⊢
  have hlog := Real.log_le_sub_one_of_pos hz
  calc min c (c₈ / (4 * K)) * t' ^ 2 * θ ^ 2 * L * (ϑ / (ϑ + ((L : ℝ) ^ 3)⁻¹))
      ≤ c₈ / (4 * K) * t' ^ 2 * θ ^ 2 * L * (ϑ / (ϑ + ((L : ℝ) ^ 3)⁻¹)) := by
        have := min_le_right c (c₈ / (4 * K))
        gcongr
    _ = ϑ * t' ^ 2 * (c₈ * θ ^ 2 / (4 * θ₁ ^ 2)) := by
        rw [hθ₁2]
        field_simp
    _ ≤ ϑ * t' ^ 2 * (1 - z) := by gcongr
    _ ≤ ϑ * t' ^ 2 * -Real.log z := by
        refine mul_le_mul_of_nonneg_left ?_ hT.le
        linarith
    _ = _ := by ring

end MeissnerFlux.Barrier
