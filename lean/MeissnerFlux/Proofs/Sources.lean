-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.LatticeOps
public import MeissnerFlux.Proofs.SourcesFinal

/-!
# The pair operators of one window (Sections 3.3 and 12.2)

Everything that the later sections use about sources in windows of imaginary time.
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator

theorem shift_zero {C : Type} [Fintype C] (S : CellData C) : S.shift 0 = S := by
  have h0 : shiftPoly C 0 = 0 := by
    unfold shiftPoly densityPoly word
    simp
  have hham : S.ham + shiftPoly C 0 = S.ham := by rw [h0, add_zero]
  unfold CellData.shift
  cases S
  simp only at hham
  simp only [hham]

/-- The part `Φ^-_x` of the pair field with annihilation operators. -/
noncomputable def pairMinus {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]
    (S : CellData C) (x : Torus d L) : Op (Mode d L C) := ((eps x : ℤ) : ℂ) • pairOp S x

/-- The coefficients `u(r) = e^{iγ} (e^{-iα} y(r) - e^{iα} y(r-1))`, equation (u). -/
noncomputable def srcCoeff {L : ℕ} (γ α : ℝ) (y : ZMod L → ℝ) (r : ZMod L) : ℂ :=
  Complex.exp (Complex.I * γ) * (Complex.exp (-(Complex.I * α)) * y r -
    Complex.exp (Complex.I * α) * y (r - 1))

/-- The operator `∑_{x ∈ R} (u(x_1) p_x + conj(u(x_1)) p_x†)`. -/
noncomputable def srcOp {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]
    (p : Torus d L → Op (Mode d L C)) (R : Finset (Torus d L)) (u : ZMod L → ℂ) :
    Op (Mode d L C) :=
  ∑ x ∈ R, (u (x 0) • p x + starRingEnd ℂ (u (x 0)) • (p x)ᴴ)

/-- **Lemma 3.4, Corollary 3.5, Lemma 12.2 (first part) and Lemma 12.4.** For short windows there
are operators `p_x`, close to `s² Φ^-_x`, for which the infrared bound and the bound for the gain
of free energy in a pair field hold. The constants depend only on `d`, the signs `κ`, the
coefficients `f` and an upper bound for the norm of the Hamiltonian of a cell. -/
theorem exists_sources {d : ℕ} [NeZero d] (hd : 2 ≤ d) {C : Type} [Fintype C] (κ : C → ℤˣ)
    (f : C → C → ℝ) (R₀ : ℝ) :
    ∃ s₀ > 0, ∃ c₀ > 0, ∃ K > 0, s₀ ≤ 1 ∧ ∀ S₀ : CellData C, S₀.kappa = κ → S₀.f = f →
      cellNorm S₀ ≤ R₀ → ∀ s : ℝ, 0 < s → s ≤ s₀ →
      -- the operator of one cell without hopping
      ∃ q : CellOp C, cellNum C * q - q * cellNum C = (-2 : ℂ) • q ∧
        q.map (starRingEnd ℂ) = q ∧ ‖q - ((s ^ 2 : ℝ) : ℂ) • cellPair S₀‖ ≤ K * s ^ 3 ∧
      ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → ∀ t' h μ α : ℝ, 0 < t' → t' ≤ 1 → 0 ≤ h → h ≤ 1 →
        |μ| ≤ 1 → ∃ p : Torus d L → Op (Mode d L C),
          (∀ x, ‖p x - ((s ^ 2 : ℝ) : ℂ) • pairMinus S₀ x‖ ≤ K * s ^ 3) ∧
          (h = 0 → ∀ x, totalNum d L C * p x - p x * totalNum d L C = (-2 : ℂ) • p x) ∧
          (∀ x, ‖p x + (p x)ᴴ - ((eps x : ℤ) : ℂ) • cellMap S₀ x (q + qᴴ)‖ ≤
            K * (t' + |μ| + h)) ∧
          ∀ n : ℕ, 2 ≤ n →
            -- infrared bounds
            (h = 0 → ∀ k : Torus d L, (∃ j, j ≠ 0 ∧ k j ≠ 0) →
              qForm (hamGen (S₀.shift μ) t' h (twist d L α)) s n
                (fourierOp (fun x => p x + (p x)ᴴ) k) ≤ K / (t' ^ 2 * bigEperp k)) ∧
            (h = 0 → α = 0 → ∀ k : Torus d L, k ≠ 0 →
              qForm (hamGen (S₀.shift μ) t' h (twist d L α)) s n
                (fourierOp (fun x => p x + (p x)ᴴ) k) ≤ K / (t' ^ 2 * bigE k)) ∧
            -- the gain of free energy in a pair field on some lines
            (∀ (γ : ℝ) (R : Finset (Torus d L)) (y : ZMod L → ℝ), (∀ x, x + unitVec 0 ∈ R ↔ x ∈ R) →
              t' / (4 * s * fSum S₀) * s ^ 2 * ∑ x ∈ R, ‖srcCoeff γ α y (x 0)‖ ≤ c₀ →
              (t' / (4 * s * fSum S₀)) ^ 2 * s ^ 4 * ∑ x ∈ R, y (x 0) ^ 2 ≤ c₀ →
              freeEnergyAt (1 / (n * s)) (hamGen (S₀.shift μ) t' h (twist d L α)) -
                  freeEnergyAt (1 / (n * s)) (hamGen (S₀.shift μ) t' h (twist d L α) -
                    ((t' / (4 * s * fSum S₀) / s : ℝ) : ℂ) • srcOp p R (srcCoeff γ α y)) ≤
                K / s * ∑ x ∈ R, y (x 0) ^ 2 + (R.card : ℝ) / (L : ℝ) ^ d *
                  (freeEnergyAt (1 / (n * s)) (hamGen (S₀.shift μ) t' h (twist d L α)) -
                    freeEnergyAt (1 / (n * s)) (hamGen (S₀.shift μ) t' h
                      (0 : Bond d L → ℝ)))) := by
  classical
  set F : ℝ := ∑ i : C, ∑ j : C, |f i j| with hF
  obtain ⟨s₁, hs₁, K, hK1, hs₁1, hev⟩ := Src.exists_evo_bounds d C F R₀
  obtain ⟨Kd, hKd1, hKd⟩ := Src.exists_sum_exp_tdist d
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- the constants
  set Kq : ℝ := 1 + Real.exp (2 * |R₀|) * (1 + 2 * |R₀|) with hKq
  have hexpR : 0 < Real.exp (2 * |R₀|) := Real.exp_pos _
  have hKq1 : 1 ≤ Kq := by
    have : 0 ≤ Real.exp (2 * |R₀|) * (1 + 2 * |R₀|) := by positivity
    linarith
  set G : ℝ := 96 * Real.exp 1 + 32 * Real.exp 3 * Kd with hG
  have hG0 : 0 < G := by positivity
  set c₁ : ℝ := 4 * K ^ 2 * F + 192 * K ^ 4 * F ^ 2 + 2 * (Real.exp 1 * (4 * K ^ 4 * F ^ 2 * G)) + 1
    with hc₁
  have hK0 : 0 < K := by linarith
  have hc₁0 : 1 ≤ c₁ := by
    have : 0 ≤ 4 * K ^ 2 * F + 192 * K ^ 4 * F ^ 2 + 2 * (Real.exp 1 * (4 * K ^ 4 * F ^ 2 * G)) := by
      positivity
    linarith
  set k₁ : ℝ := 2 * F * Kq ^ 2 with hk₁
  set k₂ : ℝ := 2 * F * K ^ 2 with hk₂
  set k₃ : ℝ := 16 * F * K ^ 2 with hk₃
  set k₄ : ℝ := 16 * F ^ 2 + 4 * K ^ 4 * F ^ 2 * (2 * (Kd * (16 * d)) + 16) with hk₄
  set k₅ : ℝ := Real.exp 1 * (K ^ 4 * G) + 1 with hk₅
  have hk₁0 : 0 ≤ k₁ := by positivity
  have hk₂0 : 0 ≤ k₂ := by positivity
  have hk₃0 : 0 ≤ k₃ := by positivity
  have hk₄0 : 0 ≤ k₄ := by positivity
  have hk₅0 : 0 < k₅ := by positivity
  set KK : ℝ := k₁ + k₂ + k₃ + k₄ + k₅ with hKK
  refine ⟨s₁, hs₁, 1 / c₁, by positivity, KK, by positivity, hs₁1, ?_⟩
  intro S₀ hκ hf hR s hs hss
  have hSF : fSum S₀ = F := by
    unfold fSum
    rw [hf]
  have hFpos : 0 < F := hSF ▸ Src.fSum_pos S₀
  have hs1 : s ≤ 1 := hss.trans hs₁1
  have hR0 : 0 ≤ R₀ := (norm_nonneg _).trans hR
  obtain ⟨q, hq, hqnum, hqreal, hqs⟩ := Src.exists_qlim S₀ hR hs.le hs1 hKq1
    (by
      rw [hKq, abs_of_nonneg hR0]
      have := Real.exp_pos (2 * R₀)
      nlinarith [mul_nonneg this.le hR0])
    (by
      rw [hKq, abs_of_nonneg hR0]
      have := Real.exp_pos (2 * R₀)
      nlinarith)
  refine ⟨q, hqnum, hqreal, hqs.trans ?_, ?_⟩
  · rw [hSF]
    have h1 : F * (s ^ 2 * (2 * Kq * (Kq * s))) = k₁ * s ^ 3 := by
      rw [hk₁]
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  intro L _ hL hL4 t' h μ α ht0 ht1 hh0 hh1 hμ
  set S := S₀.shift μ with hS
  set A : Bond d L → ℝ := twist d L α with hA
  set H := hamGen S t' h A with hH
  have hHh : H.IsHermitian := hamGen_isHermitian S t' h A
  have hSF' : fSum S = F := hSF
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hev S₀ hSF hR L t' h μ A ht0.le ht1 hh0 hh1 hμ
  have htm : ∀ (M : ℕ) (τ : Fin M), |Src.tm s τ| ≤ s₁ := fun M τ =>
    (Src.abs_tm_le hs.le τ).trans hss
  have hB : ∀ M, 0 < M → Src.LetterBounds H s M K := fun M _ =>
    ⟨hK1, fun e => hb1 _ (htm M _) _, fun e e' => hb2 _ _ (htm M _) (htm M _) _ _⟩
  have hl1 : ∀ (M : ℕ) (τ : Fin M) (l : PLetter d L C),
      ‖Src.evo H (Src.tm s τ) (letterOp l)‖ ≤ K := fun M τ l => hb1 _ (htm M τ) l
  obtain ⟨p, hp, hps⟩ := Src.exists_plim S hs.le hK1 hl1 fun M τ l =>
    (hb3 _ (htm M τ) l).trans (mul_le_mul_of_nonneg_left (Src.abs_tm_le hs.le τ) hK0.le)
  have hμ0 := abs_nonneg μ
  set c := Src.cW S s K with hc
  have hcval : c = 2 * K ^ 2 * F * s ^ 2 := by
    rw [hc, Src.cW, hSF']
  have hBpos : 0 < srcB S t' s := Src.srcB_pos S ht0 hs
  have hBval : srcB S t' s = 4 * s * F / t' := by rw [srcB, hSF']
  have hKdL : ∀ x : Torus d L, ∑ y, Real.exp (-(Src.tdist x y : ℝ)) ≤ Kd := fun x => hKd L x
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
  have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs.le hs1
  have ht2 : t' ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht1
  have ht2pos : 0 < t' ^ 2 := by positivity
  -- the constant of the infrared bounds
  have hIR : srcB S t' s ^ 2 + Src.errC S d s K Kd ≤ KK / t' ^ 2 := by
    have h1 : srcB S t' s ^ 2 = 16 * F ^ 2 * s ^ 2 / t' ^ 2 := by
      rw [hBval, div_pow]
      ring
    have h2 : Src.errC S d s K Kd = 4 * K ^ 4 * F ^ 2 * (2 * (Kd * (16 * d)) + 16) * s ^ 4 := by
      unfold Src.errC
      rw [← hc, hcval]
      ring
    have h3 : 0 ≤ 4 * K ^ 4 * F ^ 2 * (2 * (Kd * (16 * d)) + 16) := by positivity
    rw [h1, h2, le_div_iff₀ ht2pos, add_mul, div_mul_cancel₀ _ ht2pos.ne']
    have h4 : 16 * F ^ 2 * s ^ 2 ≤ 16 * F ^ 2 := mul_le_of_le_one_right (by positivity) hs2
    have h5 : 4 * K ^ 4 * F ^ 2 * (2 * (Kd * (16 * d)) + 16) * s ^ 4 * t' ^ 2 ≤
        4 * K ^ 4 * F ^ 2 * (2 * (Kd * (16 * d)) + 16) := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right h3 (mul_le_one₀ hs4 ht2pos.le ht2)
    linarith
  refine ⟨p, fun x => (hps x).trans ?_, fun hh x => ?_, fun x => ?_, fun n hn => ⟨?_, ?_, ?_⟩⟩
  · rw [hSF']
    have h1 : F * (s ^ 2 * (2 * K * (K * s))) = k₂ * s ^ 3 := by
      rw [hk₂]
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine Src.plim_charge hp ?_ x
    rw [hH, hh]
    exact Src.commute_num_hamGen S t' A
  · set e : ℝ := t' + |μ| + h with he
    have he0 : 0 ≤ e := by positivity
    have he3 : e ≤ 3 := by linarith
    refine (Src.plim_sub_cell_le S₀ μ hHh (δ := K * e) (by positivity) hB hl1
      (fun M τ l => hb4 _ (htm M τ) l) hp hq x).trans ?_
    rw [hSF]
    calc 2 * (F * (s ^ 2 * (2 * (K + K * e) * (K * e))))
        ≤ 2 * (F * (1 * (2 * (K + K * 3) * (K * e)))) := by gcongr
      _ = k₃ * e := by
          rw [hk₃]
          ring
      _ ≤ KK * e := mul_le_mul_of_nonneg_right (by linarith) he0
  · intro hh k hk
    obtain ⟨j, hj0, hj⟩ := hk
    have hE := Src.sum_cos_pos k (Finset.univ.filter fun j : Fin d => j ≠ 0)
      (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj0⟩) hj
    have key := Src.infrared_fourier S hL4 ht0 hs hn A hB hp hKdL
      (Finset.univ.filter fun j : Fin d => j ≠ 0)
      (fun b hb => by simp [hA, twist, (Finset.mem_filter.1 hb).2])
      (fun y hy => Zlim_perp_le S hL hL4 ht0 hs h 0 α n _ fun _ b hb =>
        hy b (by simp [hb])) k hE
    refine key.trans ((div_le_div_of_nonneg_right hIR hE.le).trans (le_of_eq ?_))
    rw [div_div]
    rfl
  · intro hh hα k hk
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
    have hE := Src.sum_cos_pos k Finset.univ (Finset.mem_univ j) hj
    have hA0 : A = 0 := by
      funext b
      simp [hA, twist, hα]
    have key := Src.infrared_fourier S hL4 ht0 hs hn A hB hp hKdL Finset.univ
      (fun b _ => by rw [hA0]; rfl)
      (fun y _ => (Zlim_le_zero S hL hL4 ht0 hs h 0 n A _).trans (by rw [hA0])) k hE
    refine key.trans ((div_le_div_of_nonneg_right hIR hE.le).trans (le_of_eq ?_))
    rw [div_div]
    rfl
  · intro γ R y hRl h1 h2
    set lam : ℝ := t' / (4 * s * fSum S₀) with hlam
    have hlamB : (srcB S t' s)⁻¹ = lam := by
      rw [hBval, hlam, hSF, inv_div]
    have hlamv : lam = t' / (4 * s * F) := by rw [hlam, hSF]
    set Y : ℝ := ∑ x ∈ R, y (x 0) ^ 2 with hY
    have hY0 : 0 ≤ Y := Finset.sum_nonneg fun x _ => sq_nonneg _
    set U : ℝ := ∑ x ∈ R, ‖Src.uco γ α y (x 0)‖ with hU
    have h1' : lam * s ^ 2 * U ≤ 1 / c₁ := h1
    have hc₁pos : 0 < c₁ := by linarith
    have hfrac : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b * c₁ → ∀ {z : ℝ}, z ≤ 1 / c₁ → a * z ≤ b := by
      intro a b ha hab z hz
      calc a * z ≤ a * (1 / c₁) := mul_le_mul_of_nonneg_left hz ha
        _ = a / c₁ := by ring
        _ ≤ b := (div_le_iff₀ hc₁pos).2 hab
    have hp1 : 0 ≤ 4 * K ^ 2 * F := by positivity
    have hp2 : 0 ≤ 192 * K ^ 4 * F ^ 2 := by positivity
    have hp3 : 0 ≤ 2 * (Real.exp 1 * (4 * K ^ 4 * F ^ 2 * G)) := by positivity
    have hfld : Src.fldC S s K Kd = 4 * K ^ 4 * F ^ 2 * G * s ^ 4 := by
      unfold Src.fldC
      rw [← hc, hcval, hG]
      ring
    have e1 : c * (2 * ((srcB S t' s)⁻¹ * U)) ≤ 1 := by
      have h3 : c * (2 * ((srcB S t' s)⁻¹ * U)) = 4 * K ^ 2 * F * (lam * s ^ 2 * U) := by
        rw [hlamB, hcval]
        ring
      rw [h3]
      exact hfrac hp1 (by rw [one_mul]; linarith) h1'
    have e2 : 16 * c ^ 2 * ((srcB S t' s)⁻¹ ^ 2 * Y) ≤ 1 / 3 := by
      have h3 : 16 * c ^ 2 * ((srcB S t' s)⁻¹ ^ 2 * Y) =
          64 * K ^ 4 * F ^ 2 * (lam ^ 2 * s ^ 4 * Y) := by
        rw [hlamB, hcval]
        ring
      rw [h3]
      exact hfrac (by positivity) (by linarith) h2
    have e3 : Real.exp 1 * (Src.fldC S s K Kd * ((srcB S t' s)⁻¹ ^ 2 * Y)) ≤ 1 / 2 := by
      have h3 : Real.exp 1 * (Src.fldC S s K Kd * ((srcB S t' s)⁻¹ ^ 2 * Y)) =
          Real.exp 1 * (4 * K ^ 4 * F ^ 2 * G) * (lam ^ 2 * s ^ 4 * Y) := by
        rw [hlamB, hfld]
        ring
      rw [h3]
      exact hfrac (by positivity) (by linarith) h2
    have hn0 : 0 < n := by omega
    have key := Src.field_bound S hL hL4 ht0 hs hn0 γ α hB hp hKdL R hRl y e1 e2 e3
    rw [Src.partitionGen_eq, Src.partitionGen_eq, hlamB, mul_div_assoc] at key
    have hOh : (∑ x ∈ R, (Src.uco γ α y (x 0) • p x +
        starRingEnd ℂ (Src.uco γ α y (x 0)) • (p x)ᴴ)).IsHermitian := by
      refine isHermitian_finset_sum _ _ fun x _ => ?_
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose, add_comm]
      simp
    have hgain := Src.free_energy_gain hHh (hamGen_isHermitian S t' h 0) hOh hs hn0 key
    refine hgain.trans (add_le_add ?_ le_rfl)
    have h4 : Src.fldC S s K Kd * lam ^ 2 = K ^ 4 * G / 4 * (s ^ 2 * t' ^ 2) := by
      rw [hfld, hlamv]
      field_simp
    have h5 : Src.fldC S s K Kd * (lam ^ 2 * Y) ≤ K ^ 4 * G / 4 * Y := by
      rw [← mul_assoc, h4]
      refine mul_le_mul_of_nonneg_right ?_ hY0
      exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ hs2 ht2pos.le ht2)
    have h6 : 2 * (Real.exp 1 * (Src.fldC S s K Kd * (lam ^ 2 * Y))) + Y / 2 ≤ KK * Y := by
      have h7 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos 1).le
      have h8 : k₅ * Y ≤ KK * Y := mul_le_mul_of_nonneg_right (by linarith) hY0
      have h9 : 0 ≤ Real.exp 1 * (K ^ 4 * G / 4 * Y) := by positivity
      have h10 : k₅ * Y = 4 * (Real.exp 1 * (K ^ 4 * G / 4 * Y)) + Y := by
        rw [hk₅]
        ring
      linarith
    calc 1 / s * (2 * (Real.exp 1 * (Src.fldC S s K Kd * (lam ^ 2 * Y))) + Y / 2)
        ≤ 1 / s * (KK * Y) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = KK / s * Y := by ring

end MeissnerFlux
