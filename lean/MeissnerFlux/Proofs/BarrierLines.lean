-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.BarrierGain

/-!
# The weight at some wave vectors costs free energy (Sections 12.3 and 12.5)

The result of this file, `barrier_gain`, is the only fact about sources that the proof of the barrier
uses.
-/

@[expose] public section

namespace MeissnerFlux.Barrier

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {L : ℕ} [NeZero L] {C : Type} [Fintype C] {S : CellData C}

/-- Each temperature `T ≤ 1` belongs to a number `n ≥ 2` of windows with a length in
`[s₁ / 2, s₁]`. -/
theorem exists_window {s₁ T : ℝ} (hs₁ : 0 < s₁) (hs₁2 : s₁ ≤ 1 / 2) (hT : 0 < T) (hT1 : T ≤ 1) :
    ∃ (n : ℕ) (s : ℝ), 2 ≤ n ∧ s₁ / 2 ≤ s ∧ s ≤ s₁ ∧ T = 1 / (n * s) := by
  set x : ℝ := 1 / (T * s₁) with hx
  have hTs : 0 < T * s₁ := by positivity
  have hx2 : 2 ≤ x := by
    rw [hx, le_div_iff₀ hTs]
    nlinarith
  have hn1 : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  have hn2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hnpos : (0 : ℝ) < ⌈x⌉₊ := by linarith
  have hxT : x * (T * s₁) = 1 := div_mul_cancel₀ _ hTs.ne'
  refine ⟨⌈x⌉₊, 1 / (⌈x⌉₊ * T), ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hx2.trans hn1
  · rw [le_div_iff₀ (by positivity)]
    have h1 : (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hTs.le
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_right hn1 hTs.le
    nlinarith
  · field_simp

/-- The weights of the parts that do not act on the doublets, for one wave vector. -/
noncomputable def errWave (T : ℝ) (H : Op (Mode 3 L C)) (X X' E : Torus 3 L → Op (Mode 3 L C))
    (k : Torus 3 L) : ℝ :=
  ((L : ℝ) ^ 3)⁻¹ * ((L : ℝ) ^ 3)⁻¹ * (waveSq T H (fun x => (X x)ᴴ) k + waveSq T H X' k +
    waveSq T H E k + waveSq T H (fun x => (E x)ᴴ) k)

theorem errWave_nonneg {H : Op (Mode 3 L C)} (hH : H.IsHermitian) (T : ℝ)
    (X X' E : Torus 3 L → Op (Mode 3 L C)) (k : Torus 3 L) : 0 ≤ errWave T H X X' E k := by
  have h1 := waveSq_nonneg hH T (fun x => (X x)ᴴ) k
  have h2 := waveSq_nonneg hH T X' k
  have h3 := waveSq_nonneg hH T E k
  have h4 := waveSq_nonneg hH T (fun x => (E x)ᴴ) k
  unfold errWave
  positivity

theorem cube_pos : (0 : ℝ) < (L : ℝ) ^ 3 := by
  have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  positivity

theorem sum_errWave_le (G : GoodCell S) {R a t' μ α : ℝ} {p X X' E : Torus 3 L → Op (Mode 3 L C)}
    (h : PairSplit G R a t' μ α p X X' E) {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ t' ^ 2) :
    ∑ k, errWave T (hamTwist (S.shift μ) 3 L t' α) X X' E k ≤ (2 * R + 2 * R ^ 2) * t' ^ 2 := by
  set H := hamTwist (S.shift μ) 3 L t' α with hH
  have hHh : H.IsHermitian := hamTwist_isHermitian _ _ _
  have hL := cube_pos (L := L)
  have hcard : (Finset.univ : Finset (Torus 3 L)).card = L ^ 3 := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have bound : ∀ (A : Torus 3 L → Op (Mode 3 L C)) (r : ℝ),
      (∀ x, (thermal T H ((A x)ᴴ * A x)).re ≤ r) →
      ∑ k, waveSq T H A k ≤ (L : ℝ) ^ 3 * ((L : ℝ) ^ 3 * r) := by
    intro A r hA
    rw [sum_waveSq hHh]
    refine mul_le_mul_of_nonneg_left ?_ hL.le
    refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => hA x).trans ?_
    rw [hcard, nsmul_eq_mul]
    push_cast
    rfl
  have hE : ∀ x, ‖E x‖ ^ 2 ≤ R ^ 2 * t' ^ 2 := fun x => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.norm_E x) 2
  have b1 := bound (fun x => (X x)ᴴ) (R * t' ^ 2) fun x => by
    rw [Matrix.conjTranspose_conjTranspose]
    exact h.small_X T hT hT1 x
  have b2 := bound X' (R * t' ^ 2) fun x => h.small_X' T hT hT1 x
  have b3 := bound E (R ^ 2 * t' ^ 2) fun x => (thermal_sq_le_norm hHh T _).trans (hE x)
  have b4 := bound (fun x => (E x)ᴴ) (R ^ 2 * t' ^ 2) fun x =>
    (thermal_sq_le_norm hHh T _).trans (by rw [Matrix.l2_opNorm_conjTranspose]; exact hE x)
  unfold errWave
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  generalize ∑ k, waveSq T H (fun x => (X x)ᴴ) k = w₁ at *
  generalize ∑ k, waveSq T H X' k = w₂ at *
  generalize ∑ k, waveSq T H E k = w₃ at *
  generalize ∑ k, waveSq T H (fun x => (E x)ᴴ) k = w₄ at *
  calc ((L : ℝ) ^ 3)⁻¹ * ((L : ℝ) ^ 3)⁻¹ * (w₁ + w₂ + w₃ + w₄)
      ≤ ((L : ℝ) ^ 3)⁻¹ * ((L : ℝ) ^ 3)⁻¹ * ((L : ℝ) ^ 3 * ((L : ℝ) ^ 3 * (R * t' ^ 2)) +
        (L : ℝ) ^ 3 * ((L : ℝ) ^ 3 * (R * t' ^ 2)) +
        (L : ℝ) ^ 3 * ((L : ℝ) ^ 3 * (R ^ 2 * t' ^ 2)) +
        (L : ℝ) ^ 3 * ((L : ℝ) ^ 3 * (R ^ 2 * t' ^ 2))) := by gcongr
    _ = _ := by
      have e1 : ((L : ℝ) ^ 3)⁻¹ * (L : ℝ) ^ 3 = 1 := inv_mul_cancel₀ hL.ne'
      generalize ((L : ℝ) ^ 3)⁻¹ = q at e1 ⊢
      generalize (L : ℝ) ^ 3 = q' at e1 ⊢
      linear_combination (2 * R + 2 * R ^ 2) * t' ^ 2 * (q * q' + 1) * e1

/-- The mean of `τ²` over all translations. -/
theorem sum_errSq_le {H : Op (Mode 3 L C)} (hH : H.IsHermitian) (T : ℝ)
    (X X' E : Torus 3 L → Op (Mode 3 L C)) (f : Torus 3 L → ℂ) :
    ∑ r : Torus 3 L, errSq T H X X' E (fun x => f (x - r)) ≤
      (L : ℝ) ^ 3 * ∑ k, (‖fhat f k‖ ^ 2 + ‖fhat f (-k)‖ ^ 2) * errWave T H X X' E k := by
  have hL := cube_pos (L := L)
  have adj : ∀ A : Torus 3 L → Op (Mode 3 L C),
      ∑ r : Torus 3 L, (thermal T H ((linOp A fun x => f (x - r))ᴴᴴ *
        (linOp A fun x => f (x - r))ᴴ)).re =
      ((L : ℝ) ^ 3)⁻¹ * ∑ k, ‖fhat f (-k)‖ ^ 2 * waveSq T H (fun x => (A x)ᴴ) k := by
    intro A
    have h1 := sum_translate_op hH T (fun x => (A x)ᴴ) fun x => starRingEnd ℂ (f x)
    simp only [fhat_conj, RCLike.norm_conj] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [linOp_adj]
  unfold errSq
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, adj, adj,
    sum_translate_op hH, sum_translate_op hH, ← mul_add, ← mul_add, ← mul_add,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := waveSq_nonneg hH T (fun x => (X x)ᴴ) k
  have h2 := waveSq_nonneg hH T X' k
  have h3 := waveSq_nonneg hH T E k
  have h4 := waveSq_nonneg hH T (fun x => (E x)ᴴ) k
  unfold errWave
  generalize waveSq T H (fun x => (X x)ᴴ) k = w₁ at *
  generalize waveSq T H X' k = w₂ at *
  generalize waveSq T H E k = w₃ at *
  generalize waveSq T H (fun x => (E x)ᴴ) k = w₄ at *
  have h5 := sq_nonneg ‖fhat f k‖
  have h6 := sq_nonneg ‖fhat f (-k)‖
  generalize ‖fhat f k‖ ^ 2 = u₁ at *
  generalize ‖fhat f (-k)‖ ^ 2 = u₂ at *
  have h7 : (L : ℝ) ^ 3 * ((u₁ + u₂) * (((L : ℝ) ^ 3)⁻¹ * ((L : ℝ) ^ 3)⁻¹ * (w₁ + w₂ + w₃ + w₄))) =
      ((L : ℝ) ^ 3)⁻¹ * ((u₁ + u₂) * (w₁ + w₂ + w₃ + w₄)) := by
    field_simp
  rw [h7]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [mul_nonneg h5 h1, mul_nonneg h6 h2, mul_nonneg h6 h3, mul_nonneg h5 h4]

/-! ### Translations of the lines -/

/-- The translated set of lines. -/
def shiftLines (Z : Finset (ZMod L × ZMod L)) (r : Torus 3 L) : Finset (ZMod L × ZMod L) :=
  Z.map (Equiv.addRight (r 1, r 2)).toEmbedding

theorem card_shiftLines (Z : Finset (ZMod L × ZMod L)) (r : Torus 3 L) :
    (shiftLines Z r).card = Z.card := Finset.card_map _

theorem lineFun_shift (α : ℝ) (y : ZMod L → ℝ) (Z : Finset (ZMod L × ZMod L)) (r : Torus 3 L) :
    (fun x => lineFun (srcCoeff 0 α y) Z (x - r)) =
      lineFun (srcCoeff 0 α fun a => y (a - r 0)) (shiftLines Z r) := by
  funext x
  have hmem : ((x - r) 1, (x - r) 2) ∈ Z ↔ (x 1, x 2) ∈ shiftLines Z r := by
    unfold shiftLines
    rw [Finset.mem_map_equiv, Equiv.addRight_symm]
    change ((x - r) 1, (x - r) 2) ∈ Z ↔ ((x 1, x 2) + -(r 1, r 2) : ZMod L × ZMod L) ∈ Z
    rw [Pi.sub_apply, Pi.sub_apply, Prod.neg_mk, Prod.mk_add_mk, ← sub_eq_add_neg,
      ← sub_eq_add_neg]
  have hu : srcCoeff 0 α y ((x - r) 0) = srcCoeff 0 α (fun a => y (a - r 0)) (x 0) := by
    unfold srcCoeff
    have h1 : (x - r) 0 - 1 = x 0 - 1 - r 0 := by
      rw [Pi.sub_apply]
      ring
    rw [h1]
    rfl
  unfold lineFun
  by_cases h : (x 1, x 2) ∈ shiftLines Z r
  · rw [ite_eq_left h, ite_eq_left (hmem.2 h), hu]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hmem.1 h')]

theorem sum_srcCoeff_shift (α : ℝ) (y : ZMod L → ℝ) (r₀ : ZMod L) (h : ℂ → ℝ) :
    ∑ a, h (srcCoeff 0 α (fun a => y (a - r₀)) a) = ∑ a, h (srcCoeff 0 α y a) := by
  refine Fintype.sum_equiv (Equiv.subRight r₀) _ _ fun a => ?_
  congr 1
  unfold srcCoeff
  have h1 : a - 1 - r₀ = a - r₀ - 1 := by ring
  simp only [h1, Equiv.subRight_apply]

/-! ### The estimate for one shell -/

/-- The inequality between real numbers in the proof of `barrier_gain`. -/
private lemma combine_le {C₆ Kd g₀ a₀ g φ η σ m w Y Y₀ N₂ T t' F₀ F₁ δ : ℝ} {n z : ℕ}
    (hC₆ : 0 ≤ C₆) (hKd : 0 ≤ Kd) (hg₀ : 0 ≤ g₀) (ha₀ : 0 ≤ a₀) (hφ : 0 ≤ φ) (hη : 0 ≤ η) (hσ : 0 < σ)
    (hm : 0 < m) (hz : 0 < z) (ht : 0 < t') (hT : 0 ≤ T) (hg : g₀ * t' ≤ g) (hw : 0 ≤ w)
    (hY : Y₀ ≤ Y) (hY0 : 0 ≤ Y₀) (hmσ : m * z ≤ σ) (hN₂ : N₂ ≤ z * w)
    (h1 : F₁ ≤ F₀ + η ^ 2 / (2 * σ ^ 2) * (Kd * t' ^ 2 * N₂) + 5 * T * η ^ 2 -
      g * φ * η * σ * a₀ / 2 * (n / z))
    (h2 : F₀ - F₁ ≤ C₆ * (n * (φ ^ 2 * Y₀)) + n * δ) :
    g₀ * a₀ / 2 * t' * η * φ * m * n ≤
      (C₆ + Kd + 5) * (n * φ ^ 2 * Y + η ^ 2 * t' ^ 2 * (w / (z * m ^ 2) + T / t' ^ 2)) + n * δ := by
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  have hg0 : 0 ≤ g := (by positivity : 0 ≤ g₀ * t').trans hg
  have e1 : g₀ * a₀ / 2 * t' * η * φ * m * n ≤ g * φ * η * σ * a₀ / 2 * (n / z) := by
    have h3 : m ≤ σ / z := by rwa [le_div_iff₀ hzr]
    calc g₀ * a₀ / 2 * t' * η * φ * m * n = (g₀ * t') * φ * η * m * a₀ / 2 * n := by ring
      _ ≤ g * φ * η * (σ / z) * a₀ / 2 * n := by gcongr
      _ = _ := by ring
  have e2 : η ^ 2 / (2 * σ ^ 2) * (Kd * t' ^ 2 * N₂) ≤ Kd * (η ^ 2 * t' ^ 2 * (w / (z * m ^ 2))) := by
    have h3 : (m * z) ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (by positivity) hmσ 2
    have h4 : N₂ / (2 * σ ^ 2) ≤ w / (z * m ^ 2) := by
      calc N₂ / (2 * σ ^ 2) ≤ z * w / (2 * σ ^ 2) := by gcongr
        _ ≤ z * w / (1 * (m * z) ^ 2) := by gcongr; norm_num
        _ = _ := by field_simp
    calc _ = Kd * (η ^ 2 * t' ^ 2 * (N₂ / (2 * σ ^ 2))) := by ring
      _ ≤ _ := by gcongr
  have e3 : 5 * T * η ^ 2 = 5 * (η ^ 2 * t' ^ 2 * (T / t' ^ 2)) := by field_simp
  have e4 : C₆ * (n * (φ ^ 2 * Y₀)) ≤ C₆ * (n * φ ^ 2 * Y) := by
    rw [mul_assoc (n : ℝ)]
    gcongr
  have p1 : 0 ≤ n * φ ^ 2 * Y := by
    have := hY0.trans hY
    positivity
  have p2 : 0 ≤ η ^ 2 * t' ^ 2 * (w / (z * m ^ 2)) := by positivity
  have p3 : 0 ≤ η ^ 2 * t' ^ 2 * (T / t' ^ 2) := by positivity
  rw [mul_add (η ^ 2 * t' ^ 2)]
  nlinarith [mul_nonneg hC₆ p2, mul_nonneg hC₆ p3, mul_nonneg hKd p1, mul_nonneg hKd p3]

/-- One of the translations is as good as the mean. -/
private lemma exists_translation (G : GoodCell S) (T t' μ α : ℝ)
    (X X' E : Torus 3 L → Op (Mode 3 L C)) (f : Torus 3 L → ℂ) {b M C₁ : ℝ} (hb : 0 ≤ b)
    (hC₁ : 0 ≤ C₁) (𝒦 : Finset (Torus 3 L))
    (h𝒦 : ∀ k ∈ 𝒦, b ≤ ‖fhat f k‖ ∧ b ≤ ‖fhat f (-k)‖)
    (hM : M ^ 2 ≤ ((L : ℝ) ^ 3)⁻¹ * ∑ k ∈ 𝒦, pairWeight G T t' μ α k) :
    ∃ r : Torus 3 L, b ^ 2 * M ^ 2 - C₁ * ∑ k, (‖fhat f k‖ ^ 2 + ‖fhat f (-k)‖ ^ 2) *
        errWave T (hamTwist (S.shift μ) 3 L t' α) X X' E k ≤
      (thermal T (hamTwist (S.shift μ) 3 L t' α)
        (fieldOp G (fun x => f (x - r)) * fieldOp G fun x => f (x - r))).re -
        C₁ * errSq T (hamTwist (S.shift μ) 3 L t' α) X X' E fun x => f (x - r) := by
  have hL3 := cube_pos (L := L)
  have hcard : (Finset.univ : Finset (Torus 3 L)).card = L ^ 3 := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have e1 := mean_field_ge G T t' μ α f hb 𝒦 h𝒦
  have e2 := mul_le_mul_of_nonneg_left
    (sum_errSq_le (hamTwist_isHermitian (S.shift μ) t' α) T X X' E f) hC₁
  have e3 : (L : ℝ) ^ 3 * M ^ 2 ≤ ∑ k ∈ 𝒦, pairWeight G T t' μ α k := by
    rwa [inv_mul_eq_div, le_div_iff₀ hL3, mul_comm] at hM
  have e4 := mul_le_mul_of_nonneg_left e3 (sq_nonneg b)
  obtain ⟨r, -, hr⟩ := Finset.exists_le_of_sum_le (s := (Finset.univ : Finset (Torus 3 L)))
    (f := fun _ => b ^ 2 * M ^ 2 - C₁ * ∑ k, (‖fhat f k‖ ^ 2 + ‖fhat f (-k)‖ ^ 2) *
        errWave T (hamTwist (S.shift μ) 3 L t' α) X X' E k)
    (g := fun r => (thermal T (hamTwist (S.shift μ) 3 L t' α)
        (fieldOp G (fun x => f (x - r)) * fieldOp G fun x => f (x - r))).re -
        C₁ * errSq T (hamTwist (S.shift μ) 3 L t' α) X X' E fun x => f (x - r))
    Finset.univ_nonempty (by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      push_cast
      refine le_trans (le_of_eq ?_) (sub_le_sub (e4.trans e1) e2)
      ring)
  exact ⟨r, hr⟩

theorem errSq_nonneg {H : Op (Mode 3 L C)} (hH : H.IsHermitian) (T : ℝ)
    (X X' E : Torus 3 L → Op (Mode 3 L C)) (f : Torus 3 L → ℂ) : 0 ≤ errSq T H X X' E f := by
  have n1 := thermal_sq_nonneg hH T (linOp X f)ᴴ
  have n2 := thermal_sq_nonneg hH T (linOp X' f)
  have n3 := thermal_sq_nonneg hH T (linOp E f)
  have n4 := thermal_sq_nonneg hH T (linOp E f)ᴴ
  unfold errSq
  exact add_nonneg (add_nonneg (add_nonneg n1 n2) n3) n4

theorem norm_fieldOp_le (G : GoodCell S) (u : ZMod L → ℂ) (Z : Finset (ZMod L × ZMod L)) :
    ‖fieldOp G (lineFun u Z)‖ ≤ 2 * ‖G.bar_lower‖ * (Z.card * ∑ a, ‖u a‖) := by
  unfold fieldOp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => norm_oTerm_le G _ x).trans ?_)
  rw [← Finset.mul_sum, sum_lineFun u Z (fun z => ‖z‖) (by simp)]

private lemma abs_sign_le (a : ℝ) : |((SignType.sign a : SignType) : ℝ)| ≤ 1 := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [sign_neg h]; simp
  · rw [h]; simp
  · rw [sign_pos h]; simp

/-- The bounds of Lemma 12.4 and Lemma 12.6 together, for given lines and all fields `φ`. -/
private lemma gain_lines (G : GoodCell S) {R a a₀ g₀ gw Kd C₆ C₇ c₀ t' μ α T δ : ℝ}
    {p X X' E : Torus 3 L → Op (Mode 3 L C)} (hps : PairSplit G R a t' μ α p X X' E)
    (ha₀ : 0 < a₀) (ha : a₀ ≤ |a|) (hR : 0 ≤ R) (hg₀ : 0 ≤ g₀) (hKd : 0 ≤ Kd) (hC₆ : 0 ≤ C₆)
    (hC₇ : 0 ≤ C₇) (ht : 0 < t') (hT : 0 ≤ T) (hgw : g₀ * t' ≤ gw)
    (hcost : ∀ (Z : Finset (ZMod L × ZMod L)) (y : ZMod L → ℝ),
      C₇ * t' * (Z.card * ∑ a, ‖srcCoeff 0 α y a‖) ≤ c₀ →
      C₇ ^ 2 * t' ^ 2 * (Z.card * ∑ a, y a ^ 2) ≤ c₀ →
      freeEnergyAt T (hamTwist (S.shift μ) 3 L t' α) -
          freeEnergyAt T (hamTwist (S.shift μ) 3 L t' α -
            (gw : ℂ) • srcOp p (lineSet Z) (srcCoeff 0 α y)) ≤
        C₆ * (Z.card * ∑ a, y a ^ 2) + Z.card * δ)
    (hdc : ∀ f : Torus 3 L → ℂ, ‖thermal T (hamTwist (S.shift μ) 3 L t' α)
      (dc (fieldOp G f) (hamTwist (S.shift μ) 3 L t' α))‖ ≤ Kd * t' ^ 2 * ∑ x, ‖f x‖ ^ 2)
    (y : ZMod L → ℝ) (Z : Finset (ZMod L × ZMod L)) {m v w Y σ : ℝ} (hZ : 0 < Z.card) (hm : 0 < m)
    (hmv : m ≤ v) (hσ : 0 < σ) (hσO : σ ^ 2 = (thermal T (hamTwist (S.shift μ) 3 L t' α)
      (fieldOp G (lineFun (srcCoeff 0 α y) Z) * fieldOp G (lineFun (srcCoeff 0 α y) Z))).re)
    (hmσ : m * Z.card ≤ σ) (hw : ∑ a, ‖srcCoeff 0 α y a‖ ^ 2 ≤ w)
    (hv : ∑ a, ‖srcCoeff 0 α y a‖ ≤ v) (hv' : 2 * ‖G.bar_lower‖ * ∑ a, ‖srcCoeff 0 α y a‖ ≤ v)
    (hY : ∑ a, y a ^ 2 ≤ Y)
    (hsmall : 4 * (36 / a₀ + 8 * ‖G.bar_lower‖ * R) / a₀ *
      (errSq T (hamTwist (S.shift μ) 3 L t' α) X X' E (lineFun (srcCoeff 0 α y) Z) +
        Z.card * w) ≤ σ ^ 2)
    {n : ℕ} {φ : ℝ} (hnZ : n ≤ Z.card) (hφ : 0 < φ) (hc1 : C₇ * t' * n * φ * v ≤ c₀)
    (hc2 : C₇ ^ 2 * t' ^ 2 * n * φ ^ 2 * Y ≤ c₀) :
    g₀ * a₀ / 2 * t' * (m / v) * φ * m * n ≤ (C₆ + Kd + 5) * (n * φ ^ 2 * Y +
      (m / v) ^ 2 * t' ^ 2 * (w / (Z.card * m ^ 2) + T / t' ^ 2)) + n * δ := by
  have hZr : (0 : ℝ) < Z.card := by exact_mod_cast hZ
  have hv0 : 0 < v := hm.trans_le hmv
  have hη : 0 < m / v := div_pos hm hv0
  have hη1 : m / v ≤ 1 := (div_le_one hv0).2 hmv
  have hηO : m / v * ‖fieldOp G (lineFun (srcCoeff 0 α y) Z)‖ ≤ σ := by
    have h1 : ‖fieldOp G (lineFun (srcCoeff 0 α y) Z)‖ ≤ Z.card * v := by
      refine (norm_fieldOp_le G _ Z).trans ?_
      calc 2 * ‖G.bar_lower‖ * (Z.card * ∑ a, ‖srcCoeff 0 α y a‖)
          = Z.card * (2 * ‖G.bar_lower‖ * ∑ a, ‖srcCoeff 0 α y a‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hv' hZr.le
    calc _ ≤ m / v * (Z.card * v) := mul_le_mul_of_nonneg_left h1 hη.le
      _ = m * Z.card := by field_simp
      _ ≤ σ := hmσ
  have hsum2 : ∑ x, ‖lineFun (srcCoeff 0 α y) Z x‖ ^ 2 ≤ Z.card * w := by
    rw [sum_lineFun _ Z (fun z => ‖z‖ ^ 2) (by simp)]
    exact mul_le_mul_of_nonneg_left hw hZr.le
  have hC₁0 : 0 ≤ 4 * (36 / a₀ + 8 * ‖G.bar_lower‖ * R) / a₀ := by positivity
  obtain ⟨Z₂, -, hZ₂c, hgain⟩ := gain_engine G hps ha₀ ha hR hT (srcCoeff 0 α y) Z hσ hσO (hdc _)
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum2) hC₁0).trans hsmall) hnZ hZ hη hη1 hηO
  have hgw0 : 0 ≤ gw := (mul_nonneg hg₀ ht.le).trans hgw
  have hg1 := hgain (gw * φ) (mul_nonneg hgw0 hφ.le)
  have hsg1 := abs_sign_le a
  generalize ((SignType.sign a : SignType) : ℝ) = sg at hsg1 hg1
  have hsg2 : sg ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hsg1
  have hw0 : 0 ≤ w := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hw
  have hY0 : 0 ≤ ∑ r, y r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnr : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hy1 : ∑ a, ‖srcCoeff 0 α (fun a => (sg * φ) * y a) a‖ ≤ φ * v := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv hφ.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a' _ => ?_
    have h3 : srcCoeff 0 α (fun a => (sg * φ) * y a) a' = ((sg * φ : ℝ) : ℂ) * srcCoeff 0 α y a' := by
      unfold srcCoeff
      push_cast
      ring
    rw [h3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hφ]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_of_le_one_left hφ.le hsg1
  have hy2 : ∑ a, ((sg * φ) * y a) ^ 2 ≤ φ ^ 2 * ∑ r, y r ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a' _ => ?_
    simp only [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact mul_le_of_le_one_left (sq_nonneg _) hsg2
  have hcst := hcost Z₂ (fun a => (sg * φ) * y a) ?_ ?_
  · rw [hZ₂c, srcOp_smul, smul_smul, ← Complex.ofReal_mul,
      show gw * (sg * φ) = gw * φ * sg by ring] at hcst
    refine combine_le (Y₀ := ∑ r, y r ^ 2) hC₆ hKd hg₀ ha₀.le hφ.le hη.le hσ hm hZ ht hT hgw hw0 hY
      hY0 hmσ hsum2 hg1 (hcst.trans (add_le_add ?_ le_rfl))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy2 hnr) hC₆
  · rw [hZ₂c]
    refine le_trans ?_ hc1
    calc _ ≤ C₇ * t' * (n * (φ * v)) := by gcongr
      _ = _ := by ring
  · rw [hZ₂c]
    refine le_trans ?_ hc2
    calc _ ≤ C₇ ^ 2 * t' ^ 2 * (n * (φ ^ 2 * Y)) := by
          have h3 := hy2.trans (mul_le_mul_of_nonneg_left hY (sq_nonneg φ))
          gcongr
      _ = _ := by ring

/-- The real numbers in the proof of `barrier_gain`, first part. -/
private lemma real_facts {C₁ K 𝓔 σ2 τ2 b M w z : ℝ} (hC₁ : 0 ≤ C₁) (hK : 2 * C₁ ≤ K) (hK4 : 4 ≤ K)
    (h𝓔 : 0 ≤ 𝓔) (hτ : 0 ≤ τ2) (hz : 0 < z) (hw : 0 ≤ w) (hbM : 0 < b * M)
    (hr : b ^ 2 * M ^ 2 - C₁ * 𝓔 ≤ σ2 - C₁ * τ2) (h1 : K * (𝓔 + z * w) ≤ b ^ 2 * M ^ 2) :
    C₁ * (τ2 + z * w) ≤ σ2 ∧ (b * M / 2) ^ 2 ≤ σ2 ∧ w / (z * (b * M / (2 * z)) ^ 2) ≤ 1 := by
  have hzw : 0 ≤ z * w := mul_nonneg hz.le hw
  have h2 : 2 * C₁ * (𝓔 + z * w) ≤ b ^ 2 * M ^ 2 :=
    (mul_le_mul_of_nonneg_right hK (by linarith)).trans h1
  have h3 : 0 ≤ C₁ * τ2 := mul_nonneg hC₁ hτ
  have h4 : 0 ≤ C₁ * (z * w) := mul_nonneg hC₁ hzw
  have h5 : 0 ≤ C₁ * 𝓔 := mul_nonneg hC₁ h𝓔
  have h6 : 0 ≤ (b * M) ^ 2 := sq_nonneg _
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have e1 : z * (b * M / (2 * z)) ^ 2 = b ^ 2 * M ^ 2 / (4 * z) := by
    field_simp
    norm_num
  have e2 : 0 < b ^ 2 * M ^ 2 := by
    rw [← mul_pow]
    positivity
  rw [e1, div_le_one (by positivity), le_div_iff₀ (by positivity)]
  have h7 : 4 * (𝓔 + z * w) ≤ b ^ 2 * M ^ 2 :=
    (mul_le_mul_of_nonneg_right hK4 (by linarith)).trans h1
  linarith

/-- The real numbers in the proof of `barrier_gain`, second part. -/
private lemma real_facts' {K₂ K Y m w z ϑ : ℝ} (hK₂ : 0 ≤ K₂) (hK : 16 * K₂ ≤ K) (hY : 0 ≤ Y)
    (hm : 0 < m) (hw : 0 ≤ w) (hz : 0 < z) (hϑ : 0 ≤ ϑ)
    (h2 : K * Y / (2 * m) ^ 2 * (w / (z * (2 * m) ^ 2) + ϑ) + 1 ≤ z) :
    K₂ * Y * (w / (z * m ^ 2) + ϑ) / m ^ 2 + 1 ≤ z := by
  refine le_trans (add_le_add ?_ le_rfl) h2
  have h3 : w / (z * (2 * m) ^ 2) = w / (z * m ^ 2) / 4 := by
    field_simp
    norm_num
  have h4 : 0 ≤ w / (z * m ^ 2) := by positivity
  rw [h3]
  generalize w / (z * m ^ 2) = x at h4 ⊢
  calc K₂ * Y * (x + ϑ) / m ^ 2 = 16 * K₂ * Y / (2 * m) ^ 2 * ((x + ϑ) / 4) := by
        field_simp
        ring
    _ ≤ K * Y / (2 * m) ^ 2 * (x / 4 + ϑ) := by
        have h7 : (x + ϑ) / 4 ≤ x / 4 + ϑ := by linarith
        have h8 : 0 ≤ K := by linarith
        gcongr

/-- **The estimate for the free energy of the twist.** If the pair field has the weight `M²` at the
wave vectors of `𝒦`, and if the Fourier coefficients of the sources are at least `b` there, then the
twist costs at least the free energy `c t'² L² (b M / |Z|)⁴ / (v² Y)`. -/
theorem barrier_gain (G : GoodCell S) (Cν : ℝ) {Cv : ℝ} (hCv : 0 < Cv) :
    ∃ c > 0, ∃ K > 0, ∃ t₁ > 0, t₁ ≤ 1 ∧ ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → ∀ t' μ T α : ℝ,
      0 < t' → t' ≤ t₁ → |μ| ≤ Cν * t' ^ 2 → 0 < T → T ≤ t' ^ 2 →
        ∃ e : Torus 3 L → ℝ, (∀ k, 0 ≤ e k) ∧ ∑ k, e k ≤ K * t' ^ 2 ∧
          ∀ (y : ZMod L → ℝ) (Z : Finset (ZMod L × ZMod L)) (𝒦 : Finset (Torus 3 L))
            (b v w Y M : ℝ), 0 < b → 0 < M →
            (∀ k ∈ 𝒦, b ≤ ‖fhat (lineFun (srcCoeff 0 α y) Z) k‖ ∧
              b ≤ ‖fhat (lineFun (srcCoeff 0 α y) Z) (-k)‖) →
            M ^ 2 ≤ ((L : ℝ) ^ 3)⁻¹ * ∑ k ∈ 𝒦, pairWeight G T t' μ α k →
            ∑ r, ‖srcCoeff 0 α y r‖ ≤ v → ∑ r, ‖srcCoeff 0 α y r‖ ^ 2 ≤ w → ∑ r, y r ^ 2 ≤ Y →
            v ^ 2 ≤ Cv * Y →
            K * (∑ k, (‖fhat (lineFun (srcCoeff 0 α y) Z) k‖ ^ 2 +
              ‖fhat (lineFun (srcCoeff 0 α y) Z) (-k)‖ ^ 2) * e k + Z.card * w) ≤ b ^ 2 * M ^ 2 →
            K * Y / (b * M / Z.card) ^ 2 *
              (w / (Z.card * (b * M / Z.card) ^ 2) + T / t' ^ 2) + 1 ≤ Z.card →
            c * t' ^ 2 * L ^ 2 * (b * M / Z.card) ^ 4 / (v ^ 2 * Y) ≤
              freeEnergyAt T (hamTwist (S.shift μ) 3 L t' α) -
                freeEnergyAt T (hamTwist (S.shift μ) 3 L t' 0) := by
  obtain ⟨s₁, hs₁, hs₁2, a₀, ha₀, R, hR, g₀, hg₀, C₆, hC₆, C₇, hC₇, c₀, hc₀, ta, hta, hta1, hsplit⟩ :=
    exists_pair_split G Cν
  obtain ⟨Kd, hKd, tb, htb, hdc⟩ := double_comm_le G 3 Cν
  have hl0 : 0 ≤ ‖G.bar_lower‖ := norm_nonneg _
  obtain ⟨cO, hcO⟩ : ∃ cO : ℝ, cO = 2 * ‖G.bar_lower‖ + 1 := ⟨_, rfl⟩
  have hcO1 : 1 ≤ cO := by linarith
  have hcO0 : 0 < cO := by linarith
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 4 * (36 / a₀ + 8 * ‖G.bar_lower‖ * R) / a₀ := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by
    rw [hC₁]
    positivity
  obtain ⟨c₂, hc₂, K₂, hK₂, tc, htc, hopt⟩ := barrier_opt (c₅ := g₀ * a₀ / 2) (C₆ := C₆ + Kd + 5)
    (C₇ := C₇) (c₀ := c₀) (Cv := cO ^ 2 * Cv) (by positivity) (by positivity) hC₇ hc₀ (by positivity)
  obtain ⟨K, hK0, hKa, hKb, hKc, hKd'⟩ : ∃ K : ℝ, 0 < K ∧ 2 * R + 2 * R ^ 2 ≤ K ∧ 2 * C₁ ≤ K ∧
      16 * K₂ ≤ K ∧ 4 ≤ K := by
    have h1 : 0 ≤ 2 * R + 2 * R ^ 2 := by positivity
    exact ⟨(2 * R + 2 * R ^ 2) + 2 * C₁ + 16 * K₂ + 4, by positivity, by linarith, by linarith,
      by linarith, by linarith⟩
  refine ⟨c₂ / (16 * cO ^ 2), by positivity, K, hK0, min ta (min tb tc), by positivity,
    (min_le_left _ _).trans hta1, ?_⟩
  intro L _ hL hL4 t' μ T α ht ht1 hμ hT hT1
  have hta' : t' ≤ ta := ht1.trans (min_le_left _ _)
  have htb' : t' ≤ tb := ht1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htc' : t' ≤ tc := ht1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht1' : t' ≤ 1 := hta'.trans hta1
  have hT1' : T ≤ 1 := hT1.trans (pow_le_one₀ ht.le ht1')
  obtain ⟨nw, s, hnw, hs1, hs2, hTs⟩ := exists_window hs₁ hs₁2 hT hT1'
  obtain ⟨a, ha, hsp⟩ := hsplit s hs1 hs2
  obtain ⟨p, X, X', E, gw, hgw, hps, hsrc⟩ := hsp L hL hL4 t' μ α ht hta' hμ
  have hHh : (hamTwist (S.shift μ) 3 L t' α : Op (Mode 3 L C)).IsHermitian :=
    hamTwist_isHermitian _ _ _
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hdc' := hdc L hL hL4 t' μ T α ht htb' hμ hT.le hT1
  have hsrc' := hsrc nw
  rw [← hTs] at hsrc'
  clear hdc hsplit hsp hsrc
  refine ⟨errWave T (hamTwist (S.shift μ) 3 L t' α) X X' E, errWave_nonneg hHh T X X' E,
    (sum_errWave_le G hps hT.le hT1).trans
      (mul_le_mul_of_nonneg_right hKa (sq_nonneg _)), ?_⟩
  intro y Z 𝒦 b v w Y M hb hM h𝒦 hMle hv hw hY hvY h1 h2
  obtain ⟨r, hr⟩ := exists_translation G T t' μ α X X' E _ hb.le hC₁0.le 𝒦 h𝒦 hMle
  have h𝓔0 : 0 ≤ ∑ k, (‖fhat (lineFun (srcCoeff 0 α y) Z) k‖ ^ 2 +
      ‖fhat (lineFun (srcCoeff 0 α y) Z) (-k)‖ ^ 2) *
        errWave T (hamTwist (S.shift μ) 3 L t' α) X X' E k := Finset.sum_nonneg fun k _ =>
    mul_nonneg (by positivity) (errWave_nonneg hHh T X X' E k)
  have hw0 : 0 ≤ w := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hw
  have hv0 : 0 ≤ v := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hv
  have hY0 : 0 ≤ Y := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hY
  have hbM : 0 < b * M := mul_pos hb hM
  -- the number of lines is positive
  have hZpos : 0 < Z.card := by
    have h3 : 0 ≤ K * Y / (b * M / Z.card) ^ 2 *
        (w / (Z.card * (b * M / Z.card) ^ 2) + T / t' ^ 2) := by positivity
    have h4 : (1 : ℝ) ≤ Z.card := le_trans (le_add_of_nonneg_left h3) h2
    exact_mod_cast h4
  have hZr : (0 : ℝ) < Z.card := by exact_mod_cast hZpos
  rw [lineFun_shift] at hr
  have hZ₁c : (shiftLines Z r).card = Z.card := card_shiftLines Z r
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : ZMod L → ℝ, y₁ = fun a => y (a - r 0) := ⟨_, rfl⟩
  rw [← hy₁] at hr
  have hu1 : ∑ a, ‖srcCoeff 0 α y₁ a‖ ≤ v := by
    rw [hy₁, sum_srcCoeff_shift α y (r 0) fun z => ‖z‖]
    exact hv
  have hu2 : ∑ a, ‖srcCoeff 0 α y₁ a‖ ^ 2 ≤ w := by
    rw [hy₁, sum_srcCoeff_shift α y (r 0) fun z => ‖z‖ ^ 2]
    exact hw
  have hu3 : ∑ a, y₁ a ^ 2 ≤ Y := by
    rw [hy₁, Fintype.sum_equiv (Equiv.subRight (r 0)) (fun a => (fun a => y (a - r 0)) a ^ 2)
      (fun a => y a ^ 2) fun _ => rfl]
    exact hY
  generalize shiftLines Z r = Z₁ at hr hZ₁c
  clear hMle h𝒦
  have hτ0 := errSq_nonneg hHh T X X' E (lineFun (srcCoeff 0 α y₁) Z₁)
  obtain ⟨r1, r2, r3⟩ := real_facts hC₁0.le hKb hKd' h𝓔0 hτ0 hZr hw0 hbM hr h1
  have hσ2pos := lt_of_lt_of_le (pow_pos (half_pos hbM) 2) r2
  have hσpos := Real.sqrt_pos.2 hσ2pos
  have hσsq := Real.sq_sqrt hσ2pos.le
  have hσb := Real.le_sqrt_of_sq_le r2
  have hOn := norm_fieldOp_le G (srcCoeff 0 α y₁) Z₁
  have hσn : Real.sqrt (thermal T (hamTwist (S.shift μ) 3 L t' α)
      (fieldOp G (lineFun (srcCoeff 0 α y₁) Z₁) * fieldOp G (lineFun (srcCoeff 0 α y₁) Z₁))).re ≤
      ‖fieldOp G (lineFun (srcCoeff 0 α y₁) Z₁)‖ := by
    have h3 := thermal_sq_le_norm hHh T (fieldOp G (lineFun (srcCoeff 0 α y₁) Z₁))
    have h4 : (fieldOp G (lineFun (srcCoeff 0 α y₁) Z₁))ᴴ = fieldOp G (lineFun (srcCoeff 0 α y₁) Z₁) :=
      fieldOp_isHermitian G _
    rw [h4] at h3
    exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, h3⟩
  have hu4 : 2 * ‖G.bar_lower‖ * ∑ a, ‖srcCoeff 0 α y₁ a‖ ≤ cO * v := by
    refine mul_le_mul ?_ hu1 (Finset.sum_nonneg fun _ _ => norm_nonneg _) hcO0.le
    rw [hcO]
    exact le_add_of_nonneg_right zero_le_one
  have hσO := hσn.trans hOn
  rw [hZ₁c] at hσO
  have hσO' : b * M / 2 ≤ Z.card * (cO * v) := by
    refine hσb.trans (hσO.trans ?_)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hu4 hZr.le
  clear hσO hσn hOn hr
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = b * M / (2 * Z.card) := ⟨_, rfl⟩
  have hmpos : 0 < m := by
    rw [hm]
    positivity
  have hmZ : m * Z.card = b * M / 2 := by
    rw [hm]
    field_simp
  have hmA : b * M / Z.card = 2 * m := by
    rw [hm]
    field_simp
  have hmv : m ≤ cO * v := by
    refine le_of_mul_le_mul_right ?_ hZr
    rw [hmZ, mul_comm (cO * v)]
    exact hσO'
  have hv'pos : 0 < cO * v := hmpos.trans_le hmv
  have hvpos : 0 < v := (mul_pos_iff_of_pos_left hcO0).1 hv'pos
  have hYpos : 0 < Y := by
    refine lt_of_le_of_ne hY0 fun h => ?_
    rw [← h, mul_zero] at hvY
    exact absurd hvY (not_le.2 (sq_pos_of_pos hvpos))
  rw [hmA] at h2 ⊢
  rw [← hm] at r3
  have hϑ : T / t' ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hT1
  have hϑ0 : 0 ≤ T / t' ^ 2 := by positivity
  have hD : w / (Z.card * m ^ 2) + T / t' ^ 2 ≤ 2 := (add_le_add r3 hϑ).trans (by norm_num)
  have hD0 : 0 ≤ w / (Z.card * m ^ 2) + T / t' ^ 2 := by positivity
  have hopt2 : v ^ 2 * cO ^ 2 ≤ cO ^ 2 * Cv * Y := by
    calc v ^ 2 * cO ^ 2 = cO ^ 2 * v ^ 2 := by ring
      _ ≤ cO ^ 2 * (Cv * Y) := mul_le_mul_of_nonneg_left hvY (sq_nonneg _)
      _ = _ := by ring
  have key := hopt t' m (cO * v) Y (w / (Z.card * m ^ 2) + T / t' ^ 2)
    ((freeEnergyAt T (hamTwist (S.shift μ) 3 L t' α) -
      freeEnergyAt T (hamTwist (S.shift μ) 3 L t' 0)) / L ^ 2) Z.card ht htc' hmpos hmv
    (by rw [mul_pow, mul_comm (cO ^ 2)]; exact hopt2) hD0 hD
    (real_facts' hK₂.le hKc hY0 hmpos hw0 hZr hϑ0 h2) ?_
  · -- the conclusion
    rw [le_div_iff₀ (by positivity)] at key
    refine le_trans (le_of_eq ?_) key
    clear key
    field_simp
    ring
  · intro n φ _ hnZ hφ hc1 hc2
    have hres := gain_lines (c₀ := c₀) (C₇ := C₇) (v := cO * v) (w := w) (Y := Y) (m := m) (n := n)
      (φ := φ) (δ := (freeEnergyAt T (hamTwist (S.shift μ) 3 L t' α) -
        freeEnergyAt T (hamTwist (S.shift μ) 3 L t' 0)) / L ^ 2)
      G hps ha₀ ha hR.le hg₀.le hKd.le hC₆.le hC₇.le ht hT.le hgw ?_ hdc' y₁ Z₁ (hZ₁c ▸ hZpos) hmpos
      hmv hσpos hσsq (by rw [hZ₁c, hmZ]; exact hσb) hu2
      (hu1.trans (le_mul_of_one_le_left hv0 hcO1)) hu4 hu3
      (by rw [hσsq, hZ₁c, ← hC₁]; exact r1) (hnZ.trans_eq hZ₁c.symm) hφ hc1 hc2
    · rwa [hZ₁c] at hres
    · intro Z₂ y₂ hq1 hq2
      have hcst := hsrc' (lineSet Z₂) y₂ hnw (lineSet_closed Z₂)
      rw [sum_lineSet_real Z₂ fun a => ‖srcCoeff 0 α y₂ a‖, sum_lineSet_real Z₂ fun a => y₂ a ^ 2,
        card_lineSet] at hcst
      refine (hcst hq1 hq2).trans (add_le_add le_rfl (le_of_eq ?_))
      generalize freeEnergyAt T (hamTwist (S.shift μ) 3 L t' α) -
        freeEnergyAt T (hamTwist (S.shift μ) 3 L t' 0) = δF
      field_simp

end MeissnerFlux.Barrier
