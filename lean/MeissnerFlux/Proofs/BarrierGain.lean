-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.BarrierMean
public import MeissnerFlux.Proofs.BarrierReal
public import MeissnerFlux.Proofs.TrialState

/-!
# What the field gains (Lemma 12.6)
-/

@[expose] public section

namespace MeissnerFlux.Barrier

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {L : ℕ} [NeZero L] {C : Type} [Fintype C] {S : CellData C}

/-! ### The overlap of the field with the operators of the windows -/

/-- The commutator of `O` with an operator that is a sum over the cells. -/
theorem norm_field_comm_le (G : GoodCell S) {R : ℝ} {A : Torus 3 L → Op (Mode 3 L C)}
    (hA : ∀ x, ‖A x‖ ≤ R)
    (hc : ∀ x y, x ≠ y → Commute (A x) (pairMin G y) ∧ Commute (A x) (pairMin G y)ᴴ)
    (f : Torus 3 L → ℂ) :
    ‖fieldOp G f * linOp A f - linOp A f * fieldOp G f‖ ≤ 4 * ‖G.bar_lower‖ * R * ∑ x, ‖f x‖ ^ 2 := by
  classical
  have h1 : ∀ y, fieldOp G f * A y - A y * fieldOp G f = oTerm G f y * A y - A y * oTerm G f y := by
    intro y
    have h2 : Commute (∑ x ∈ ({y} : Finset (Torus 3 L))ᶜ, oTerm G f x) (A y) := by
      refine Commute.sum_left _ _ _ fun x hx => ?_
      have hxy : y ≠ x := by
        rintro rfl
        simp at hx
      obtain ⟨h3, h4⟩ := hc y x hxy
      unfold oTerm
      exact ((h3.symm.smul_left _).add_left (h4.symm.smul_left _))
    unfold fieldOp
    rw [← Finset.sum_add_sum_compl {y}, Finset.sum_singleton, Matrix.add_mul, Matrix.mul_add, h2.eq]
    abel
  have h2 : fieldOp G f * linOp A f - linOp A f * fieldOp G f =
      ∑ y, f y • (oTerm G f y * A y - A y * oTerm G f y) := by
    unfold linOp
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, h1]
  rw [h2, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun y _ => ?_
  rw [norm_smul]
  have h3 := norm_oTerm_le G f y
  have h4 := Matrix.l2_opNorm_mul (oTerm G f y) (A y)
  have h5 := Matrix.l2_opNorm_mul (A y) (oTerm G f y)
  have h6 : ‖oTerm G f y‖ * ‖A y‖ ≤ 2 * ‖G.bar_lower‖ * ‖f y‖ * R :=
    mul_le_mul h3 (hA y) (norm_nonneg _) (by positivity)
  have h7 : ‖oTerm G f y * A y - A y * oTerm G f y‖ ≤ 4 * ‖G.bar_lower‖ * ‖f y‖ * R := by
    refine (norm_sub_le _ _).trans ?_
    linarith
  calc ‖f y‖ * ‖oTerm G f y * A y - A y * oTerm G f y‖ ≤ ‖f y‖ * (4 * ‖G.bar_lower‖ * ‖f y‖ * R) :=
        mul_le_mul_of_nonneg_left h7 (norm_nonneg _)
    _ = _ := by ring

/-- The number `τ²`: the weights of the parts of the window operators that do not act on the
doublets. -/
noncomputable def errSq (T : ℝ) (H : Op (Mode 3 L C)) (X X' E : Torus 3 L → Op (Mode 3 L C))
    (f : Torus 3 L → ℂ) : ℝ :=
  (thermal T H ((linOp X f)ᴴᴴ * (linOp X f)ᴴ)).re + (thermal T H ((linOp X' f)ᴴ * linOp X' f)).re +
    (thermal T H ((linOp E f)ᴴ * linOp E f)).re + (thermal T H ((linOp E f)ᴴᴴ * (linOp E f)ᴴ)).re

private lemma error_abstract {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H O Ξ Ξ' F : Matrix n n ℂ} (hH : H.IsHermitian) (hO : Oᴴ = O) (T : ℝ) {K : ℝ}
    (k1 : ‖O * Ξ - Ξ * O‖ ≤ K) (k2 : ‖O * Ξ' - Ξ' * O‖ ≤ K) :
    ‖thermal T H (O * (Ξᴴ + Ξ + Ξ' + Ξ'ᴴ + F + Fᴴ))‖ ≤ 6 * Real.sqrt (thermal T H (O * O)).re *
      Real.sqrt ((thermal T H (Ξᴴᴴ * Ξᴴ)).re + (thermal T H (Ξ'ᴴ * Ξ')).re +
        (thermal T H (Fᴴ * F)).re + (thermal T H (Fᴴᴴ * Fᴴ)).re) + 2 * K := by
  set σ := Real.sqrt (thermal T H (O * O)).re with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have n1 := thermal_sq_nonneg hH T Ξᴴ
  have n2 := thermal_sq_nonneg hH T Ξ'
  have n3 := thermal_sq_nonneg hH T F
  have n4 := thermal_sq_nonneg hH T Fᴴ
  set τ := Real.sqrt ((thermal T H (Ξᴴᴴ * Ξᴴ)).re + (thermal T H (Ξ'ᴴ * Ξ')).re +
    (thermal T H (Fᴴ * F)).re + (thermal T H (Fᴴᴴ * Fᴴ)).re) with hτ
  have t1 : Real.sqrt (thermal T H (Ξᴴᴴ * Ξᴴ)).re ≤ τ := Real.sqrt_le_sqrt (by linarith)
  have t2 : Real.sqrt (thermal T H (Ξ'ᴴ * Ξ')).re ≤ τ := Real.sqrt_le_sqrt (by linarith)
  have t3 : Real.sqrt (thermal T H (Fᴴ * F)).re ≤ τ := Real.sqrt_le_sqrt (by linarith)
  have t4 : Real.sqrt (thermal T H (Fᴴᴴ * Fᴴ)).re ≤ τ := Real.sqrt_le_sqrt (by linarith)
  -- Cauchy and Schwarz, with `O` on the left or on the right
  have cl : ∀ Y : Matrix n n ℂ, Real.sqrt (thermal T H (Yᴴ * Y)).re ≤ τ →
      ‖thermal T H (O * Y)‖ ≤ σ * τ := by
    intro Y hY
    have h1 := thermal_cauchy hH T O Y
    rw [hO] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hY hσ0)
  have cr : ∀ Y : Matrix n n ℂ, Real.sqrt (thermal T H (Yᴴ * Y)).re ≤ τ →
      ‖thermal T H (Yᴴ * O)‖ ≤ σ * τ := by
    intro Y hY
    have h1 := thermal_cauchy hH T Y O
    rw [hO] at h1
    rw [mul_comm σ]
    exact h1.trans (mul_le_mul_of_nonneg_right hY hσ0)
  have e1 := cl Ξᴴ t1
  have e2 := cr Ξᴴ t1
  rw [Matrix.conjTranspose_conjTranspose] at e2
  have e3 := cl Ξ' t2
  have e4 := cr Ξ' t2
  have e5 := cl F t3
  have e6 := cl Fᴴ t4
  have e7 : ‖thermal T H (O * Ξ - Ξ * O)‖ ≤ K := (norm_thermal_le hH _ T).trans k1
  have e8 : ‖thermal T H (O * Ξ'ᴴ - Ξ'ᴴ * O)‖ ≤ K := by
    refine (norm_thermal_le hH _ T).trans ?_
    have h1 : O * Ξ'ᴴ - Ξ'ᴴ * O = -(O * Ξ' - Ξ' * O)ᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hO]
      abel
    rw [h1, norm_neg, Matrix.l2_opNorm_conjTranspose]
    exact k2
  have hω : thermal T H (O * (Ξᴴ + Ξ + Ξ' + Ξ'ᴴ + F + Fᴴ)) =
      thermal T H (O * Ξᴴ) + (thermal T H (Ξ * O) + thermal T H (O * Ξ - Ξ * O)) +
        thermal T H (O * Ξ') + (thermal T H (Ξ'ᴴ * O) + thermal T H (O * Ξ'ᴴ - Ξ'ᴴ * O)) +
        thermal T H (O * F) + thermal T H (O * Fᴴ) := by
    simp only [Matrix.mul_add, thermal_add, thermal_sub]
    ring
  rw [hω]
  have m1 := norm_add_le (thermal T H (Ξ * O)) (thermal T H (O * Ξ - Ξ * O))
  have m2 := norm_add_le (thermal T H (Ξ'ᴴ * O)) (thermal T H (O * Ξ'ᴴ - Ξ'ᴴ * O))
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl).trans ?_)
  linarith

/-- The mean value of the product of `O` and the window operators is close to `a ⟨O²⟩`. -/
theorem field_error (G : GoodCell S) {R a t' μ α : ℝ} {p X X' E : Torus 3 L → Op (Mode 3 L C)}
    (h : PairSplit G R a t' μ α p X X' E) (T : ℝ) (f : Torus 3 L → ℂ) :
    ‖thermal T (hamTwist (S.shift μ) 3 L t' α)
        (fieldOp G f * (linOp p f + (linOp p f)ᴴ)) -
      (a : ℂ) * thermal T (hamTwist (S.shift μ) 3 L t' α) (fieldOp G f * fieldOp G f)‖ ≤
      6 * Real.sqrt (thermal T (hamTwist (S.shift μ) 3 L t' α) (fieldOp G f * fieldOp G f)).re *
        Real.sqrt (errSq T (hamTwist (S.shift μ) 3 L t' α) X X' E f) +
      8 * ‖G.bar_lower‖ * R * ∑ x, ‖f x‖ ^ 2 := by
  set H := hamTwist (S.shift μ) 3 L t' α with hH
  have hHh : H.IsHermitian := hamTwist_isHermitian _ _ _
  set O := fieldOp G f with hO
  have hOh : Oᴴ = O := fieldOp_isHermitian G f
  have k1 := norm_field_comm_le G h.norm_X h.comm_X f
  have k2 := norm_field_comm_le G h.norm_X' h.comm_X' f
  have key := error_abstract (F := linOp E f) hHh hOh T k1 k2
  have hp : linOp p f = (a : ℂ) • linOp (pairMin G) f + linOp X f + linOp X' f + linOp E f := by
    have h1 : p = fun x => (a : ℂ) • pairMin G x + X x + X' x + E x := funext h.eq
    rw [h1, linOp_add (fun x => (a : ℂ) • pairMin G x + X x + X' x) E,
      linOp_add (fun x => (a : ℂ) • pairMin G x + X x) X', linOp_add (fun x => (a : ℂ) • pairMin G x) X,
      linOp_smul]
  have h1 : linOp p f + (linOp p f)ᴴ = (a : ℂ) • O + ((linOp X f)ᴴ + linOp X f + linOp X' f +
      (linOp X' f)ᴴ + linOp E f + (linOp E f)ᴴ) := by
    rw [hp, hO, fieldOp_eq]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, smul_add]
    abel
  rw [h1, Matrix.mul_add, Matrix.mul_smul, thermal_add, thermal_smul, add_sub_cancel_left]
  refine key.trans (le_of_eq ?_)
  unfold errSq
  ring

/-! ### The trial state -/

/-- Mean values of three factors that change the number of electrons by two vanish. -/
theorem thermal_triple {H A₁ A₂ A₃ : Op (Mode 3 L C)} (hH : H.IsHermitian)
    (hN : Commute (totalNum 3 L C) H) (h₁ : IsGr (totalNum 3 L C) (-2) A₁)
    (h₂ : IsGr (totalNum 3 L C) (-2) A₂) (h₃ : IsGr (totalNum 3 L C) (-2) A₃) (T : ℝ) :
    thermal T H ((A₁ + A₁ᴴ) * (A₂ + A₂ᴴ) * (A₃ + A₃ᴴ)) = 0 := by
  have g : ∀ {z₁ z₂ z₃ : ℝ} {B₁ B₂ B₃ : Op (Mode 3 L C)}, IsGr (totalNum 3 L C) z₁ B₁ →
      IsGr (totalNum 3 L C) z₂ B₂ → IsGr (totalNum 3 L C) z₃ B₃ → z₁ + z₂ + z₃ ≠ 0 →
      thermal T H (B₁ * B₂ * B₃) = 0 := fun b₁ b₂ b₃ hz =>
    ((b₁.mul b₂).mul b₃).thermal_eq_zero hH hN hz T
  have h₁' := h₁.adjoint totalNum_isHermitian
  have h₂' := h₂.adjoint totalNum_isHermitian
  have h₃' := h₃.adjoint totalNum_isHermitian
  simp only [Matrix.add_mul, Matrix.mul_add, thermal_add]
  rw [g h₁ h₂ h₃ (by norm_num), g h₁ h₂ h₃' (by norm_num), g h₁ h₂' h₃ (by norm_num),
    g h₁ h₂' h₃' (by norm_num), g h₁' h₂ h₃ (by norm_num), g h₁' h₂ h₃' (by norm_num),
    g h₁' h₂' h₃ (by norm_num), g h₁' h₂' h₃' (by norm_num)]
  simp

/-- The mean value of the field in the trial state. -/
theorem thermal_trial {H A B : Op (Mode 3 L C)} (hH : H.IsHermitian)
    (hN : Commute (totalNum 3 L C) H) (hA : IsGr (totalNum 3 L C) (-2) A)
    (hB : IsGr (totalNum 3 L C) (-2) B) (T η σ : ℝ) :
    (thermal T H (trialD (A + Aᴴ) η σ * (B + Bᴴ) * trialD (A + Aᴴ) η σ)).re =
      (1 + η ^ 2)⁻¹ * (2 * (η / σ) * (thermal T H ((A + Aᴴ) * (B + Bᴴ))).re) := by
  have h3 := thermal_triple hH hN hA hB hA T
  have hB0 : thermal T H (B + Bᴴ) = 0 := by
    rw [thermal_add, hB.thermal_eq_zero hH hN (by norm_num) T,
      (hB.adjoint totalNum_isHermitian).thermal_eq_zero hH hN (by norm_num) T, add_zero]
  set O := A + Aᴴ with hO
  set Y := B + Bᴴ with hY
  have hOh : Oᴴ = O := by
    rw [hO, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hYh : Yᴴ = Y := by
    rw [hY, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hYO : (thermal T H (Y * O)).re = (thermal T H (O * Y)).re := by
    have h4 : Y * O = (O * Y)ᴴ := by rw [Matrix.conjTranspose_mul, hOh, hYh]
    rw [h4, thermal_conjTranspose hH, Complex.conj_re]
  have hs : (0 : ℝ) ≤ 1 + η ^ 2 := by positivity
  have h5 : trialD O η σ * Y * trialD O η σ = (((1 + η ^ 2)⁻¹ : ℝ) : ℂ) • (Y +
      ((η / σ : ℝ) : ℂ) • (O * Y + Y * O) +
        (((η / σ : ℝ) : ℂ) * ((η / σ : ℝ) : ℂ)) • (O * Y * O)) := by
    unfold trialD
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    · rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hs]
    · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_add, smul_smul]
      abel
  rw [h5, thermal_smul, thermal_add, thermal_add, thermal_smul, thermal_smul, h3, hB0, thermal_add,
    Complex.re_ofReal_mul, mul_zero, add_zero, zero_add, Complex.re_ofReal_mul, Complex.add_re, hYO]
  ring

/-! ### Lines -/

/-- The cells on the lines of `Z`. A line is given by its two coordinates perpendicular to `e_1`. -/
def lineSet (Z : Finset (ZMod L × ZMod L)) : Finset (Torus 3 L) :=
  Finset.univ.filter fun x => (x 1, x 2) ∈ Z

/-- The function `u(x_1)` on the lines of `Z`. -/
noncomputable def lineFun (u : ZMod L → ℂ) (Z : Finset (ZMod L × ZMod L)) (x : Torus 3 L) : ℂ :=
  if (x 1, x 2) ∈ Z then u (x 0) else 0

/-- The coordinates of a cell. -/
def torusEquiv (L : ℕ) : Torus 3 L ≃ (ZMod L × ZMod L) × ZMod L where
  toFun x := ((x 1, x 2), x 0)
  invFun p := ![p.2, p.1.1, p.1.2]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl

theorem sum_lineSet {M : Type*} [AddCommMonoid M] (Z : Finset (ZMod L × ZMod L))
    (g : Torus 3 L → M) :
    ∑ x ∈ lineSet Z, g x = ∑ z ∈ Z, ∑ r : ZMod L, g ![r, z.1, z.2] := by
  classical
  unfold lineSet
  rw [Finset.sum_filter, Fintype.sum_equiv (torusEquiv L)
    (fun x => if (x 1, x 2) ∈ Z then g x else 0)
    (fun p => if p.1 ∈ Z then g ![p.2, p.1.1, p.1.2] else 0), Fintype.sum_prod_type,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Z)]
  · rw [Finset.sum_eq_zero (s := Finset.univ.filter fun z => z ∉ Z), add_zero,
      Finset.filter_univ_mem]
    · refine Finset.sum_congr rfl fun z hz => ?_
      simp only [hz, ite_true]
    · intro z hz
      simp only [(Finset.mem_filter.1 hz).2, ite_false, Finset.sum_const_zero]
  · intro x
    have h1 : (![x 0, x 1, x 2] : Torus 3 L) = x := (torusEquiv L).left_inv x
    change _ = if (x 1, x 2) ∈ Z then g ![x 0, x 1, x 2] else 0
    rw [h1]

theorem sum_lineSet_real (Z : Finset (ZMod L × ZMod L)) (g : ZMod L → ℝ) :
    ∑ x ∈ lineSet Z, g (x 0) = Z.card * ∑ r, g r := by
  rw [sum_lineSet Z fun x => g (x 0)]
  have h : ∀ z : ZMod L × ZMod L, ∑ r : ZMod L, g ((![r, z.1, z.2] : Torus 3 L) 0) = ∑ r, g r :=
    fun _ => rfl
  simp only [h, Finset.sum_const, nsmul_eq_mul]

theorem card_lineSet (Z : Finset (ZMod L × ZMod L)) : ((lineSet Z).card : ℝ) = Z.card * L := by
  have h := sum_lineSet_real Z fun _ => 1
  simpa using h

theorem lineSet_closed (Z : Finset (ZMod L × ZMod L)) (x : Torus 3 L) :
    x + unitVec 0 ∈ lineSet Z ↔ x ∈ lineSet Z := by
  have h1 : (x + unitVec 0 : Torus 3 L) 1 = x 1 := by simp [unitVec]
  have h2 : (x + unitVec 0 : Torus 3 L) 2 = x 2 := by simp [unitVec]
  unfold lineSet
  rw [Finset.mem_filter, Finset.mem_filter, h1, h2]
  simp

theorem sum_lineFun (u : ZMod L → ℂ) (Z : Finset (ZMod L × ZMod L)) (h : ℂ → ℝ) (h0 : h 0 = 0) :
    ∑ x, h (lineFun u Z x) = Z.card * ∑ r, h (u r) := by
  rw [← sum_lineSet_real]
  unfold lineSet lineFun
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · rfl
  · exact h0

theorem srcOp_lineSet (p : Torus 3 L → Op (Mode 3 L C)) (Z : Finset (ZMod L × ZMod L))
    (u : ZMod L → ℂ) :
    srcOp p (lineSet Z) u = linOp p (lineFun u Z) + (linOp p (lineFun u Z))ᴴ := by
  rw [linOp_adj]
  unfold srcOp linOp lineSet lineFun
  rw [← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : (x 1, x 2) ∈ Z <;> simp [hx]

theorem srcOp_smul (p : Torus 3 L → Op (Mode 3 L C)) (Z : Finset (Torus 3 L)) (r α : ℝ)
    (y : ZMod L → ℝ) : srcOp p Z (srcCoeff 0 α fun a => r * y a) =
      (r : ℂ) • srcOp p Z (srcCoeff 0 α y) := by
  have h : ∀ a, srcCoeff 0 α (fun a => r * y a) a = r * srcCoeff 0 α y a := by
    intro a
    unfold srcCoeff
    push_cast
    ring
  unfold srcOp
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h, map_mul, Complex.conj_ofReal, smul_add, smul_smul, smul_smul]

/-- **Lemma 12.6.** For a suitable set of `n` of the lines the field gains at least this. -/
theorem gain_engine (G : GoodCell S) {R a a₀ Kd t' μ α : ℝ}
    {p X X' E : Torus 3 L → Op (Mode 3 L C)} (h : PairSplit G R a t' μ α p X X' E)
    (ha₀ : 0 < a₀) (ha : a₀ ≤ |a|) (hR : 0 ≤ R) {T : ℝ} (hT : 0 ≤ T) (u : ZMod L → ℂ)
    (Z : Finset (ZMod L × ZMod L)) {σ : ℝ} (hσ : 0 < σ)
    (hσO : σ ^ 2 = (thermal T (hamTwist (S.shift μ) 3 L t' α)
      (fieldOp G (lineFun u Z) * fieldOp G (lineFun u Z))).re)
    (hdc : ‖thermal T (hamTwist (S.shift μ) 3 L t' α)
      (dc (fieldOp G (lineFun u Z)) (hamTwist (S.shift μ) 3 L t' α))‖ ≤
        Kd * t' ^ 2 * ∑ x, ‖lineFun u Z x‖ ^ 2)
    (hsmall : 4 * (36 / a₀ + 8 * ‖G.bar_lower‖ * R) / a₀ *
      (errSq T (hamTwist (S.shift μ) 3 L t' α) X X' E (lineFun u Z) +
        ∑ x, ‖lineFun u Z x‖ ^ 2) ≤ σ ^ 2)
    {n : ℕ} (hn : n ≤ Z.card) (hZ : 0 < Z.card) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hηO : η * ‖fieldOp G (lineFun u Z)‖ ≤ σ) :
    ∃ Z' ⊆ Z, Z'.card = n ∧ ∀ g : ℝ, 0 ≤ g →
      freeEnergyAt T (hamTwist (S.shift μ) 3 L t' α -
        ((g * SignType.sign a : ℝ) : ℂ) • srcOp p (lineSet Z') u) ≤
        freeEnergyAt T (hamTwist (S.shift μ) 3 L t' α) +
          η ^ 2 / (2 * σ ^ 2) * (Kd * t' ^ 2 * ∑ x, ‖lineFun u Z x‖ ^ 2) + 5 * T * η ^ 2 -
          g * η * σ * a₀ / 2 * (n / Z.card) := by
  set H := hamTwist (S.shift μ) 3 L t' α with hH
  have hHh : H.IsHermitian := hamTwist_isHermitian _ _ _
  have hN : Commute (totalNum 3 L C) H := commute_num_hamTwist _ _ _
  set f := lineFun u Z with hf
  set O := fieldOp G f with hO
  have hOh : O.IsHermitian := fieldOp_isHermitian G f
  set sg : ℝ := ((SignType.sign a : SignType) : ℝ) with hsg
  have hsga : sg * a = |a| := sign_mul_self a
  have hsgn : |sg| ≤ 1 := by
    rw [hsg]
    rcases lt_trichotomy a 0 with h1 | h1 | h1
    · rw [sign_neg h1]; simp
    · rw [h1]; simp
    · rw [sign_pos h1]; simp
  have hZr : (0 : ℝ) < Z.card := by exact_mod_cast hZ
  -- the contributions of the lines
  set gl : ZMod L × ZMod L → ℝ := fun z =>
    sg * (thermal T H (O * srcOp p (lineSet {z}) u)).re with hgl
  have hline : ∀ Z' : Finset (ZMod L × ZMod L),
      sg * (thermal T H (O * srcOp p (lineSet Z') u)).re = ∑ z ∈ Z', gl z := by
    intro Z'
    have h1 : srcOp p (lineSet Z') u = ∑ z ∈ Z', srcOp p (lineSet {z}) u := by
      unfold srcOp
      rw [sum_lineSet]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [sum_lineSet, Finset.sum_singleton]
    rw [h1, Finset.mul_sum, thermal_sum, Complex.re_sum, Finset.mul_sum]
  obtain ⟨Z', hZZ, hZc, hZ'⟩ := exists_subset_avg Z gl hn
  refine ⟨Z', hZZ, hZc, fun g hg => ?_⟩
  -- the total contribution
  have htot : a₀ / 2 * σ ^ 2 ≤ ∑ z ∈ Z, gl z := by
    rw [← hline, srcOp_lineSet]
    have h1 := field_error G h T f
    rw [← hH, ← hO, ← hσO, Real.sqrt_sq hσ.le] at h1
    set τ2 := errSq T H X X' E f with hτ2
    set N2 := ∑ x, ‖f x‖ ^ 2 with hN2
    have hN20 : 0 ≤ N2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hτ0 : 0 ≤ τ2 := by
      have n1 := thermal_sq_nonneg hHh T (linOp X f)ᴴ
      have n2 := thermal_sq_nonneg hHh T (linOp X' f)
      have n3 := thermal_sq_nonneg hHh T (linOp E f)
      have n4 := thermal_sq_nonneg hHh T (linOp E f)ᴴ
      rw [hτ2]
      unfold errSq
      linarith
    have h2 : |sg * (thermal T H (O * (linOp p f + (linOp p f)ᴴ))).re - |a| * σ ^ 2| ≤
        6 * σ * Real.sqrt τ2 + 8 * ‖G.bar_lower‖ * R * N2 := by
      have h3 : sg * (thermal T H (O * (linOp p f + (linOp p f)ᴴ))).re - |a| * σ ^ 2 =
          sg * (thermal T H (O * (linOp p f + (linOp p f)ᴴ)) - (a : ℂ) * thermal T H (O * O)).re := by
        rw [Complex.sub_re, Complex.re_ofReal_mul, ← hσO, ← hsga]
        ring
      rw [h3, abs_mul]
      calc _ ≤ 1 * ‖thermal T H (O * (linOp p f + (linOp p f)ᴴ)) - (a : ℂ) * thermal T H (O * O)‖ :=
            mul_le_mul hsgn (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact h1
    have h4 : 6 * σ * Real.sqrt τ2 ≤ a₀ / 4 * σ ^ 2 + 36 / a₀ * τ2 := by
      have h5 : Real.sqrt τ2 ^ 2 = τ2 := Real.sq_sqrt hτ0
      have h6 : 0 ≤ (a₀ * σ - 12 * Real.sqrt τ2) ^ 2 / (4 * a₀) := by positivity
      have h7 : (a₀ * σ - 12 * Real.sqrt τ2) ^ 2 / (4 * a₀) =
          a₀ / 4 * σ ^ 2 - 6 * σ * Real.sqrt τ2 + 36 / a₀ * Real.sqrt τ2 ^ 2 := by
        field_simp
        ring
      rw [h7, h5] at h6
      linarith
    have h8 : 36 / a₀ * τ2 + 8 * ‖G.bar_lower‖ * R * N2 ≤ a₀ / 4 * σ ^ 2 := by
      have h9 : 36 / a₀ * τ2 + 8 * ‖G.bar_lower‖ * R * N2 ≤
          (36 / a₀ + 8 * ‖G.bar_lower‖ * R) * (τ2 + N2) := by
        have h10 : 0 ≤ 36 / a₀ * N2 := by positivity
        have h11 : 0 ≤ 8 * ‖G.bar_lower‖ * R * τ2 := by positivity
        linarith
      have h12 : (36 / a₀ + 8 * ‖G.bar_lower‖ * R) * (τ2 + N2) = a₀ / 4 *
          (4 * (36 / a₀ + 8 * ‖G.bar_lower‖ * R) / a₀ * (τ2 + N2)) := by
        field_simp
      rw [h12] at h9
      exact h9.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))
    have h13 := (abs_le.1 h2).1
    have h14 := mul_le_mul_of_nonneg_right ha (sq_nonneg σ)
    linarith
  -- the contribution of the chosen lines
  have hsel : n / Z.card * (a₀ / 2 * σ ^ 2) ≤ sg * (thermal T H (O * srcOp p (lineSet Z') u)).re := by
    rw [hline, div_mul_eq_mul_div, div_le_iff₀ hZr, mul_comm (∑ z ∈ Z', gl z)]
    exact (mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg n)).trans hZ'
  -- the trial state
  set A := linOp (pairMin G) f with hA
  have hgA : IsGr (totalNum 3 L C) (-2) A := linOp_gr (isGr_pairMin G) f
  have hOA : O = A + Aᴴ := fieldOp_eq G f
  set B := linOp p (lineFun u Z') with hB
  have hgB : IsGr (totalNum 3 L C) (-2) B := linOp_gr h.gr _
  have hYB : srcOp p (lineSet Z') u = B + Bᴴ := srcOp_lineSet p Z' u
  have hYh : (srcOp p (lineSet Z') u).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hYB, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have h1 : thermal T H O = 0 := by
    rw [hOA, thermal_add, hgA.thermal_eq_zero hHh hN (by norm_num) T,
      (hgA.adjoint totalNum_isHermitian).thermal_eq_zero hHh hN (by norm_num) T, add_zero]
  have h3 : thermal T H (O * O * O) = 0 := by
    rw [hOA]
    exact thermal_triple hHh hN hgA hgA hgA T
  have key := freeEnergyAt_sub_le_trial hHh hOh
    (IsHermitian.real_smul_complex hYh (g * sg)) hT hη hη1 hσ hσO hηO h1 h3
  have h4 : (thermal T H (trialD O η σ * (((g * sg : ℝ) : ℂ) • srcOp p (lineSet Z') u) *
      trialD O η σ)).re = g * ((1 + η ^ 2)⁻¹ * (2 * (η / σ) *
        (sg * (thermal T H (O * srcOp p (lineSet Z') u)).re))) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, thermal_smul, Complex.re_ofReal_mul, hYB, hOA,
      thermal_trial hHh hN hgA hgB]
    ring
  rw [h4] at key
  refine key.trans ?_
  have h5 : (thermal T H (O * (H * O - O * H) - (H * O - O * H) * O)).re ≤
      Kd * t' ^ 2 * ∑ x, ‖f x‖ ^ 2 := (Complex.re_le_norm _).trans hdc
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ η ^ 2 / (2 * σ ^ 2))
  have h7 : g * η * σ * a₀ / 2 * (n / Z.card) ≤ g * ((1 + η ^ 2)⁻¹ * (2 * (η / σ) *
      (sg * (thermal T H (O * srcOp p (lineSet Z') u)).re))) := by
    have h8 : (2 : ℝ)⁻¹ ≤ (1 + η ^ 2)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      nlinarith
    have h9 : 0 ≤ (n : ℝ) / Z.card * (a₀ / 2 * σ ^ 2) := by positivity
    calc g * η * σ * a₀ / 2 * (n / Z.card)
        = g * (2⁻¹ * (2 * (η / σ) * (n / Z.card * (a₀ / 2 * σ ^ 2)))) := by
          field_simp
      _ ≤ _ := by gcongr
  linarith

end MeissnerFlux.Barrier
