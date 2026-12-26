-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.WindowContraction

/-!
# The pair fields as operators on the Fock space over the events (Lemma 3.2 of the paper)
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux.Win

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Annihilation operators of the constant mode of a window -/

section Mode

variable {Λ : Type*} [Fintype Λ] [LinearOrder Λ] {M : ℕ}

/-- The sum over the slices of the annihilation operators of one letter. -/
noncomputable def sumAnn (M : ℕ) (l : Λ) : Op (Event M Λ) := ∑ τ : Fin M, ann (toLex (τ, l))

theorem sumAnn_car (l : Λ) :
    sumAnn M l * (sumAnn M l)ᴴ + (sumAnn M l)ᴴ * sumAnn M l = (M : ℂ) • 1 := by
  unfold sumAnn
  rw [Matrix.conjTranspose_sum, Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_comm (f := fun i j : Fin M => (ann (toLex (i, l)))ᴴ * ann (toLex (j, l))),
    ← Finset.sum_add_distrib]
  have h : ∀ i : Fin M, (∑ j : Fin M, (ann (toLex (i, l) : Event M Λ)) * (ann (toLex (j, l)))ᴴ) +
      ∑ j : Fin M, (ann (toLex (j, l) : Event M Λ))ᴴ * ann (toLex (i, l)) = 1 := by
    intro i
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · rw [isCar_ann.mixed, ite_eq_left rfl]
    · intro j _ hj
      rw [isCar_ann.mixed, ite_eq_right]
      intro e
      exact hj (congrArg (fun x : Event M Λ => (ofLex x).1) e).symm
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ]

theorem norm_sumAnn_sq_le (l : Λ) : ‖sumAnn M l‖ ^ 2 ≤ M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [sumAnn]
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hq : (0 : ℝ) < √M := Real.sqrt_pos.2 hM'
    have h1 : ‖(((√M)⁻¹ : ℝ) : ℂ) • sumAnn M l‖ ≤ 1 := by
      apply norm_le_one_of_car
      have hs : star (((√M)⁻¹ : ℝ) : ℂ) = (((√M)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
      rw [Matrix.conjTranspose_smul, hs, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, smul_smul, ← smul_add, sumAnn_car, smul_smul,
        ← Complex.ofReal_mul,
        ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hM'.le,
        inv_mul_cancel₀ hM'.ne', Complex.ofReal_one, one_smul]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hq),
      inv_mul_le_iff₀ hq, mul_one] at h1
    calc ‖sumAnn M l‖ ^ 2 ≤ √M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = M := Real.sq_sqrt hM'.le

theorem norm_sumAnn_mul_le (l l' : Λ) : ‖sumAnn M l * sumAnn M l'‖ ≤ M := by
  refine (norm_mul_le _ _).trans ?_
  nlinarith [norm_sumAnn_sq_le (M := M) l, norm_sumAnn_sq_le (M := M) l',
    sq_nonneg (‖sumAnn M l‖ - ‖sumAnn M l'‖)]

end Mode

theorem commute_pair {R : Type*} [Ring R] {a b c d : R} (h1 : a * c = -(c * a))
    (h2 : a * d = -(d * a)) (h3 : b * c = -(c * b)) (h4 : b * d = -(d * b)) :
    Commute (a * b) (c * d) := by
  change a * b * (c * d) = c * d * (a * b)
  calc a * b * (c * d) = a * (b * c) * d := by noncomm_ring
    _ = -(a * c) * (b * d) := by rw [h3]; noncomm_ring
    _ = -(c * (a * d) * b) := by rw [h1, h4]; noncomm_ring
    _ = _ := by rw [h2]; noncomm_ring

theorem commute_conjTranspose {n : Type*} [Fintype n] {X Y : Matrix n n ℂ} (h : Commute X Y) :
    Commute Xᴴ Yᴴ := by
  have := congrArg Matrix.conjTranspose h.eq
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at this
  exact this.symm

section Pair

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] {M : ℕ}

theorem pairEvent_eq (x : Torus d L) (i j : C) (b : Bool) (τ₁ τ₂ : Fin M) :
    (pairEvent x i j b τ₁ τ₂ : Op (Event M (PLetter d L C))) =
      ann (pairDown x j b τ₂) * ann (pairUp x i b τ₁) := rfl

theorem commute_pairSourceAt_of {Z : Op (Event M (PLetter d L C))} (S : CellData C) (s γ : ℝ)
    (x : Torus d L) (h : ∀ i j b τ₁ τ₂, Commute Z (pairEvent x i j b τ₁ τ₂)) :
    Commute Z (pairSourceAt S s M γ x) := by
  have h1 : ∀ b, Commute Z (pairSource S s M x b) := fun b => by
    unfold pairSource
    exact (Commute.sum_right _ _ _ fun τ₁ _ => Commute.sum_right _ _ _ fun τ₂ _ =>
      Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
        (h i j b τ₁ τ₂).smul_right _).smul_right _
  unfold pairSourceAt
  exact ((h1 _).smul_right _).add_right ((h1 _).smul_right _)

theorem commute_pairSourceAt (S : CellData C) (s γ γ' : ℝ) (x x' : Torus d L) :
    Commute (pairSourceAt S s M γ x : Op (Event M (PLetter d L C))) (pairSourceAt S s M γ' x') := by
  have ha := fun m n : Event M (PLetter d L C) => eq_neg_of_add_eq_zero_left (isCar_ann.anti m n)
  refine commute_pairSourceAt_of S s γ' x' fun i j b τ₁ τ₂ =>
    (commute_pairSourceAt_of S s γ x fun i' j' b' τ₁' τ₂' => ?_).symm
  exact commute_pair (ha _ _) (ha _ _) (ha _ _) (ha _ _)

theorem commute_pairSourceAt_conj (S : CellData C) (s γ γ' : ℝ) {x x' : Torus d L} (hx : x ≠ x') :
    Commute (pairSourceAt S s M γ x : Op (Event M (PLetter d L C)))ᴴ
      (pairSourceAt S s M γ' x') := by
  have ha : ∀ m n : Event M (PLetter d L C), n ≠ m → (ann m)ᴴ * ann n = -(ann n * (ann m)ᴴ) := by
    intro m n hmn
    have := isCar_ann.mixed n m
    rw [ite_eq_right hmn] at this
    exact eq_neg_of_add_eq_zero_right this
  have hne : ∀ (i i' : C) (σ σ' : Spin) (b b' : Bool) (τ τ' : Fin M),
      (toLex (τ', toLex ((⟨x', i', σ'⟩ : Mode d L C), b')) : Event M (PLetter d L C)) ≠
        toLex (τ, toLex ((⟨x, i, σ⟩ : Mode d L C), b)) := by
    intro i i' σ σ' b b' τ τ' e
    exact hx (congrArg (fun m : Event M (PLetter d L C) => (ofLex (ofLex m).2).1.cell) e).symm
  have h1 : ∀ i j b τ₁ τ₂, Commute (pairEvent x i j b τ₁ τ₂ : Op (Event M (PLetter d L C)))ᴴ
      (pairSourceAt S s M γ' x') := by
    intro i j b τ₁ τ₂
    refine commute_pairSourceAt_of S s γ' x' fun i' j' b' τ₁' τ₂' => ?_
    rw [pairEvent_eq, Matrix.conjTranspose_mul, pairEvent_eq]
    exact commute_pair (ha _ _ (hne _ _ _ _ _ _ _ _)) (ha _ _ (hne _ _ _ _ _ _ _ _))
      (ha _ _ (hne _ _ _ _ _ _ _ _)) (ha _ _ (hne _ _ _ _ _ _ _ _))
  have h2 : Commute (pairSourceAt S s M γ' x' : Op (Event M (PLetter d L C)))ᴴ
      (pairSourceAt S s M γ x) := by
    refine commute_pairSourceAt_of S s γ x fun i j b τ₁ τ₂ => ?_
    have := commute_conjTranspose (h1 i j b τ₁ τ₂)
    rw [Matrix.conjTranspose_conjTranspose] at this
    exact this.symm
  have := commute_conjTranspose h2
  rw [Matrix.conjTranspose_conjTranspose] at this
  exact this.symm

theorem isEvenOp_pairSource (S : CellData C) (s : ℝ) (x : Torus d L) (b : Bool) :
    IsEvenOp (pairSource S s M x b : Op (Event M (PLetter d L C))) := by
  unfold pairSource pairEvent
  exact IsEvenOp.smul _ (IsEvenOp.sum _ _ fun _ _ => IsEvenOp.sum _ _ fun _ _ =>
    IsEvenOp.sum _ _ fun _ _ => IsEvenOp.sum _ _ fun _ _ => IsEvenOp.smul _
      ((isOddOp_ann _).mul (isOddOp_ann _)))

theorem isEvenOp_pairSourceAt (S : CellData C) (s γ : ℝ) (x : Torus d L) :
    IsEvenOp (pairSourceAt S s M γ x : Op (Event M (PLetter d L C))) := by
  unfold pairSourceAt
  exact ((isEvenOp_pairSource S s x _).smul _).add ((isEvenOp_pairSource S s x _).smul _)

/-! ### Weights of the letters -/

theorem pairSource_mul_gam (S : CellData C) (s : ℝ) (x : Torus d L) (b : Bool)
    (μ : PLetter d L C → ℂ) (r : ℂ) (h : ∀ i σ, μ (toLex ((⟨x, i, σ⟩ : Mode d L C), b)) = r) :
    pairSource S s M x b * gam (fun m => μ (evLetter m)) =
      r ^ 2 • (gam (fun m => μ (evLetter m)) * pairSource S s M x b) := by
  have h1 : ∀ (i j : C) (τ₁ τ₂ : Fin M), pairEvent x i j b τ₁ τ₂ * gam (fun m => μ (evLetter m)) =
      r ^ 2 • (gam (fun m => μ (evLetter m)) * pairEvent x i j b τ₁ τ₂) := by
    intro i j τ₁ τ₂
    rw [pairEvent_eq, Matrix.mul_assoc, ann_mul_gam, Matrix.mul_smul, ← Matrix.mul_assoc,
      ann_mul_gam, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    congr 1
    have e1 : μ (evLetter (pairUp x i b τ₁)) = r := h i Spin.up
    have e2 : μ (evLetter (pairDown x j b τ₂)) = r := h j Spin.down
    rw [e1, e2, sq]
  unfold pairSource
  simp only [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum, h1,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_smul]
  congr 1
  ring

theorem pairSourceAt_mul_gam (S : CellData C) (s γ : ℝ) (x : Torus d L)
    (μ : PLetter d L C → ℂ) (r : ℂ)
    (h : ∀ i σ b, μ (toLex ((⟨x, i, σ⟩ : Mode d L C), b)) = r) :
    pairSourceAt S s M γ x * gam (fun m => μ (evLetter m)) =
      r ^ 2 • (gam (fun m => μ (evLetter m)) * pairSourceAt S s M γ x) := by
  unfold pairSourceAt
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, pairSource_mul_gam S s x false μ r fun i σ => h i σ false,
    pairSource_mul_gam S s x true μ r fun i σ => h i σ true, smul_add]
  congr 1 <;> rw [smul_comm]

theorem pairSourceAt_mul_phase (S : CellData C) (s γ α : ℝ) (x : Torus d L)
    (ν : PLetter d L C → ℂ)
    (h1 : ∀ i σ, ν (toLex ((⟨x, i, σ⟩ : Mode d L C), false)) = Complex.exp (-(Complex.I * α)))
    (h2 : ∀ i σ, ν (toLex ((⟨x, i, σ⟩ : Mode d L C), true)) = Complex.exp (Complex.I * α)) :
    pairSourceAt S s M γ x * gam (fun m => ν (evLetter m)) =
      gam (fun m => ν (evLetter m)) * pairSourceAt S s M (γ - 2 * α) x := by
  unfold pairSourceAt
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, pairSource_mul_gam S s x false ν _ h1,
    pairSource_mul_gam S s x true ν _ h2, smul_smul, smul_smul, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 3 <;> · push_cast; ring_nf

/-! ### The norm -/

theorem norm_pairSource_le (S : CellData C) (s : ℝ) (x : Torus d L) (b : Bool) :
    ‖(pairSource S s M x b : Op (Event M (PLetter d L C)))‖ ≤ (s / M) ^ 2 * (fSum S * M) := by
  have h0 : (pairSource S s M x b : Op (Event M (PLetter d L C))) =
      ((((s / M) ^ 2 * (eps x : ℤ) * (if b then -1 else 1) : ℝ)) : ℂ) •
        ∑ i : C, ∑ j : C, (S.f i j : ℂ) •
          (sumAnn M (toLex ((⟨x, j, Spin.down⟩ : Mode d L C), b)) *
            sumAnn M (toLex ((⟨x, i, Spin.up⟩ : Mode d L C), b))) := by
    unfold pairSource
    congr 1
    have e : ∀ i j, (S.f i j : ℂ) • (sumAnn M (toLex ((⟨x, j, Spin.down⟩ : Mode d L C), b)) *
        sumAnn M (toLex ((⟨x, i, Spin.up⟩ : Mode d L C), b))) =
        ∑ τ₁ : Fin M, ∑ τ₂ : Fin M, (S.f i j : ℂ) • pairEvent x i j b τ₁ τ₂ := by
      intro i j
      unfold sumAnn pairEvent
      rw [Finset.sum_mul_sum, Finset.sum_comm]
      simp only [Finset.smul_sum]
    simp only [e]
    calc ∑ τ₁ : Fin M, ∑ τ₂ : Fin M, ∑ i : C, ∑ j : C, (S.f i j : ℂ) • pairEvent x i j b τ₁ τ₂
        = ∑ τ₁ : Fin M, ∑ i : C, ∑ τ₂ : Fin M, ∑ j : C, (S.f i j : ℂ) • pairEvent x i j b τ₁ τ₂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : C, ∑ τ₁ : Fin M, ∑ τ₂ : Fin M, ∑ j : C, (S.f i j : ℂ) • pairEvent x i j b τ₁ τ₂ :=
          Finset.sum_comm
      _ = ∑ i : C, ∑ τ₁ : Fin M, ∑ j : C, ∑ τ₂ : Fin M, (S.f i j : ℂ) • pairEvent x i j b τ₁ τ₂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h1 : ‖((((s / M) ^ 2 * (eps x : ℤ) * (if b then -1 else 1) : ℝ)) : ℂ)‖ = (s / M) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    rcases Int.units_eq_one_or (eps x) with h | h <;> cases b <;> simp [h]
  rw [h0, norm_smul, h1]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  unfold fSum
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_sumAnn_mul_le _ _) (abs_nonneg _)

theorem norm_pairSourceAt_le (S : CellData C) (s γ : ℝ) (x : Torus d L) :
    ‖(pairSourceAt S s M γ x : Op (Event M (PLetter d L C)))‖ ≤
      2 * ((s / M) ^ 2 * (fSum S * M)) := by
  unfold pairSourceAt
  refine (norm_add_le _ _).trans ?_
  have e1 : ‖Complex.exp (Complex.I * γ)‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I γ
  have e2 : ‖Complex.exp (-(Complex.I * γ))‖ = 1 := by
    rw [show -(Complex.I * (γ : ℂ)) = ((-γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_smul, norm_smul, e1, e2, one_mul, one_mul, two_mul]
  exact add_le_add (norm_pairSource_le S s x _) (norm_pairSource_le S s x _)

/-- The operator `V_{bw}` of the paper: the pair field, divided by the weight of two hops. -/
noncomputable def hopV (S : CellData C) (t' s : ℝ) (M : ℕ) (γ : ℝ) (x : Torus d L) :
    Op (Event M (PLetter d L C)) := ((M / (s * t') : ℝ) : ℂ) • pairSourceAt S s M γ x

theorem hopV_conj (S : CellData C) (t' s : ℝ) (γ : ℝ) (x : Torus d L) :
    (hopV S t' s M γ x : Op (Event M (PLetter d L C)))ᴴ =
      ((M / (s * t') : ℝ) : ℂ) • (pairSourceAt S s M γ x)ᴴ := by
  unfold hopV
  rw [Matrix.conjTranspose_smul]
  congr 1
  exact Complex.conj_ofReal _

theorem norm_hopV_sub_le (S : CellData C) {t' s : ℝ} (ht' : 0 < t') (hs : 0 < s) (hM : 0 < M)
    (γ : ℝ) (x : Torus d L) :
    ‖(hopV S t' s M γ x : Op (Event M (PLetter d L C))) - (hopV S t' s M γ x)ᴴ‖ ≤ srcB S t' s := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ‖(hopV S t' s M γ x : Op (Event M (PLetter d L C)))‖ ≤ 2 * s * fSum S / t' := by
    unfold hopV
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_pairSourceAt_le S s γ x) (by positivity)).trans_eq ?_
    field_simp
  refine (norm_sub_le _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  unfold srcB
  calc _ ≤ 2 * s * fSum S / t' + 2 * s * fSum S / t' := add_le_add h1 h1
    _ = _ := by ring

theorem fSum_pos (S : CellData C) : 0 < fSum S := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 S.f_ne_zero
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
  refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun _ _ => abs_nonneg _)
      ⟨j, Finset.mem_univ j, abs_pos.2 hj⟩⟩

/-- The factor of a cut bond, without the phases. -/
noncomputable def cutC (S : CellData C) (t' s γ : ℝ) (M : ℕ) (o φ : ℝ) (x : Torus d L) :
    Op (Event M (PLetter d L C)) :=
  (Real.cos φ : ℂ) • 1 + ((o * Real.sin φ / srcB S t' s : ℝ) : ℂ) •
    (hopV S t' s M γ x - (hopV S t' s M γ x)ᴴ)

theorem norm_cutC_le (S : CellData C) {t' s : ℝ} (ht' : 0 < t') (hs : 0 < s) (hM : 0 < M)
    (γ : ℝ) {o : ℝ} (ho : o = 1 ∨ o = -1) (φ : ℝ) (x : Torus d L) :
    ‖(cutC S t' s γ M o φ x : Op (Event M (PLetter d L C)))‖ ≤ 1 := by
  have hB : 0 < srcB S t' s := by
    have := fSum_pos S
    unfold srcB
    positivity
  set X : Op (Event M (PLetter d L C)) := (((srcB S t' s)⁻¹ : ℝ) : ℂ) •
    (hopV S t' s M γ x - (hopV S t' s M γ x)ᴴ) with hX
  have h1 : Xᴴ = -X := by
    rw [hX, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, ← smul_neg, neg_sub]
    congr 1
    exact Complex.conj_ofReal _
  have h2 : ‖X‖ ≤ 1 := by
    rw [hX, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hB),
      inv_mul_le_iff₀ hB, mul_one]
    exact norm_hopV_sub_le S ht' hs hM γ x
  have h3 : (Real.cos φ) ^ 2 + (o * Real.sin φ) ^ 2 = 1 := by
    rcases ho with rfl | rfl <;> nlinarith [Real.sin_sq_add_cos_sq φ]
  have h4 := norm_cos_add_sin_le h1 h2 h3
  have e : (cutC S t' s γ M o φ x : Op (Event M (PLetter d L C))) =
      (Real.cos φ : ℂ) • 1 + ((o * Real.sin φ : ℝ) : ℂ) • X := by
    unfold cutC
    rw [hX, smul_smul]
    congr 3
    push_cast
    ring
  rw [e]
  exact h4

theorem isEvenOp_cutC (S : CellData C) (t' s γ o φ : ℝ) (x : Torus d L) :
    IsEvenOp (cutC S t' s γ M o φ x : Op (Event M (PLetter d L C))) := by
  have hV : IsEvenOp (hopV S t' s M γ x : Op (Event M (PLetter d L C))) :=
    (isEvenOp_pairSourceAt S s γ x).smul _
  unfold cutC
  rw [sub_eq_add_neg, ← neg_one_smul ℂ]
  exact (isEvenOp_one.smul _).add ((hV.add (hV.adjoint.smul _)).smul _)

theorem commute_cutC (S : CellData C) (t' s γ o φ : ℝ) {x x' : Torus d L} (hx : x ≠ x') :
    Commute (cutC S t' s γ M o φ x : Op (Event M (PLetter d L C))) (hopV S t' s M γ x') ∧
      Commute (cutC S t' s γ M o φ x : Op (Event M (PLetter d L C))) (hopV S t' s M γ x')ᴴ := by
  have h1 : Commute (hopV S t' s M γ x : Op (Event M (PLetter d L C))) (hopV S t' s M γ x') :=
    ((commute_pairSourceAt S s γ γ x x').smul_left _).smul_right _
  have h2 : Commute (hopV S t' s M γ x : Op (Event M (PLetter d L C)))ᴴ (hopV S t' s M γ x') := by
    rw [hopV_conj]
    exact ((commute_pairSourceAt_conj S s γ γ hx).smul_left _).smul_right _
  have h3 := commute_conjTranspose h1
  have h4 := commute_conjTranspose h2
  rw [Matrix.conjTranspose_conjTranspose] at h4
  unfold cutC
  exact ⟨((Commute.one_left _).smul_left _).add_left ((h1.sub_left h2).smul_left _),
    ((Commute.one_left _).smul_left _).add_left ((h4.sub_left h3).smul_left _)⟩

end Pair

end MeissnerFlux.Win
