-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.CellExistsVec

/-!
# Pairs on a cycle (the operator `h'` in the proof of Lemma 5.3)

The operator is a sum of nonnegative terms, one for each bond, and the common kernel of these terms
is spanned by the state without pairs and the state with one pair and constant amplitude.
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace CellRing

section Kernel

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A nonnegative matrix has a gap above its kernel. -/
theorem exists_gap_of_ker {W P : Matrix n n ℂ} (hW : W.PosSemidef) (hP : P.IsHermitian)
    (hP2 : P * P = P) (hWP : W * P = 0) (hker : ∀ x, W *ᵥ x = 0 → P *ᵥ x = x) :
    ∃ δ > (0 : ℝ), δ • (1 - P) ≤ W := by
  have hPpsd : P.PosSemidef := by
    have : P = Pᴴ * P := by rw [hP.eq, hP2]
    rw [this]
    exact Matrix.posSemidef_conjTranspose_mul_self P
  have hsum : (W + P).PosDef := by
    refine (hW.add hPpsd).posDef_iff_isUnit.2 ?_
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have hPx : P *ᵥ x = 0 := by
      have h1 := congrArg (P *ᵥ ·) hx
      have hPW : P * W = 0 := by
        have := congrArg Matrix.conjTranspose hWP
        rwa [Matrix.conjTranspose_mul, hW.1.eq, hP.eq, Matrix.conjTranspose_zero] at this
      simp only [Matrix.mulVec_mulVec, Matrix.mul_add, hPW, hP2, zero_add,
        Matrix.mulVec_zero] at h1
      exact h1
    have hWx : W *ᵥ x = 0 := by
      rw [Matrix.add_mulVec, hPx, add_zero] at hx
      exact hx
    exact hx0 ((hker x hWx).symm.trans hPx)
  obtain ⟨δ, hδ, hle⟩ : ∃ δ > (0 : ℝ), δ • (1 : Matrix n n ℂ) ≤ W + P := by
    rcases isEmpty_or_nonempty n with hn | hn
    · refine ⟨1, one_pos, le_of_eq ?_⟩
      ext i
      exact hn.elim i
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min hsum.1.eigenvalues
      refine ⟨hsum.1.eigenvalues i₀, hsum.eigenvalues_pos i₀, ?_⟩
      have hsa : IsSelfAdjoint (W + P) := hsum.1
      have := (algebraMap_le_iff_le_spectrum (R := ℝ) (r := hsum.1.eigenvalues i₀) hsa).2 ?_
      · rwa [Algebra.algebraMap_eq_smul_one] at this
      · intro x hx
        rw [hsum.1.spectrum_real_eq_range_eigenvalues] at hx
        obtain ⟨i, rfl⟩ := hx
        exact hi₀ i
  refine ⟨δ, hδ, ?_⟩
  have hconj := star_left_conjugate_le_conjugate hle (1 - P)
  have hPW : P * W = 0 := by
    have := congrArg Matrix.conjTranspose hWP
    rwa [Matrix.conjTranspose_mul, hW.1.eq, hP.eq, Matrix.conjTranspose_zero] at this
  have hs : star (1 - P) = 1 - P := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq]
  have h1 : star (1 - P) * (δ • 1) * (1 - P) = δ • (1 - P) := by
    rw [hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hP2]
    abel
  have h2 : star (1 - P) * (W + P) * (1 - P) = W := by
    rw [hs]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_add,
      Matrix.add_mul, hP2, hWP, hPW, Matrix.zero_mul]
    abel
  rwa [h1, h2] at hconj

end Kernel

section Cycle

variable {m : ℕ} [NeZero m]

/-- The rings in the state `φ_2` are those with the value `true`. -/
abbrev Conf (m : ℕ) : Type := ZMod m → Bool

/-- The exchange of the values at `a` and `a + 1`. -/
def flipConf (a : ZMod m) (η : Conf m) : Conf m := fun b => η (Equiv.swap a (a + 1) b)

omit [NeZero m] in
theorem flipConf_flipConf (a : ZMod m) (η : Conf m) : flipConf a (flipConf a η) = η := by
  funext b
  simp [flipConf]

/-- The configuration without pairs. -/
def noPair : Conf m := fun _ => false

/-- The configuration with one pair, at `b`. -/
def onePair (b : ZMod m) : Conf m := fun c => decide (c = b)

/-- The vector of the state without pairs. -/
def vecO : Conf m → ℂ := Pi.single noPair 1

/-- The vector of the state with one pair and constant amplitude. -/
noncomputable def vecP : Conf m → ℂ := ∑ b : ZMod m, ((√m)⁻¹ : ℂ) • Pi.single (onePair b) 1

omit [NeZero m] in
theorem onePair_injective : Function.Injective (onePair : ZMod m → Conf m) := by
  intro b c h
  have := congrFun h b
  simpa [onePair] using this

omit [NeZero m] in
theorem onePair_ne_noPair (b : ZMod m) : (onePair b : Conf m) ≠ noPair := by
  intro h
  have := congrFun h b
  simp [onePair, noPair] at this

theorem star_vecO_dot (y : Conf m → ℂ) : star vecO ⬝ᵥ y = y noPair := by
  rw [vecO, ← Pi.single_star, star_one, single_one_dotProduct]

theorem star_vecP_dot (y : Conf m → ℂ) :
    star vecP ⬝ᵥ y = ((√m)⁻¹ : ℂ) * ∑ b : ZMod m, y (onePair b) := by
  rw [vecP, star_sum, sum_dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_smul, smul_dotProduct, ← Pi.single_star, star_one, single_one_dotProduct, smul_eq_mul]
  simp

theorem vecP_onePair (b : ZMod m) : (vecP (onePair b) : ℂ) = ((√m)⁻¹ : ℂ) := by
  rw [vecP, Finset.sum_apply, Finset.sum_eq_single b]
  · simp
  · intro c _ hc
    rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h => hc (onePair_injective h).symm), smul_zero]
  · simp

theorem vecP_of_ne {η : Conf m} (hη : ∀ b, η ≠ onePair b) : (vecP η : ℂ) = 0 := by
  rw [vecP, Finset.sum_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Pi.smul_apply, Pi.single_eq_of_ne (hη b), smul_zero]

theorem sqrt_inv_mul : ((√m)⁻¹ : ℂ) * (m * ((√m)⁻¹ : ℂ)) = 1 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h1 : (√(m : ℝ))⁻¹ * (m * (√(m : ℝ))⁻¹) = 1 := by
    have h2 : √(m : ℝ) * √(m : ℝ) = m := Real.mul_self_sqrt hm.le
    have h3 : √(m : ℝ) ≠ 0 := (Real.sqrt_pos.2 hm).ne'
    field_simp
    nlinarith
  exact_mod_cast h1

theorem vecO_unit : star (vecO : Conf m → ℂ) ⬝ᵥ vecO = 1 := by
  rw [star_vecO_dot, vecO, Pi.single_eq_same]

theorem vecP_unit : star (vecP : Conf m → ℂ) ⬝ᵥ vecP = 1 := by
  rw [star_vecP_dot, Finset.sum_congr rfl fun b _ => vecP_onePair b, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, sqrt_inv_mul]

theorem vecO_vecP : star (vecO : Conf m → ℂ) ⬝ᵥ vecP = 0 := by
  rw [star_vecO_dot, vecP_of_ne fun b => (onePair_ne_noPair b).symm]

/-- The operator of the pairs on the cycle, with the repulsion `V` and the hopping `u`. -/
noncomputable def pairHam (V u : ℝ) : Matrix (Conf m) (Conf m) ℂ := fun ξ η =>
  ((∑ a : ZMod m, ((if ξ = η then ((if η a = true ∧ η (a + 1) = true then V else 0) +
    u * ((if η a = true then 1 else 0) + if η (a + 1) = true then 1 else 0)) else 0) -
    (if η a ≠ η (a + 1) ∧ ξ = flipConf a η then u else 0)) : ℝ) : ℂ)

/-- Two pairs on neighboring rings. -/
noncomputable def nnOp (a : ZMod m) : Matrix (Conf m) (Conf m) ℂ :=
  Matrix.diagonal fun η => if η a = true ∧ η (a + 1) = true then 1 else 0

/-- The exchange of two neighboring rings. -/
noncomputable def flipOp (a : ZMod m) : Matrix (Conf m) (Conf m) ℂ :=
  fun ξ η => if ξ = flipConf a η then 1 else 0

omit [NeZero m] in
theorem flipConf_eq_iff {a : ZMod m} {ξ η : Conf m} : ξ = flipConf a η ↔ flipConf a ξ = η :=
  ⟨fun h => by rw [h, flipConf_flipConf], fun h => by rw [← h, flipConf_flipConf]⟩

theorem flipOp_mulVec (a : ZMod m) (x : Conf m → ℂ) (η : Conf m) :
    (flipOp a *ᵥ x) η = x (flipConf a η) := by
  simp [flipOp, Matrix.mulVec, dotProduct, flipConf_eq_iff]

theorem flipOp_isHermitian (a : ZMod m) : (flipOp a).IsHermitian := by
  ext ξ η
  rw [Matrix.conjTranspose_apply, flipOp, flipOp]
  have h : (η = flipConf a ξ) ↔ (ξ = flipConf a η) := by
    rw [flipConf_eq_iff, eq_comm]
  simp only [h]
  split_ifs <;> simp

theorem flipOp_mul_self (a : ZMod m) : flipOp a * flipOp a = (1 : Matrix (Conf m) (Conf m) ℂ) := by
  ext ξ η
  have key := flipOp_mulVec a (fun ζ => flipOp a ζ η) ξ
  have hiff : (flipConf a ξ = flipConf a η) = (ξ = η) :=
    propext ⟨fun h => by rw [← flipConf_flipConf a ξ, h, flipConf_flipConf], fun h => by rw [h]⟩
  change (flipOp a *ᵥ fun ζ => flipOp a ζ η) ξ = _
  rw [key, flipOp, Matrix.one_apply]
  simp only [hiff]

theorem nnOp_posSemidef (a : ZMod m) : (nnOp a).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun η => ?_
  simp only [Pi.zero_apply]
  split_ifs <;> simp

theorem one_sub_flipOp_posSemidef (a : ZMod m) :
    (1 - flipOp a : Matrix (Conf m) (Conf m) ℂ).PosSemidef := by
  have h : (1 - flipOp a : Matrix (Conf m) (Conf m) ℂ) =
      (1 / 2 : ℝ) • ((1 - flipOp a)ᴴ * (1 - flipOp a)) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (flipOp_isHermitian a).eq,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, flipOp_mul_self, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
    module
  rw [h]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

omit [NeZero m] in
theorem flipConf_of_eq {a : ZMod m} {η : Conf m} (h : η a = η (a + 1)) : flipConf a η = η := by
  funext b
  rw [flipConf]
  by_cases hb : b = a
  · rw [hb, Equiv.swap_apply_left, h]
  · by_cases hb' : b = a + 1
    · rw [hb', Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne hb hb']

theorem pairHam_eq (V u : ℝ) : (pairHam V u : Matrix (Conf m) (Conf m) ℂ) =
    ∑ a : ZMod m, ((V + 2 * u) • nnOp a + u • (1 - flipOp a)) := by
  ext ξ η
  rw [pairHam, Complex.ofReal_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, nnOp,
    Matrix.diagonal_apply, Matrix.one_apply, flipOp]
  by_cases h : η a = η (a + 1)
  · rw [flipConf_of_eq h, h]
    by_cases hξ : ξ = η
    · subst hξ
      cases hb : ξ (a + 1)
      · simp [h, hb]
      · simp [h, hb]
        ring
    · simp [hξ]
  · have h1 : ¬(η a = true ∧ η (a + 1) = true) := fun h2 => h (h2.1.trans h2.2.symm)
    have h3 : ((if η a = true then (1 : ℝ) else 0) + if η (a + 1) = true then 1 else 0) = 1 := by
      revert h
      cases η a <;> cases η (a + 1) <;> simp
    have h4 : (if ξ = η then (if ξ a = true ∧ ξ (a + 1) = true then (1 : ℂ) else 0) else 0) =
        0 := by
      split_ifs with h6 h7
      · exact absurd (h6 ▸ h7) h1
      · rfl
      · rfl
    have h5 : (if η a = true ∧ η (a + 1) = true then V else 0) = 0 := ite_eq_right h1
    rw [h3, h4, h5]
    simp only [ne_eq, h, not_false_eq_true, true_and]
    split_ifs <;> simp

/-- The kernel of a sum of nonnegative matrices. -/
theorem mulVec_eq_zero_of_sum {n κ : Type*} [Fintype n] [DecidableEq n] (s : Finset κ)
    (A : κ → Matrix n n ℂ) (hA : ∀ i ∈ s, (A i).PosSemidef) {x : n → ℂ}
    (hx : (∑ i ∈ s, A i) *ᵥ x = 0) : ∀ i ∈ s, A i *ᵥ x = 0 := by
  have hsum : ∑ i ∈ s, star x ⬝ᵥ (A i *ᵥ x) = 0 := by
    have := congrArg (star x ⬝ᵥ ·) hx
    simp only [Matrix.sum_mulVec, dotProduct_sum, dotProduct_zero] at this
    exact this
  intro i hi
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
    (hA j hj).dotProduct_mulVec_nonneg x).1 hsum i hi
  exact (hA i hi).dotProduct_mulVec_zero_iff.1 h0

/-- What the vectors in the kernel of the spin model satisfy. -/
structure IsKer (x : Conf m → ℂ) : Prop where
  nn : ∀ a η, η a = true → η (a + 1) = true → x η = 0
  fl : ∀ a η, x (flipConf a η) = x η

theorem term_posSemidef {V u : ℝ} (hV : 0 ≤ V) (hu : 0 < u) (a : ZMod m) :
    ((V + 2 * u) • nnOp a + u • (1 - flipOp a) : Matrix (Conf m) (Conf m) ℂ).PosSemidef :=
  ((nnOp_posSemidef a).smul (by positivity)).add ((one_sub_flipOp_posSemidef a).smul hu.le)

theorem isKer_of_mulVec {V u : ℝ} (hV : 0 ≤ V) (hu : 0 < u) {x : Conf m → ℂ}
    (hx : pairHam V u *ᵥ x = 0) : IsKer x := by
  rw [pairHam_eq] at hx
  have h1 := mulVec_eq_zero_of_sum _ _ (fun a _ => term_posSemidef hV hu a) hx
  have h2 : ∀ a, nnOp a *ᵥ x = 0 ∧ (1 - flipOp a) *ᵥ x = 0 := by
    intro a
    have h3 : (∑ i : Bool, (if i then (V + 2 * u) • nnOp a else u • (1 - flipOp a))) *ᵥ x = 0 := by
      rw [Fintype.sum_bool]
      exact h1 a (Finset.mem_univ a)
    have h4 := mulVec_eq_zero_of_sum _ _ (fun i _ => ?_) h3
    · have h5 := h4 true (Finset.mem_univ _)
      have h6 := h4 false (Finset.mem_univ _)
      simp only [ite_true, Bool.false_eq_true, ite_false, Matrix.smul_mulVec] at h5 h6
      exact ⟨(smul_eq_zero.1 h5).resolve_left (by positivity),
        (smul_eq_zero.1 h6).resolve_left hu.ne'⟩
    · cases i
      · exact (one_sub_flipOp_posSemidef a).smul hu.le
      · exact (nnOp_posSemidef a).smul (by positivity)
  refine ⟨fun a η h h' => ?_, fun a η => ?_⟩
  · have h3 := congrFun (h2 a).1 η
    rw [nnOp, Matrix.mulVec_diagonal] at h3
    simpa [h, h'] using h3
  · have h3 := congrFun (h2 a).2 η
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, flipOp_mulVec, Pi.zero_apply] at h3
    exact (sub_eq_zero.1 h3).symm

theorem mulVec_of_isKer {V u : ℝ} {x : Conf m → ℂ} (hx : IsKer x) : pairHam V u *ᵥ x = 0 := by
  rw [pairHam_eq, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h1 : nnOp a *ᵥ x = 0 := by
    ext η
    rw [nnOp, Matrix.mulVec_diagonal]
    split_ifs with h
    · rw [hx.nn a η h.1 h.2, mul_zero]; rfl
    · rw [zero_mul]; rfl
  have h2 : (1 - flipOp a) *ᵥ x = 0 := by
    ext η
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, flipOp_mulVec, hx.fl, sub_self]; rfl
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, h1, h2, smul_zero, smul_zero,
    add_zero]

/-- A vector in the kernel is invariant under all exchanges of two rings. -/
theorem IsKer.swap {x : Conf m → ℂ} (hx : IsKer x) (b c : ZMod m) (η : Conf m) :
    x (fun d => η (Equiv.swap b c d)) = x η := by
  have key : ∀ (k : ℕ) (η : Conf m), x (fun d => η (Equiv.swap b (b + k) d)) = x η := by
    intro k
    induction k with
    | zero => intro η; simp
    | succ k ih =>
      intro η
      by_cases h1 : b = b + k
      · have h2 : b + ((k + 1 : ℕ) : ZMod m) = b + 1 := by
          rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← h1]
        rw [h2]
        exact hx.fl b η
      by_cases h3 : b = b + (k + 1 : ℕ)
      · rw [← h3]; simp
      have h4 : b + ((k + 1 : ℕ) : ZMod m) = b + k + 1 := by
        rw [Nat.cast_add, Nat.cast_one, add_assoc]
      rw [h4] at h3 ⊢
      have h5 := Equiv.swap_mul_swap_mul_swap (x := b) (y := b + k) (z := b + k + 1) h1 h3
      rw [Equiv.swap_comm b, ← h5]
      have h6 := hx.fl (b + k) (fun d => η ((Equiv.swap (b + k) (b + k + 1) *
        Equiv.swap b (b + k)) d))
      have h7 := ih (fun d => η (Equiv.swap (b + k) (b + k + 1) d))
      have h8 := hx.fl (b + k) η
      exact h6.trans (h7.trans h8)
  have h := key (c - b).val η
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h

theorem IsKer.two_pairs (hm : 2 ≤ m) {x : Conf m → ℂ} (hx : IsKer x) {η : Conf m} {b c : ZMod m}
    (hbc : b ≠ c) (hb : η b = true) (hc : η c = true) : x η = 0 := by
  have : Fact (1 < m) := ⟨hm⟩
  have hb1 : b ≠ b + 1 := fun h => one_ne_zero (left_eq_add.1 h)
  rw [← hx.swap c (b + 1) η]
  refine hx.nn b _ ?_ ?_
  · rw [Equiv.swap_apply_of_ne_of_ne hbc hb1, hb]
  · rw [Equiv.swap_apply_right, hc]

theorem IsKer.onePair {x : Conf m → ℂ} (hx : IsKer x) (b : ZMod m) :
    x (onePair b) = x (onePair 0) := by
  rw [← hx.swap b 0 (CellRing.onePair 0)]
  congr 1
  funext c
  unfold CellRing.onePair
  congr 1
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]

/-- Every configuration has no pair, one pair, or two pairs. -/
theorem conf_cases (η : Conf m) : η = noPair ∨ (∃ b, η = onePair b) ∨
    ∃ b c, b ≠ c ∧ η b = true ∧ η c = true := by
  by_cases h0 : ∃ b, η b = true
  · obtain ⟨b, hb⟩ := h0
    by_cases h1 : ∃ c, b ≠ c ∧ η c = true
    · obtain ⟨c, hc, hc'⟩ := h1
      exact Or.inr (Or.inr ⟨b, c, hc, hb, hc'⟩)
    · refine Or.inr (Or.inl ⟨b, ?_⟩)
      funext c
      rw [onePair]
      by_cases hcb : c = b
      · rw [hcb, hb]; simp
      · have : η c ≠ true := fun h => h1 ⟨c, Ne.symm hcb, h⟩
        simp [hcb, this]
  · refine Or.inl ?_
    funext b
    have : η b ≠ true := fun h => h0 ⟨b, h⟩
    simpa [noPair] using this

theorem isKer_vecO : IsKer (vecO : Conf m → ℂ) := by
  have h0 : ∀ η : Conf m, vecO η = if η = noPair then (1 : ℂ) else 0 := fun η => by
    rw [vecO, Pi.single_apply]
  refine ⟨fun a η h _ => ?_, fun a η => ?_⟩
  · rw [h0, ite_eq_right]
    rintro rfl
    simp [noPair] at h
  · have h1 : flipConf a η = noPair ↔ η = noPair := by
      rw [← flipConf_eq_iff, flipConf_of_eq (a := a) (η := noPair) rfl]
    rw [h0, h0]
    simp only [h1]

theorem isKer_vecP (hm : 2 ≤ m) : IsKer (vecP : Conf m → ℂ) := by
  have : Fact (1 < m) := ⟨hm⟩
  have hflip : ∀ (a b : ZMod m), flipConf a (onePair b) = onePair (Equiv.swap a (a + 1) b) := by
    intro a b
    funext c
    unfold flipConf onePair
    congr 1
    rw [Equiv.swap_apply_eq_iff]
  refine ⟨fun a η h h' => vecP_of_ne fun b hb => ?_, fun a η => ?_⟩
  · rw [hb, onePair, decide_eq_true_eq] at h h'
    exact one_ne_zero (left_eq_add.1 (h.trans h'.symm))
  · by_cases h : ∃ b, η = onePair b
    · obtain ⟨b, rfl⟩ := h
      rw [hflip, vecP_onePair, vecP_onePair]
    · have h1 : ∀ b, η ≠ onePair b := fun b hb => h ⟨b, hb⟩
      rw [vecP_of_ne h1, vecP_of_ne]
      intro b hb
      refine h1 (Equiv.swap a (a + 1) b) ?_
      rw [← hflip, flipConf_eq_iff, hb]

/-- The spin model has a gap above the two states. -/
theorem pairHam_gap (hm : 2 ≤ m) {V u : ℝ} (hV : 0 ≤ V) (hu : 0 < u) :
    ∃ δ > (0 : ℝ), δ • (1 - (proj1 vecO + proj1 vecP : Matrix (Conf m) (Conf m) ℂ)) ≤
      pairHam V u := by
  have hpsd : (pairHam V u : Matrix (Conf m) (Conf m) ℂ).PosSemidef := by
    rw [pairHam_eq]
    exact Matrix.posSemidef_sum _ fun a _ => term_posSemidef hV hu a
  refine exists_gap_of_ker hpsd (two_isHermitian _ _)
    (two_mul_two vecO_unit vecP_unit vecO_vecP) ?_ fun x hx => ?_
  · rw [Matrix.mul_add, mul_proj1 _ _ (mulVec_of_isKer isKer_vecO),
      mul_proj1 _ _ (mulVec_of_isKer (isKer_vecP hm)), add_zero]
  · have hker := isKer_of_mulVec hV hu hx
    have hsqrt : ((√m : ℝ) : ℂ) ≠ 0 := by
      have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
      exact_mod_cast (Real.sqrt_pos.2 hm).ne'
    have hdec : x = x noPair • vecO + (((√m : ℝ) : ℂ) * x (onePair 0)) • vecP := by
      ext η
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      rcases conf_cases η with rfl | ⟨b, rfl⟩ | ⟨b, c, hbc, hb, hc⟩
      · rw [vecP_of_ne fun b => (onePair_ne_noPair b).symm, vecO, Pi.single_eq_same]
        simp
      · rw [vecP_onePair, vecO, Pi.single_eq_of_ne (onePair_ne_noPair b), hker.onePair b]
        field_simp
        simp
      · rw [hker.two_pairs hm hbc hb hc, isKer_vecO.two_pairs hm hbc hb hc,
          (isKer_vecP hm).two_pairs hm hbc hb hc]
        simp
    rw [hdec, two_mulVec_self vecO_unit vecP_unit vecO_vecP]

end Cycle

end CellRing

end MeissnerFlux
