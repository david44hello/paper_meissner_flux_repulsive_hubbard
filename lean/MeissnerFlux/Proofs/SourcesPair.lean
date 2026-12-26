-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SourcesZsrc

/-!
# The pair operators of a window with finitely many slices

Double sums over the slices of time-ordered products of two letters. They are close to `s²` times
the product of the letters, and for a cell without hopping they are the images of the operators of
one cell.
-/

@[expose] public section

namespace MeissnerFlux.Src

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Ordered double sums -/

section Osum

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {M : ℕ}

/-- The product of `A τ₁` and `B τ₂` in the order of the times, with the fermionic sign. -/
def opair (A B : Fin M → 𝔸) (τ₁ τ₂ : Fin M) : 𝔸 :=
  if τ₁ < τ₂ then A τ₁ * B τ₂ else if τ₂ < τ₁ then -(B τ₂ * A τ₁) else 0

/-- The double sum over the slices. -/
noncomputable def osum (s : ℝ) (A B : Fin M → 𝔸) : 𝔸 :=
  (((s / M) ^ 2 : ℝ) : ℂ) • ∑ τ₁, ∑ τ₂, opair A B τ₁ τ₂

theorem norm_osum_sub_le {s : ℝ} (hM : 0 < M) {A B A' B' : Fin M → 𝔸} {k δ : ℝ}
    (hδ : 0 ≤ δ) (hB : ∀ τ, ‖B τ‖ ≤ k) (hA' : ∀ τ, ‖A' τ‖ ≤ k) (h1 : ∀ τ, ‖A τ - A' τ‖ ≤ δ)
    (h2 : ∀ τ, ‖B τ - B' τ‖ ≤ δ) (hA : ∀ τ, ‖A τ‖ ≤ k) (hB' : ∀ τ, ‖B' τ‖ ≤ k) :
    ‖osum s A B - osum s A' B'‖ ≤ s ^ 2 * (2 * k * δ) := by
  have hk : 0 ≤ k := (norm_nonneg _).trans (hA ⟨0, hM⟩)
  have hprod : ∀ {X Y X' Y' : 𝔸}, ‖Y‖ ≤ k → ‖X'‖ ≤ k → ‖X - X'‖ ≤ δ → ‖Y - Y'‖ ≤ δ →
      ‖X * Y - X' * Y'‖ ≤ 2 * k * δ := by
    intro X Y X' Y' h3 h4 h5 h6
    have h7 : X * Y - X' * Y' = (X - X') * Y + X' * (Y - Y') := by noncomm_ring
    rw [h7]
    refine (norm_add_le _ _).trans ?_
    have h8 := (norm_mul_le (X - X') Y).trans (mul_le_mul h5 h3 (norm_nonneg _) hδ)
    have h9 := (norm_mul_le X' (Y - Y')).trans (mul_le_mul h4 h6 (norm_nonneg _) hk)
    linarith
  have hterm : ∀ τ₁ τ₂, ‖opair A B τ₁ τ₂ - opair A' B' τ₁ τ₂‖ ≤ 2 * k * δ := by
    intro τ₁ τ₂
    unfold opair
    split_ifs
    · exact hprod (hB _) (hA' _) (h1 _) (h2 _)
    · rw [neg_sub_neg, norm_sub_rev]
      exact hprod (hA _) (hB' _) (h2 _) (h1 _)
    · rw [sub_zero, norm_zero]
      positivity
  unfold osum
  rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
    ← Finset.sum_sub_distrib]
  have hsum : ‖∑ τ₁, (∑ τ₂, opair A B τ₁ τ₂ - ∑ τ₂, opair A' B' τ₁ τ₂)‖ ≤
      M * (M * (2 * k * δ)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (M * (2 * k * δ))
      fun τ₁ _ => ?_).trans (by simp))
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * k * δ)
      fun τ₂ _ => hterm τ₁ τ₂).trans (by simp))
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans (le_of_eq ?_)
  field_simp

/-- For letters close to `a` and `b` with `b a = - a b` the double sum is close to `s² a b`. -/
theorem norm_osum_sub_const_le {s : ℝ} (hM : 0 < M) {A B : Fin M → 𝔸} {a b : 𝔸} {k δ : ℝ}
    (hδ : 0 ≤ δ) (hab : b * a = -(a * b)) (hB : ∀ τ, ‖B τ‖ ≤ k) (ha : ‖a‖ ≤ k)
    (h1 : ∀ τ, ‖A τ - a‖ ≤ δ) (h2 : ∀ τ, ‖B τ - b‖ ≤ δ) (hA : ∀ τ, ‖A τ‖ ≤ k) (hb : ‖b‖ ≤ k) :
    ‖osum s A B - ((s ^ 2 : ℝ) : ℂ) • (a * b)‖ ≤ s ^ 2 * (2 * k * δ) + s ^ 2 * k ^ 2 / M := by
  have hk : 0 ≤ k := (norm_nonneg _).trans ha
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have h3 := norm_osum_sub_le (s := s) hM hδ hB (A' := fun _ => a) (B' := fun _ => b)
    (fun _ => ha) h1 h2 hA fun _ => hb
  have h4 : osum s (fun _ : Fin M => a) (fun _ => b) - ((s ^ 2 : ℝ) : ℂ) • (a * b) =
      -((((s / M) ^ 2 * M : ℝ) : ℂ) • (a * b)) := by
    have h5 : ∀ τ₁ τ₂ : Fin M, opair (fun _ => a) (fun _ => b) τ₁ τ₂ =
        a * b - if τ₁ = τ₂ then a * b else 0 := by
      intro τ₁ τ₂
      unfold opair
      rcases lt_trichotomy τ₁ τ₂ with h | h | h
      · rw [ite_eq_left h, ite_eq_right h.ne, sub_zero]
      · subst h
        simp
      · rw [ite_eq_right h.not_gt, ite_eq_left h, ite_eq_right h.ne', sub_zero, hab, neg_neg]
    unfold osum
    simp only [h5, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Nat.cast_smul_eq_nsmul ℂ, smul_sub, smul_smul]
    rw [sub_right_comm, ← sub_smul]
    have h6 : (((s / M) ^ 2 : ℝ) : ℂ) * ((M : ℂ) * M) - ((s ^ 2 : ℝ) : ℂ) = 0 := by
      have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      push_cast
      field_simp
      ring
    rw [h6, zero_smul, zero_sub]
    push_cast
    rfl
  have h7 : osum s A B - ((s ^ 2 : ℝ) : ℂ) • (a * b) =
      (osum s A B - osum s (fun _ : Fin M => a) fun _ => b) +
        (osum s (fun _ : Fin M => a) (fun _ => b) - ((s ^ 2 : ℝ) : ℂ) • (a * b)) := by abel
  rw [h7, h4]
  refine (norm_add_le _ _).trans (add_le_add h3 ?_)
  rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h8 : ‖a * b‖ ≤ k * k := (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) hk)
  refine (mul_le_mul_of_nonneg_left h8 (by positivity)).trans (le_of_eq ?_)
  field_simp

theorem map_osum {𝔸' : Type*} [NormedRing 𝔸'] [NormedAlgebra ℂ 𝔸'] (φ : 𝔸 →ₐ[ℂ] 𝔸') (s : ℝ)
    (A B : Fin M → 𝔸) : φ (osum s A B) = osum s (fun τ => φ (A τ)) fun τ => φ (B τ) := by
  unfold osum
  rw [map_smul, map_sum]
  refine congrArg (fun X : 𝔸' => (((s / M) ^ 2 : ℝ) : ℂ) • X) ?_
  refine Finset.sum_congr rfl fun τ₁ _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun τ₂ _ => ?_
  unfold opair
  split_ifs <;> simp

theorem osum_smul_smul (s : ℝ) (z z' : ℂ) (A B : Fin M → 𝔸) :
    osum s (fun τ => z • A τ) (fun τ => z' • B τ) = (z * z') • osum s A B := by
  unfold osum
  rw [smul_comm (z * z')]
  refine congrArg (fun X : 𝔸 => (((s / M) ^ 2 : ℝ) : ℂ) • X) ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ₁ _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ₂ _ => ?_
  unfold opair
  split_ifs
  · rw [smul_mul_smul_comm]
  · rw [smul_mul_smul_comm, smul_neg, mul_comm]
  · rw [smul_zero]

theorem osum_comm {N : 𝔸} (s : ℝ) {A B : Fin M → 𝔸} (hA : ∀ τ, N * A τ - A τ * N = -A τ)
    (hB : ∀ τ, N * B τ - B τ * N = -B τ) :
    N * osum s A B - osum s A B * N = (-2 : ℂ) • osum s A B := by
  have hp : ∀ {X Y : 𝔸}, N * X - X * N = -X → N * Y - Y * N = -Y →
      N * (X * Y) - X * Y * N = (-2 : ℂ) • (X * Y) := by
    intro X Y h1 h2
    have h3 : N * (X * Y) - X * Y * N = (N * X - X * N) * Y + X * (N * Y - Y * N) := by
      noncomm_ring
    rw [h3, h1, h2, neg_smul, two_smul]
    noncomm_ring
  unfold osum
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm (-2 : ℂ)]
  refine congrArg (fun X : 𝔸 => (((s / M) ^ 2 : ℝ) : ℂ) • X) ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ₁ _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ₂ _ => ?_
  unfold opair
  split_ifs
  · exact hp (hA _) (hB _)
  · rw [mul_neg, neg_mul, neg_sub_neg, smul_neg, ← hp (hB _) (hA _), neg_sub]
  · simp

end Osum

/-! ### The pair operators of the lattice as double sums -/

section Lattice

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]
variable {H : Op (Mode d L C)} {s : ℝ} {M : ℕ} {K : ℝ}

/-- The letter `c_{xiσ}` or `c†_{xiσ}`. -/
def lt (x : Torus d L) (i : C) (σ : Spin) (b : Bool) : PLetter d L C :=
  toLex ((⟨x, i, σ⟩ : Mode d L C), b)

/-- The evolved letter at the time of a slice. -/
noncomputable def lett (H : Op (Mode d L C)) (s : ℝ) (M : ℕ) (x : Torus d L) (i : C) (σ : Spin)
    (b : Bool) (τ : Fin M) : Op (Mode d L C) := evo H (tm s τ) (letterOp (lt x i σ b))

/-- The sum over the sites of the double sums over the slices. -/
noncomputable def psum (S : CellData C) (H : Op (Mode d L C)) (s : ℝ) (M : ℕ) (x : Torus d L)
    (b : Bool) : Op (Mode d L C) :=
  ∑ i : C, ∑ j : C, (S.f i j : ℂ) • osum s (lett H s M x i Spin.up b) (lett H s M x j Spin.down b)

theorem W_Q_eq_psum (S : CellData C) (hM : 0 < M) (hB : LetterBounds H s M K) (x : Torus d L)
    (b : Bool) : (winAlg S hM hB).W ((winAlg S hM hB).Q x b) =
      (((eps x : ℤ) : ℂ) * (if b then -1 else 1)) • psum S H s M x b := by
  rw [W_Q_eq]
  have h1 : ∀ p : Fin M × Fin M × C × C, zz S s M x b p • ordPair (letE H s) (ev1 x b p) (ev2 x b p) =
      (((eps x : ℤ) : ℂ) * (if b then -1 else 1)) • ((S.f p.2.2.1 p.2.2.2 : ℂ) •
        ((((s / M) ^ 2 : ℝ) : ℂ) • opair (lett H s M x p.2.2.1 Spin.up b)
          (lett H s M x p.2.2.2 Spin.down b) p.1 p.2.1)) := by
    intro p
    have h2 : ordPair (letE H s) (ev1 x b p) (ev2 x b p) =
        opair (lett H s M x p.2.2.1 Spin.up b) (lett H s M x p.2.2.2 Spin.down b) p.1 p.2.1 := rfl
    rw [h2]
    simp only [smul_smul]
    congr 1
    unfold zz
    cases b
    · simp
      ring
    · simp
      ring
  rw [Finset.sum_congr rfl fun p _ => h1 p, ← Finset.smul_sum]
  congr 1
  unfold psum osum
  simp only [Fintype.sum_prod_type, Finset.smul_sum]
  rw [Finset.sum_congr rfl fun τ₁ _ => Finset.sum_comm (f := fun (τ₂ : Fin M) (i : C) => _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun τ₁ _ => Finset.sum_comm (f := fun (τ₂ : Fin M) (j : C) => _)]
  rw [Finset.sum_comm]

omit [NeZero d] in
theorem norm_sum_f_le (S : CellData C) {n : Type*} [Fintype n] [DecidableEq n]
    (X : C → C → Matrix n n ℂ) {r : ℝ} (hX : ∀ i j, ‖X i j‖ ≤ r) :
    ‖∑ i : C, ∑ j : C, (S.f i j : ℂ) • X i j‖ ≤ fSum S * r := by
  unfold fSum
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hX i j) (abs_nonneg _)

/-! ### Letters close to their values at time zero -/

theorem letterOp_lt_anticomm (x : Torus d L) (i j : C) (b : Bool) :
    letterOp (lt x j Spin.down b) * letterOp (lt x i Spin.up b) =
      -(letterOp (lt x i Spin.up b) * letterOp (lt x j Spin.down b)) := by
  have h1 := isCar_ann.anti (⟨x, j, Spin.down⟩ : Mode d L C) ⟨x, i, Spin.up⟩
  cases b
  · exact eq_neg_of_add_eq_zero_left h1
  · have h2 := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_zero] at h2
    exact eq_neg_of_add_eq_zero_right h2

/-- The product of two letters without evolution, summed over the sites. -/
noncomputable def pzero (S : CellData C) (x : Torus d L) (b : Bool) : Op (Mode d L C) :=
  ∑ i : C, ∑ j : C, (S.f i j : ℂ) •
    (letterOp (lt x i Spin.up b) * letterOp (lt x j Spin.down b))

omit [NeZero d] in
theorem sum_f_sub (S : CellData C) {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : C → C → Matrix n n ℂ) : ∑ i : C, ∑ j : C, (S.f i j : ℂ) • X i j -
      ∑ i : C, ∑ j : C, (S.f i j : ℂ) • Y i j =
        ∑ i : C, ∑ j : C, (S.f i j : ℂ) • (X i j - Y i j) := by
  simp only [smul_sub, Finset.sum_sub_distrib]

theorem norm_psum_sub_le (S : CellData C) (hs : 0 ≤ s) (hM : 0 < M) (hK : 1 ≤ K)
    (h1 : ∀ (τ : Fin M) (l : PLetter d L C), ‖evo H (tm s τ) (letterOp l)‖ ≤ K)
    (h2 : ∀ (τ : Fin M) (l : PLetter d L C), ‖evo H (tm s τ) (letterOp l) - letterOp l‖ ≤ K * s)
    (x : Torus d L) (b : Bool) :
    ‖psum S H s M x b - ((s ^ 2 : ℝ) : ℂ) • pzero S x b‖ ≤
      fSum S * (s ^ 2 * (2 * K * (K * s)) + s ^ 2 * K ^ 2 / M) := by
  have h3 : ((s ^ 2 : ℝ) : ℂ) • pzero S x b = ∑ i : C, ∑ j : C, (S.f i j : ℂ) •
      ((s ^ 2 : ℝ) : ℂ) • (letterOp (lt x i Spin.up b) * letterOp (lt x j Spin.down b)) := by
    unfold pzero
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm]
  rw [h3, psum, sum_f_sub]
  refine norm_sum_f_le S _ fun i j => ?_
  refine norm_osum_sub_const_le hM (by positivity) (letterOp_lt_anticomm x i j b)
    (fun τ => h1 τ _) ((norm_letterOp_le _).trans hK) (fun τ => h2 τ _) (fun τ => h2 τ _)
    (fun τ => h1 τ _) ((norm_letterOp_le _).trans hK)

theorem norm_psum_sub_psum_le (S : CellData C) (hM : 0 < M) {δ : ℝ}
    (hδ : 0 ≤ δ) (x : Torus d L) {H' : Op (Mode d L C)}
    (h1 : ∀ (τ : Fin M) (l : PLetter d L C), ‖evo H (tm s τ) (letterOp l)‖ ≤ K)
    (h2 : ∀ (τ : Fin M) (l : PLetter d L C), lcell l = x →
      ‖evo H (tm s τ) (letterOp l) - evo H' (tm s τ) (letterOp l)‖ ≤ δ) (b : Bool) :
    ‖psum S H s M x b - psum S H' s M x b‖ ≤ fSum S * (s ^ 2 * (2 * (K + δ) * δ)) := by
  unfold psum
  rw [sum_f_sub]
  refine norm_sum_f_le S _ fun i j => ?_
  have h3 : ∀ (τ : Fin M) (l : PLetter d L C), lcell l = x →
      ‖evo H' (tm s τ) (letterOp l)‖ ≤ K + δ := by
    intro τ l hl
    have h4 : evo H' (tm s τ) (letterOp l) = evo H (tm s τ) (letterOp l) -
        (evo H (tm s τ) (letterOp l) - evo H' (tm s τ) (letterOp l)) := by abel
    rw [h4]
    exact (norm_sub_le _ _).trans (add_le_add (h1 τ l) (h2 τ l hl))
  exact norm_osum_sub_le hM hδ (fun τ => (h1 τ _).trans (by linarith)) (fun τ => h3 τ _ rfl)
    (fun τ => h2 τ _ rfl) (fun τ => h2 τ _ rfl) (fun τ => (h1 τ _).trans (by linarith))
    fun τ => h3 τ _ rfl

theorem eps_smul_pzero (S : CellData C) (x : Torus d L) :
    ((eps x : ℤ) : ℂ) • pzero S x false = ((eps x : ℤ) : ℂ) • pairOp S x := rfl

end Lattice

/-! ### The operator of one cell -/

section Cell

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] {s : ℝ} {M : ℕ}

/-- The evolved annihilation operators of one cell. -/
noncomputable def celt (S : CellData C) (s : ℝ) (M : ℕ) (i : C) (σ : Spin) (τ : Fin M) : CellOp C :=
  evo (cellMatrix S) (tm s τ) (ann ⟨0, i, σ⟩)

/-- The pair operator of one cell for `M` slices. -/
noncomputable def qM (S : CellData C) (s : ℝ) (M : ℕ) : CellOp C :=
  ∑ i : C, ∑ j : C, (S.f i j : ℂ) • osum s (celt S s M i Spin.up) (celt S s M j Spin.down)

theorem cellMap_evo (S : CellData C) (x : Torus d L) (t : ℝ) (O : CellOp C) :
    cellMap S x (evo (cellMatrix S) t O) = evo (cellHam S x) t (cellMap S x O) := by
  unfold evo
  rw [map_mul, map_mul, cellMap_exp, cellMap_exp, map_smul, map_smul, cellHam_eq_cellMap]

theorem evo_smul_right {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (t : ℝ) (z : ℂ)
    (O : Matrix n n ℂ) : evo H t (z • O) = z • evo H t O := evo_smul H t z O

theorem cellMap_qM_even (S : CellData C) {x : Torus d L} (hx : eps x = 1) :
    cellMap S x (qM S s M) = psum S (cellHam S x) s M x false := by
  have h1 : ∀ i σ τ, cellMap S x (celt S s M i σ τ) = lett (cellHam S x) s M x i σ false τ := by
    intro i σ τ
    unfold celt
    rw [cellMap_evo, cellMap_ann_of_even S hx]
    rfl
  unfold qM psum
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have h2 := map_osum (cellMap S x).toAlgHom s (celt S s M i Spin.up) (celt S s M j Spin.down)
  refine h2.trans ?_
  congr 1
  · funext τ
    exact h1 i Spin.up τ
  · funext τ
    exact h1 j Spin.down τ

theorem cellMap_qM_odd (S : CellData C) {x : Torus d L} (hx : eps x ≠ 1) :
    cellMap S x (qM S s M) = -psum S (cellHam S x) s M x true := by
  have h1 : ∀ i σ τ, cellMap S x (celt S s M i σ τ) =
      ((S.kappa i : ℤ) : ℂ) • lett (cellHam S x) s M x i σ true τ := by
    intro i σ τ
    unfold celt
    rw [cellMap_evo, cellMap_ann_of_odd S hx, evo_smul]
    rfl
  unfold qM psum
  simp only [map_sum, map_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : S.kappa i = S.kappa j
  · rw [S.f_eq_zero i j hij]
    simp
  rw [← smul_neg]
  congr 1
  have h2 := map_osum (cellMap S x).toAlgHom s (celt S s M i Spin.up) (celt S s M j Spin.down)
  refine h2.trans ?_
  have h3 : (fun τ => (cellMap S x).toAlgHom (celt S s M i Spin.up τ)) = fun τ =>
      ((S.kappa i : ℤ) : ℂ) • lett (cellHam S x) s M x i Spin.up true τ :=
    funext fun τ => h1 i Spin.up τ
  have h4 : (fun τ => (cellMap S x).toAlgHom (celt S s M j Spin.down τ)) = fun τ =>
      ((S.kappa j : ℤ) : ℂ) • lett (cellHam S x) s M x j Spin.down true τ :=
    funext fun τ => h1 j Spin.down τ
  rw [h3, h4, osum_smul_smul, kappa_mul_of_ne hij, neg_one_smul]

theorem norm_evo_cell_sub_le {R₀ : ℝ} (S : CellData C) (hR : cellNorm S ≤ R₀) {t : ℝ}
    (ht : |t| ≤ 1) (m : Mode 0 1 C) :
    ‖evo (cellMatrix S) t (ann m)‖ ≤ Real.exp (2 * R₀) ∧
      ‖evo (cellMatrix S) t (ann m) - ann m‖ ≤ Real.exp (2 * R₀) * (2 * R₀) * |t| := by
  have hR0 : 0 ≤ R₀ := (norm_nonneg _).trans hR
  have hh : ‖cellMatrix S‖ ≤ R₀ := hR
  have hexp : ∀ r : ℝ, |r| ≤ 1 → ∀ O : CellOp C, ‖evo (cellMatrix S) r O‖ ≤
      Real.exp (2 * R₀) * ‖O‖ := by
    intro r hr O
    refine (norm_evo_le _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul hr hh (norm_nonneg _) zero_le_one
    linarith
  refine ⟨(hexp t ht _).trans (mul_le_of_le_one_right (Real.exp_pos _).le (norm_ann_le m)), ?_⟩
  have hder : ∀ r ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt
      (fun r : ℝ => evo (cellMatrix S) r (ann m)) (evo (cellMatrix S) r
        (cellMatrix S * ann m - ann m * cellMatrix S)) (Set.Icc (-1 : ℝ) 1) r :=
    fun r _ => (hasDerivAt_evo _ _ r).hasDerivWithinAt
  have hbound : ∀ r ∈ Set.Icc (-1 : ℝ) 1, ‖evo (cellMatrix S) r
        (cellMatrix S * ann m - ann m * cellMatrix S)‖ ≤ Real.exp (2 * R₀) * (2 * R₀) := by
    intro r hr
    refine (hexp r (abs_le.2 hr) _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    refine (norm_sub_le _ _).trans ?_
    have h1 := (norm_mul_le (cellMatrix S) (ann m)).trans
      (mul_le_mul hh (norm_ann_le m) (norm_nonneg _) hR0)
    have h2 := (norm_mul_le (ann m) (cellMatrix S)).trans
      (mul_le_mul (norm_ann_le m) hh (norm_nonneg _) zero_le_one)
    linarith
  have key := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by simp) (abs_le.1 ht)
  simpa only [evo_zero, sub_zero, Real.norm_eq_abs] using key

theorem norm_qM_sub_le {R₀ K : ℝ} (S : CellData C) (hR : cellNorm S ≤ R₀) (hM : 0 < M)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hK1 : 1 ≤ K) (hK2 : Real.exp (2 * R₀) ≤ K)
    (hK3 : Real.exp (2 * R₀) * (2 * R₀) ≤ K) :
    ‖qM S s M - ((s ^ 2 : ℝ) : ℂ) • cellPair S‖ ≤
      fSum S * (s ^ 2 * (2 * K * (K * s)) + s ^ 2 * K ^ 2 / M) := by
  have h3 : ((s ^ 2 : ℝ) : ℂ) • cellPair S = ∑ i : C, ∑ j : C, (S.f i j : ℂ) •
      ((s ^ 2 : ℝ) : ℂ) • (ann (⟨0, i, Spin.up⟩ : Mode 0 1 C) * ann ⟨0, j, Spin.down⟩) := by
    unfold cellPair
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm]
  have ht : ∀ τ : Fin M, |tm s τ| ≤ 1 := fun τ => (abs_tm_le hs τ).trans hs1
  have hb1 : ∀ i σ τ, ‖celt S s M i σ τ‖ ≤ K := fun i σ τ =>
    (norm_evo_cell_sub_le S hR (ht τ) _).1.trans hK2
  have hb2 : ∀ i σ τ, ‖celt S s M i σ τ - ann ⟨0, i, σ⟩‖ ≤ K * s := fun i σ τ =>
    (norm_evo_cell_sub_le S hR (ht τ) _).2.trans
      (mul_le_mul hK3 (abs_tm_le hs τ) (abs_nonneg _) (by linarith))
  rw [h3, qM, sum_f_sub]
  refine norm_sum_f_le S _ fun i j => ?_
  exact norm_osum_sub_const_le hM (by positivity)
    (eq_neg_of_add_eq_zero_left (isCar_ann.anti _ _))
    (hb1 j Spin.down) ((norm_ann_le _).trans hK1) (hb2 i Spin.up) (hb2 j Spin.down)
    (hb1 i Spin.up) ((norm_ann_le _).trans hK1)

end Cell

end MeissnerFlux.Src
