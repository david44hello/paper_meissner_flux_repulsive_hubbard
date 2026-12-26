-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SourcesSym
public import MeissnerFlux.Proofs.SourcesModel
public import MeissnerFlux.Proofs.SourcesAlg

/-!
# The window operators of the model (Sections 3.3 and 12.2)

The operators `windowOp` of the definitions as operators `win` with evolved letters, the pairs of a
window as an instance of `WinAlg`, and the partition function with sources in this form.
-/

@[expose] public section

namespace MeissnerFlux.Src

open scoped Matrix Matrix.Norms.L2Operator

/-! ### The slices as times -/

section Times

/-- The time of the slice `τ`, between `-s/2` and `s/2`. -/
noncomputable def tm (s : ℝ) {M : ℕ} (τ : Fin M) : ℝ := s / (2 * M) * (M - 1 - 2 * (τ : ℕ))

theorem tm_rev (s : ℝ) {M : ℕ} (τ : Fin M) : tm s (Fin.rev τ) = -tm s τ := by
  unfold tm
  have h : ((Fin.rev τ : Fin M) : ℕ) = M - (τ + 1) := Fin.val_rev τ
  rw [h, Nat.cast_sub τ.2]
  push_cast
  ring

theorem abs_tm_le {s : ℝ} (hs : 0 ≤ s) {M : ℕ} (τ : Fin M) : |tm s τ| ≤ s := by
  have hM : (0 : ℝ) < M := by exact_mod_cast τ.pos
  have hτ : ((τ : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast τ.2
  have hτ0 : (0 : ℝ) ≤ (τ : ℕ) := Nat.cast_nonneg _
  have h1 : |(M : ℝ) - 1 - 2 * (τ : ℕ)| ≤ M := abs_le.2 ⟨by linarith, by linarith⟩
  unfold tm
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc s / (2 * M) * |(M : ℝ) - 1 - 2 * (τ : ℕ)| ≤ s / (2 * M) * M := by gcongr
    _ = s / 2 := by field_simp
    _ ≤ s := by linarith

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem evo_eq (H : Matrix n n ℂ) (t : ℝ) (O : Matrix n n ℂ) :
    evo H t O = NormedSpace.exp (((t : ℝ) : ℂ) • H) * O * NormedSpace.exp (((-t : ℝ) : ℂ) • H) := by
  unfold evo
  push_cast
  rfl

theorem exp_real_mul (H : Matrix n n ℂ) (a b : ℝ) :
    NormedSpace.exp (((a : ℝ) : ℂ) • H) * NormedSpace.exp (((b : ℝ) : ℂ) • H) =
      NormedSpace.exp (((a + b : ℝ) : ℂ) • H) := by
  rw [exp_smul_mul_exp_smul]
  push_cast
  rfl

theorem ofFn_window (H : Matrix n n ℂ) (u m : ℝ) (k : ℕ) (X : Fin k → Matrix n n ℂ) :
    (List.ofFn fun τ : Fin k => NormedSpace.exp (((-u : ℝ) : ℂ) • H) * X τ *
      NormedSpace.exp (((-u : ℝ) : ℂ) • H)).prod =
      NormedSpace.exp (((-(u * m) : ℝ) : ℂ) • H) *
        (List.ofFn fun τ : Fin k => evo H (u * (m - 1 - 2 * (τ : ℕ))) (X τ)).prod *
          NormedSpace.exp (((-(u * (2 * k - m)) : ℝ) : ℂ) • H) := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, mul_one]
    rw [exp_real_mul]
    simp
  | succ k ih =>
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton, List.ofFn_succ_last,
      List.prod_append, List.prod_singleton, ih fun τ => X τ.castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 : NormedSpace.exp (((-(u * (2 * k - m)) : ℝ) : ℂ) • H) *
        (NormedSpace.exp (((-u : ℝ) : ℂ) • H) * X (Fin.last k) *
          NormedSpace.exp (((-u : ℝ) : ℂ) • H)) =
        evo H (u * (m - 1 - 2 * k)) (X (Fin.last k)) *
          NormedSpace.exp (((-(u * (2 * ((k + 1 : ℕ) : ℝ) - m)) : ℝ) : ℂ) • H) := by
      rw [evo_eq, mul_assoc (_ * X (Fin.last k)), exp_real_mul, ← mul_assoc, ← mul_assoc,
        exp_real_mul]
      congr 4
      · congr 2
        ring
      · push_cast
        ring
    simp only [mul_assoc] at h1 ⊢
    rw [h1]

theorem evo_one (H : Matrix n n ℂ) (t : ℝ) : evo H t 1 = 1 := by
  unfold evo
  rw [mul_one, exp_smul_mul_exp_neg]

theorem evo_zero_right (H : Matrix n n ℂ) (t : ℝ) : evo H t 0 = 0 := by simp [evo]

theorem evo_conjTranspose {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) (O : Matrix n n ℂ) :
    (evo H t O)ᴴ = evo H (-t) Oᴴ := by
  have h1 : ∀ r : ℝ, (NormedSpace.exp (((r : ℝ) : ℂ) • H))ᴴ =
      NormedSpace.exp (((r : ℝ) : ℂ) • H) := fun r => by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
    congr 2
    exact Complex.conj_ofReal r
  rw [evo_eq, evo_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h1, h1, neg_neg,
    mul_assoc]

end Times

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- The letter of an event at the time of its slice. -/
noncomputable def letE (H : Op (Mode d L C)) (s : ℝ) {M : ℕ} (e : Event M (PLetter d L C)) :
    Op (Mode d L C) := evo H (tm s (slice e)) (letterOp (ofLex e).2)

/-- `e^{-(s/2) H}`. -/
noncomputable def halfW (H : Op (Mode d L C)) (s : ℝ) : Op (Mode d L C) :=
  NormedSpace.exp (((-(s / 2) : ℝ) : ℂ) • H)

omit [NeZero d] in
theorem windowOp_eq (H : Op (Mode d L C)) (s : ℝ) {M : ℕ} (hM : 0 < M)
    (D : Op (Event M (PLetter d L C))) :
    windowOp (halfSlice H s M) 1 letterOp M D = halfW H s * win (letE H s) D * halfW H s := by
  have hvec : ∀ ω, windowVec (halfSlice H s M) 1 letterOp M ω =
      halfW H s * vec (letE H s) ω * halfW H s := by
    intro ω
    set cc : Event M (PLetter d L C) → Op (Mode d L C) := fun e => letterOp (ofLex e).2 with hcc
    have h1 : ∀ τ, sliceOp (halfSlice H s M) 1 letterOp ω τ =
        NormedSpace.exp (((-(s / (2 * M)) : ℝ) : ℂ) • H) * slot cc ω τ *
          NormedSpace.exp (((-(s / (2 * M)) : ℝ) : ℂ) • H) := by
      intro τ
      unfold sliceOp slot fib halfSlice
      split_ifs
      · rfl
      · rfl
      · simp
    have h2 : ∀ τ : Fin M, evo H (s / (2 * M) * (M - 1 - 2 * (τ : ℕ))) (slot cc ω τ) =
        slot (letE H s) ω τ := by
      intro τ
      rcases fib_cases ω τ with h | ⟨l, h⟩ | h
      · rw [slot_empty _ h, slot_empty _ h, evo_one]
      · rw [slot_singleton _ h, slot_singleton _ h]
        rfl
      · rw [slot_two _ h, slot_two _ h, evo_zero_right]
    unfold windowVec
    simp only [h1]
    rw [ofFn_window H (s / (2 * M)) M M]
    simp only [h2]
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    have e1 : s / (2 * M) * M = s / 2 := by field_simp
    have e2 : s / (2 * M) * (2 * M - M) = s / 2 := by
      field_simp
      ring
    rw [e1, e2]
    rfl
  unfold windowOp win act
  simp only [hvec, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-! ### The pairs -/

/-- The two events of a pair. -/
def ev1 {M : ℕ} (x : Torus d L) (b : Bool) (p : Fin M × Fin M × C × C) :
    Event M (PLetter d L C) := toLex (p.2.1, toLex ((⟨x, p.2.2.2, Spin.down⟩ : Mode d L C), b))

/-- The second event of a pair. -/
def ev2 {M : ℕ} (x : Torus d L) (b : Bool) (p : Fin M × Fin M × C × C) :
    Event M (PLetter d L C) := toLex (p.1, toLex ((⟨x, p.2.2.1, Spin.up⟩ : Mode d L C), b))

/-- The coefficient of a pair. -/
noncomputable def zz (S : CellData C) (s : ℝ) (M : ℕ) (x : Torus d L) (b : Bool)
    (p : Fin M × Fin M × C × C) : ℂ :=
  ((((s / M) ^ 2 * (eps x : ℤ) * (if b then -1 else 1) : ℝ)) : ℂ) * (S.f p.2.2.1 p.2.2.2 : ℂ)

omit [NeZero d] in
theorem pairSource_eq (S : CellData C) (s : ℝ) (M : ℕ) (x : Torus d L) (b : Bool) :
    pairSource S s M x b = ∑ p, zz S s M x b p • (ann (ev1 x b p) * ann (ev2 x b p)) := by
  unfold pairSource pairEvent zz
  simp only [Fintype.sum_prod_type, Finset.smul_sum, smul_smul]
  rfl

omit [NeZero d] [NeZero L] in
theorem norm_zz (S : CellData C) (s : ℝ) (M : ℕ) (x : Torus d L) (b : Bool)
    (p : Fin M × Fin M × C × C) : ‖zz S s M x b p‖ = (s / M) ^ 2 * |S.f p.2.2.1 p.2.2.2| := by
  unfold zz
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_mul, abs_of_nonneg (sq_nonneg (s / M))]
  have h1 : |(((eps x : ℤˣ) : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (eps x) with h | h <;> simp [h]
  have h2 : |(if b then -1 else 1 : ℝ)| = 1 := by cases b <;> simp
  rw [h1, h2, mul_one, mul_one]

/-- The weight for the exchange of a pair at `x` with an event at `y`. -/
noncomputable def wt (M : ℕ) (x y : Torus d L) : ℝ := Real.exp (-(tdist x y : ℝ)) + 1 / M

omit [NeZero d] [NeZero L] in
theorem wt_nonneg (M : ℕ) (x y : Torus d L) : 0 ≤ wt M x y := by
  unfold wt
  positivity

/-- The bounds for the letters in one window. -/
structure LetterBounds (H : Op (Mode d L C)) (s : ℝ) (M : ℕ) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  norm_le : ∀ e : Event M (PLetter d L C), ‖letE H s e‖ ≤ K
  anti_le : ∀ e e' : Event M (PLetter d L C), ‖letE H s e * letE H s e' +
    letE H s e' * letE H s e‖ ≤ K * Real.exp (-(tdist (lcell (ofLex e).2) (lcell (ofLex e').2) : ℝ))

/-- The letters divided by `K`. -/
noncomputable def nrm (H : Op (Mode d L C)) (s K : ℝ) {M : ℕ} (e : Event M (PLetter d L C)) :
    Op (Mode d L C) := (K : ℂ)⁻¹ • letE H s e

section Alg

variable {H : Op (Mode d L C)} {s : ℝ} {M : ℕ} {K : ℝ}

omit [NeZero d] in
theorem norm_nrm_le (hB : LetterBounds H s M K) (e : Event M (PLetter d L C)) :
    ‖nrm H s K e‖ ≤ 1 := by
  have hK : 0 < K := zero_lt_one.trans_le hB.one_le
  unfold nrm
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hK.le]
  exact (inv_mul_le_one₀ hK).2 (hB.norm_le e)

omit [NeZero d] in
theorem anti_nrm_le (hB : LetterBounds H s M K) (e e' : Event M (PLetter d L C)) :
    anti (nrm H s K) e e' ≤
      Real.exp (-(tdist (lcell (ofLex e).2) (lcell (ofLex e').2) : ℝ)) := by
  have hK : 0 < K := zero_lt_one.trans_le hB.one_le
  unfold anti nrm
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, norm_smul, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hK.le]
  have h1 := hB.anti_le e e'
  set E := Real.exp (-(tdist (lcell (ofLex e).2) (lcell (ofLex e').2) : ℝ))
  have hE : 0 < E := Real.exp_pos _
  calc _ ≤ K⁻¹ * K⁻¹ * (K * E) := by gcongr
    _ = K⁻¹ * E := by field_simp
    _ ≤ 1 * E := by
        gcongr
        exact inv_le_one_of_one_le₀ hB.one_le
    _ = E := one_mul E

/-- The size of the symbols of the pairs. -/
noncomputable def cW (S : CellData C) (s K : ℝ) : ℝ := 2 * K ^ 2 * fSum S * s ^ 2

theorem cW_nonneg (S : CellData C) (s K : ℝ) : 0 ≤ cW S s K := by
  have := fSum_nonneg S
  unfold cW
  positivity

theorem sum_f (S : CellData C) (hM : 0 < M) (r : ℝ) (g : Fin M → Fin M → ℝ)
    (hg : ∑ τ₁, ∑ τ₂, g τ₁ τ₂ = r) :
    ∑ p : Fin M × Fin M × C × C, (s / M) ^ 2 * |S.f p.2.2.1 p.2.2.2| * g p.1 p.2.1 =
      (s / M) ^ 2 * fSum S * r := by
  rw [← hg]
  simp only [Fintype.sum_prod_type]
  unfold fSum
  simp only [Finset.mul_sum, Finset.sum_mul]

omit [NeZero d] in
theorem cost_le (S : CellData C) (hM : 0 < M) (hB : LetterBounds H s M K) (x : Torus d L)
    (b : Bool) (e : Event M (PLetter d L C)) :
    ∑ p, ‖(K : ℂ) ^ 2 * zz S s M x b p‖ * pairCost (nrm H s K) (ev1 x b p) (ev2 x b p) e ≤
      cW S s K * wt M x (lcell (ofLex e).2) := by
  have hK : 0 < K := zero_lt_one.trans_le hB.one_le
  set E := Real.exp (-(tdist x (lcell (ofLex e).2) : ℝ)) with hE
  have hterm : ∀ p : Fin M × Fin M × C × C,
      ‖(K : ℂ) ^ 2 * zz S s M x b p‖ * pairCost (nrm H s K) (ev1 x b p) (ev2 x b p) e ≤
        K ^ 2 * ((s / M) ^ 2 * |S.f p.2.2.1 p.2.2.2| *
          (2 * E + (if slice e = p.2.1 then 1 else 0) + if slice e = p.1 then 1 else 0)) := by
    intro p
    rw [norm_mul, norm_zz, norm_pow, Complex.norm_real, Real.norm_of_nonneg hK.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : anti (nrm H s K) (ev1 x b p) e ≤ E := anti_nrm_le hB (ev1 x b p) e
    have h2 : anti (nrm H s K) (ev2 x b p) e ≤ E := anti_nrm_le hB (ev2 x b p) e
    have h3 : pairCost (nrm H s K) (ev1 x b p) (ev2 x b p) e =
        anti (nrm H s K) (ev1 x b p) e + anti (nrm H s K) (ev2 x b p) e +
          (if slice e = p.2.1 then 1 else 0) + if slice e = p.1 then 1 else 0 := rfl
    rw [h3]
    gcongr
    linarith
  refine (Finset.sum_le_sum fun p _ => hterm p).trans (le_of_eq ?_)
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  rw [← Finset.mul_sum, sum_f S hM (M * M * (2 * E) + 2 * M) fun τ₁ τ₂ =>
    2 * E + (if slice e = τ₂ then 1 else 0) + if slice e = τ₁ then 1 else 0]
  · unfold cW wt
    rw [← hE]
    field_simp
  · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite, mul_one, mul_zero]
    ring

theorem cnt_smul {Λ : Type*} [Fintype Λ] [LinearOrder Λ] (r : ℝ) (g : Event M Λ → ℝ) :
    cnt (fun e => r * g e) = (r : ℂ) • cnt g := by
  unfold cnt
  rw [← Matrix.diagonal_smul]
  congr 1
  funext ω
  rw [← Finset.mul_sum]
  simp

/-- **The window of the model** as an instance of the abstract window. -/
noncomputable def winAlg (S : CellData C) (hM : 0 < M) (hB : LetterBounds H s M K) :
    WinAlg (Sym M (PLetter d L C)) (Op (Mode d L C)) (Torus d L) (cW S s K) (wt M) where
  W := (winL (nrm H s K)).comp toSym.symm.toLinearMap
  W_one := by
    change win (nrm H s K) (1 : Op (Event M (PLetter d L C))) = 1
    exact win_one _
  norm_W D := by
    change ‖win (nrm H s K) (toSym.symm D)‖ ≤ ‖D‖
    have h := norm_win_sym_le (norm_nrm_le hB) (toSym.symm D)
    rwa [AlgEquiv.apply_symm_apply] at h
  Q x b := toSym (((K : ℂ) ^ 2) • pairSource S s M x b)
  norm_Q x b := by
    have hK : 0 < K := zero_lt_one.trans_le hB.one_le
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    rw [map_smul, pairSource_eq, map_sum, norm_smul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hK.le]
    have h1 : ‖∑ p, toSym (zz S s M x b p • (ann (ev1 x b p) * ann (ev2 x b p)))‖ ≤
        ∑ p : Fin M × Fin M × C × C, (s / M) ^ 2 * |S.f p.2.2.1 p.2.2.2| * 1 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [map_smul, norm_smul, norm_zz]
      exact mul_le_mul_of_nonneg_left (sym_norm_pair_le _ _) (by positivity)
    rw [sum_f S hM (M * M) (fun _ _ => 1) (by simp)] at h1
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have hF := fSum_nonneg S
    have h2 : (s / M) ^ 2 * fSum S * (M * M) = fSum S * s ^ 2 := by field_simp
    rw [h2]
    unfold cW
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg K) hF) (sq_nonneg s)]
  comm_Q x b y b' := by
    have h : Commute (pairSource S s M x b) (pairSource S s M y b') := by
      rw [pairSource_eq, pairSource_eq]
      refine Commute.sum_left _ _ _ fun p _ => Commute.sum_right _ _ _ fun p' _ => ?_
      exact ((commute_pair _ _ _ _).smul_left _).smul_right _
    exact ((h.smul_left _).smul_right _).map toSym
  N x := toSym (cnt fun e => wt M x (lcell (ofLex e).2))
  comm_N x y b := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_smul]
    congr 1
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_comm]
    congr 1
    rw [pairSource_eq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_comm]
    congr 1
    exact pair_mul_cnt _ _ _ rfl rfl
  exch x b D := by
    change ‖win (nrm H s K) (toSym.symm (D * toSym (((K : ℂ) ^ 2) • pairSource S s M x b))) -
      win (nrm H s K) (toSym.symm (toSym (((K : ℂ) ^ 2) • pairSource S s M x b))) *
        win (nrm H s K) (toSym.symm D)‖ ≤ _
    rw [map_mul, AlgEquiv.symm_apply_apply]
    have h1 : ((K : ℂ) ^ 2) • pairSource S s M x b =
        ∑ p, ((K : ℂ) ^ 2 * zz S s M x b p) • (ann (ev1 x b p) * ann (ev2 x b p)) := by
      rw [pairSource_eq, Finset.smul_sum]
      simp only [smul_smul]
    rw [h1]
    refine (norm_win_mul_sum_sub_le (norm_nrm_le hB) Finset.univ _ _ _
      (g := fun e => cW S s K * wt M x (lcell (ofLex e).2))
      (fun e => mul_nonneg (cW_nonneg S s K) (wt_nonneg M _ _)) (cost_le S hM hB x b)
      (toSym.symm D)).trans (le_of_eq ?_)
    rw [cnt_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, map_smul, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (cW_nonneg S s K), map_sub, map_mul, map_mul,
      AlgEquiv.apply_symm_apply]

end Alg

end MeissnerFlux.Src
