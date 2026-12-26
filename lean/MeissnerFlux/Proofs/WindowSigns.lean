-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.WindowSlices

/-!
# Signs of sets of events, and products of graded operators of the two halves
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux.Win

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Signs -/

section Signs

variable {E : Type*} [LinearOrder E]

theorem star_jwSign' (m : E) (ω : Finset E) : starRingEnd ℂ (jwSign m ω) = jwSign m ω := by
  simp [jwSign]

theorem jwSign_sq (m : E) (ω : Finset E) : jwSign m ω * jwSign m ω = 1 := by
  rw [jwSign, ← mul_pow]
  norm_num

theorem jwSign_union (m : E) {u ω : Finset E} (h : Disjoint u ω) :
    jwSign m (u ∪ ω) = jwSign m u * jwSign m ω := by
  unfold jwSign
  rw [Finset.filter_union, Finset.card_union_of_disjoint, pow_add]
  exact Finset.disjoint_filter_filter h

theorem jwSign_insert' (m : E) {m' : E} {ω : Finset E} (h : m' ∉ ω) :
    jwSign m (insert m' ω) = jwSign m ω * if m' < m then -1 else 1 := by
  unfold jwSign
  rw [Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp [h]), pow_succ]
  · rw [mul_one]

/-- The sign that brings the events of `u` to their places among those of `ω`. -/
noncomputable def crossSign (u ω : Finset E) : ℂ := ∏ m ∈ u, jwSign m ω

theorem star_crossSign (u ω : Finset E) :
    starRingEnd ℂ (crossSign u ω) = crossSign u ω := by
  unfold crossSign
  rw [map_prod]
  exact Finset.prod_congr rfl fun m _ => star_jwSign' m ω

theorem crossSign_insert_left {m : E} {u : Finset E} (h : m ∉ u) (ω : Finset E) :
    crossSign (insert m u) ω = jwSign m ω * crossSign u ω := by
  unfold crossSign
  rw [Finset.prod_insert h]

theorem crossSign_insert_right {m : E} {u ω : Finset E} (h : m ∉ ω) (h' : m ∉ u) :
    crossSign u (insert m ω) = crossSign u ω * ((-1) ^ u.card * jwSign m u) := by
  unfold crossSign
  rw [Finset.prod_congr rfl fun m' _ => jwSign_insert' m' h, Finset.prod_mul_distrib]
  congr 1
  induction u using Finset.induction_on with
  | empty => simp [jwSign]
  | insert a u ha ih =>
    have h1 : m ≠ a := fun e => h' (by simp [e])
    have h2 : m ∉ u := fun e => h' (by simp [e])
    rw [Finset.prod_insert ha, ih h2, Finset.card_insert_of_notMem ha, jwSign_insert' m ha]
    rcases lt_or_gt_of_ne h1 with hlt | hlt
    · rw [ite_eq_left hlt, ite_eq_right hlt.not_gt, pow_succ]
      ring
    · rw [ite_eq_right hlt.not_gt, ite_eq_left hlt, pow_succ]
      ring

variable [Fintype E] {N : Type*} [Fintype N] [LinearOrder N]

theorem norm_crossSign (u ω : Finset E) : ‖crossSign u ω‖ = 1 := by
  unfold crossSign
  rw [norm_prod]
  exact Finset.prod_eq_one fun m _ => norm_jwSign m ω

/-- The insertion of all events of `u`. -/
noncomputable def shift (u : Finset E) (v : Finset E → Op N) (ω : Finset E) : Op N :=
  if Disjoint u ω then crossSign u ω • v (u ∪ ω) else 0

theorem shift_empty (v : Finset E → Op N) : shift ∅ v = v := by
  funext ω
  simp [shift, crossSign]

theorem shift_ann (u : Finset E) (m : E) (v : Finset E → Op N) (ω : Finset E) :
    shift u (act (ann m) v) ω = if m ∈ u then 0 else jwSign m u • shift (insert m u) v ω := by
  unfold shift
  rw [act_ann]
  by_cases hu : m ∈ u
  · simp [hu]
  rw [ite_eq_right hu]
  by_cases hd : Disjoint u ω
  · rw [ite_eq_left hd]
    by_cases hω : m ∈ ω
    · rw [ite_eq_left (Finset.mem_union_right _ hω), ite_eq_right, smul_zero, smul_zero]
      intro h
      exact Finset.disjoint_left.1 h (Finset.mem_insert_self m u) hω
    · rw [ite_eq_right (by simp [hu, hω]), ite_eq_left (Finset.disjoint_insert_left.2 ⟨hω, hd⟩),
        crossSign_insert_left hu, jwSign_union m hd, Finset.insert_union, smul_smul, smul_smul]
      congr 1
      ring
  · rw [ite_eq_right hd, ite_eq_right, smul_zero]
    exact fun h => hd (Finset.disjoint_insert_left.1 h).2

theorem norm_shift_le (u : Finset E) (v : Finset E → Op N) (ω : Finset E) {K : ℝ} (hK : 0 ≤ K)
    (hv : ∀ ω, ‖v ω‖ ≤ K) : ‖shift u v ω‖ ≤ K := by
  unfold shift
  split_ifs
  · rw [norm_smul, norm_crossSign, one_mul]
    exact hv _
  · simpa using hK

end Signs

/-! ### Counting -/

section Below

variable {M : ℕ}

/-- The number of pairs of events, the first in a later slice than the second. -/
def below (p q : Fin M → ℕ) : ℕ := ∑ τ, ∑ τ', if τ' < τ then p τ * q τ' else 0

theorem below_succ (p q : Fin (M + 1) → ℕ) :
    below p q = q 0 * ∑ τ : Fin M, p τ.succ + below (fun τ => p τ.succ) fun τ => q τ.succ := by
  unfold below
  simp only [Fin.sum_univ_succ, Fin.not_lt_zero, ite_false, Finset.sum_const_zero, zero_add,
    Fin.succ_pos, ite_true, Fin.succ_lt_succ_iff, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem below_add_left (p p' q : Fin M → ℕ) :
    below (fun τ => p τ + p' τ) q = below p q + below p' q := by
  unfold below
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  split_ifs <;> ring

theorem below_add_right (p q q' : Fin M → ℕ) :
    below p (fun τ => q τ + q' τ) = below p q + below p q' := by
  unfold below
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  split_ifs <;> ring

theorem below_add_below (p q : Fin M → ℕ) (h : ∀ τ, p τ * q τ = 0) :
    below p q + below q p = (∑ τ, p τ) * ∑ τ, q τ := by
  unfold below
  rw [Finset.sum_comm (f := fun τ τ' => if τ' < τ then q τ * p τ' else 0), Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  rcases lt_trichotomy τ τ' with h1 | h1 | h1
  · rw [ite_eq_right h1.not_gt, ite_eq_left h1, zero_add, mul_comm]
  · subst h1
    simp [h]
  · rw [ite_eq_left h1, ite_eq_right h1.not_gt, add_zero]

theorem below_self (p : Fin M → ℕ) (h : ∀ τ, p τ ≤ 1) :
    below p p = (∑ τ, p τ).choose 2 := by
  induction M with
  | zero => simp [below]
  | succ M ih =>
    rw [below_succ, ih _ fun τ => h _, Fin.sum_univ_succ, choose_two_add]
    have : (p 0).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by have := h 0; omega)
    rw [this]
    ring

variable {Λ : Type*} [Fintype Λ] [LinearOrder Λ]

theorem jwSign_event (V : Finset (Event M Λ)) (τ : Fin M) (l : Λ) (h : fib V τ = ∅) :
    jwSign (toLex (τ, l) : Event M Λ) V =
      (-1) ^ ∑ τ' : Fin M, if τ' < τ then (fib V τ').card else 0 := by
  unfold jwSign
  congr 1
  rw [Finset.card_filter, sum_event]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  by_cases h1 : τ' < τ
  · rw [ite_eq_left h1, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [ite_eq_left]
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h1)
  · rw [ite_eq_right h1]
    refine Finset.sum_eq_zero fun l' hl' => ?_
    rw [ite_eq_right]
    intro h2
    rcases Prod.Lex.toLex_lt_toLex.1 h2 with h3 | ⟨h3, -⟩
    · exact h1 h3
    · have h4 : τ' = τ := h3
      rw [h4, h] at hl'
      simp at hl'

theorem crossSign_event (U V : Finset (Event M Λ))
    (h : ∀ τ, (fib U τ).card * (fib V τ).card = 0) :
    crossSign U V = (-1) ^ below (fun τ => (fib U τ).card) fun τ => (fib V τ).card := by
  unfold crossSign below
  rw [prod_event, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rcases Nat.mul_eq_zero.1 (h τ) with h1 | h1
  · have e := Finset.card_eq_zero.1 h1
    simp [e]
  · rw [Finset.prod_congr rfl fun l _ => jwSign_event V τ l (Finset.card_eq_zero.1 h1),
      Finset.prod_const, ← pow_mul, mul_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun τ' _ => ?_
    split_ifs <;> simp

end Below

/-! ### Graded operators -/

section Graded

variable {N : Type*} [Fintype N] [LinearOrder N]

theorem _root_.MeissnerFlux.IsGraded.smul {k : ℕ} (z : ℂ) {X : Op N} (hX : IsGraded k X) : IsGraded k (z • X) := by
  unfold IsGraded at *
  rw [Matrix.mul_smul, Matrix.smul_mul, hX, smul_comm]

theorem _root_.MeissnerFlux.IsGraded.add {k : ℕ} {X Y : Op N} (hX : IsGraded k X) (hY : IsGraded k Y) :
    IsGraded k (X + Y) := by
  unfold IsGraded at *
  rw [Matrix.mul_add, Matrix.add_mul, hX, hY, smul_add]

theorem isGraded_zero (k : ℕ) : IsGraded k (0 : Op N) := by simp [IsGraded]

theorem _root_.MeissnerFlux.IsGraded.congr {k k' : ℕ} (h : (-1 : ℂ) ^ k = (-1) ^ k') {X : Op N}
    (hX : IsGraded k X) : IsGraded k' X := by
  unfold IsGraded at *
  rw [hX, h]

theorem isGraded_ofFn_prod {M : ℕ} (p : Fin M → ℕ) (X : Fin M → Op N)
    (hX : ∀ τ, IsGraded (p τ) (X τ)) : IsGraded (∑ τ, p τ) (List.ofFn X).prod := by
  induction M with
  | zero => simpa using isEvenOp_one.isGraded
  | succ M ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact (hX 0).mul (ih _ _ fun τ => hX _)

theorem ofFn_prod_mem {M : ℕ} {S : Set N} (X : Fin M → Op N) (hX : ∀ τ, X τ ∈ modeAlg S) :
    (List.ofFn X).prod ∈ modeAlg S := by
  refine Subalgebra.list_prod_mem _ fun Y hY => ?_
  obtain ⟨τ, rfl⟩ := List.mem_ofFn.1 hY
  exact hX τ

theorem ofFn_smul_prod {M : ℕ} (z : Fin M → ℂ) (X : Fin M → Op N) :
    (List.ofFn fun τ => z τ • X τ).prod = (∏ τ, z τ) • (List.ofFn X).prod := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.prod_univ_succ,
      ih (fun τ => z τ.succ) fun τ => X τ.succ, smul_mul_smul_comm]

theorem ofFn_sum_prod {M : ℕ} {α : Type*} [Fintype α] (F : Fin M → α → Op N) :
    (List.ofFn fun τ => ∑ u, F τ u).prod =
      ∑ f : Fin M → α, (List.ofFn fun τ => F τ (f τ)).prod := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.ofFn_succ, List.prod_cons, ih fun τ => F τ.succ, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ : Fin (M + 1) => α).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [List.ofFn_succ, List.prod_cons]
    simp [Fin.consEquiv]

variable {S : Set N} {W : Op N}

theorem ofFn_mul_mirror (hW : Wᴴ * W = 1) (hmap : ∀ A ∈ modeAlg S, mirror W A ∈ modeAlg Sᶜ)
    (hpar : mirror W (parity N) = parity N) {M : ℕ} (a b : Fin M → Op N) (p q : Fin M → ℕ)
    (ha : ∀ τ, a τ ∈ modeAlg S) (hb : ∀ τ, b τ ∈ modeAlg S) (hap : ∀ τ, IsGraded (p τ) (a τ))
    (hbq : ∀ τ, IsGraded (q τ) (b τ)) :
    (List.ofFn fun τ => a τ * mirror W (b τ)).prod =
      ((-1 : ℂ) ^ below p q) • ((List.ofFn a).prod * mirror W (List.ofFn b).prod) := by
  induction M with
  | zero => simp [below, Mir.one hW]
  | succ M ih =>
    rw [List.ofFn_succ, List.prod_cons, ih _ _ (fun τ => p τ.succ) (fun τ => q τ.succ)
      (fun τ => ha _) (fun τ => hb _) (fun τ => hap _) fun τ => hbq _, List.ofFn_succ,
      List.prod_cons, List.ofFn_succ, List.prod_cons, below_succ, Mir.mul hW]
    set A := (List.ofFn fun τ : Fin M => a τ.succ).prod with hA
    set B := (List.ofFn fun τ : Fin M => b τ.succ).prod
    have hswap := mul_comm_of_isGraded (ofFn_prod_mem _ fun τ : Fin M => ha τ.succ)
      (hmap _ (hb 0)) (isGraded_ofFn_prod (fun τ : Fin M => p τ.succ) _ fun τ => hap _)
      ((hbq 0).mirror hW hpar)
    rw [← hA] at hswap
    calc a 0 * mirror W (b 0) * (((-1 : ℂ) ^ below (fun τ : Fin M => p τ.succ)
          fun τ => q τ.succ) • (A * mirror W B))
        = ((-1 : ℂ) ^ below (fun τ : Fin M => p τ.succ) fun τ => q τ.succ) •
          (a 0 * (mirror W (b 0) * A) * mirror W B) := by
          rw [Matrix.mul_smul]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hswap, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_add,
            mul_comm ((-1 : ℂ) ^ (q 0 * _))]
          simp only [Matrix.mul_assoc]

end Graded

end MeissnerFlux.Win
