-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Window

/-!
# Time-ordered products in one window (Lemma 3.4 (b), (c) of the paper)

A window with `M` slices and letters `a e` of norm at most `1` for the events `e`. The product
`vec a ω` of the letters of the events in `ω` in the order of the slices is zero if two events are
in the same slice. The operator `win a D` belongs to the insertion `D`. An insertion of a pair can
be taken out of the window up to anticommutators of its letters with the other letters.
-/

@[expose] public section

namespace MeissnerFlux.Src

open scoped Matrix

variable {Λ : Type*} [Fintype Λ] [LinearOrder Λ] {M : ℕ}

/-- The slice of an event. -/
def slice (e : Event M Λ) : Fin M := (ofLex e).1

/-- The letters of the events in one slice. -/
def fib (ω : Finset (Event M Λ)) (τ : Fin M) : Finset Λ :=
  Finset.univ.filter fun l => toLex (τ, l) ∈ ω

theorem mem_fib {ω : Finset (Event M Λ)} {τ : Fin M} {l : Λ} : l ∈ fib ω τ ↔ toLex (τ, l) ∈ ω := by
  simp [fib]

theorem mem_fib_slice {ω : Finset (Event M Λ)} {e : Event M Λ} (he : e ∈ ω) :
    (ofLex e).2 ∈ fib ω (slice e) := mem_fib.2 he

theorem card_filter_slice (ω : Finset (Event M Λ)) (τ : Fin M) :
    (ω.filter fun e => slice e = τ).card = (fib ω τ).card := by
  refine (Finset.card_bij (fun l _ => toLex (τ, l)) (fun l hl => ?_) (fun l _ l' _ h => ?_)
    fun e he => ?_).symm
  · exact Finset.mem_filter.2 ⟨mem_fib.1 hl, rfl⟩
  · exact congrArg (fun e : Event M Λ => (ofLex e).2) h
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
    exact ⟨(ofLex e).2, h2 ▸ mem_fib_slice h1, by rw [← h2]; rfl⟩

theorem fib_insert (ω : Finset (Event M Λ)) (e : Event M Λ) (τ : Fin M) :
    fib (insert e ω) τ = if τ = slice e then insert (ofLex e).2 (fib ω τ) else fib ω τ := by
  ext l
  have h1 : toLex (τ, l) = e ↔ τ = slice e ∧ l = (ofLex e).2 := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  split_ifs with h
  · rw [mem_fib, Finset.mem_insert, Finset.mem_insert, mem_fib, h1]
    simp [h]
  · rw [mem_fib, Finset.mem_insert, mem_fib, h1]
    simp [h]

/-- The sign in front of a letter that is moved to its place in the order of the events. -/
theorem jwSign_eq_prod (e : Event M Λ) (ω : Finset (Event M Λ)) (h : fib ω (slice e) = ∅) :
    jwSign e ω = ∏ τ, if τ < slice e then (-1 : ℂ) ^ (fib ω τ).card else 1 := by
  have h1 : ω.filter (· < e) = ω.filter fun e' => slice e' < slice e := by
    refine Finset.filter_congr fun e' he' => ?_
    have hne : slice e' ≠ slice e := by
      intro heq
      have := mem_fib_slice he'
      rw [heq, h] at this
      simp at this
    constructor
    · intro hlt
      rcases (Prod.Lex.lt_iff (x := e') (y := e)).1 hlt with h2 | h2
      · exact h2
      · exact absurd h2.1 hne
    · intro hlt
      exact (Prod.Lex.lt_iff (x := e') (y := e)).2 (Or.inl hlt)
  have h2 : (ω.filter fun e' => slice e' < slice e).card =
      ∑ τ, if τ < slice e then (fib ω τ).card else 0 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := slice) (t := Finset.univ) fun _ _ =>
      Finset.mem_coe.2 (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with hτ
    · rw [← card_filter_slice, Finset.filter_filter]
      congr 1
      refine Finset.filter_congr fun e' _ => ?_
      constructor
      · exact fun h => h.2
      · rintro rfl
        exact ⟨hτ, rfl⟩
    · rw [Finset.card_eq_zero, Finset.filter_filter, Finset.filter_eq_empty_iff]
      rintro e' _ ⟨h3, rfl⟩
      exact hτ h3
  rw [jwSign, h1, h2, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun τ _ => ?_
  split_ifs <;> simp

/-! ### The product of the letters -/

section Product

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The factor of one slice. -/
def slot (a : Event M Λ → 𝔸) (ω : Finset (Event M Λ)) (τ : Fin M) : 𝔸 :=
  if (fib ω τ).card = 0 then 1
  else if (fib ω τ).card = 1 then ∑ l ∈ fib ω τ, a (toLex (τ, l)) else 0

/-- The product of the letters of `ω` in the order of the slices. -/
def vec (a : Event M Λ → 𝔸) (ω : Finset (Event M Λ)) : 𝔸 := (List.ofFn (slot a ω)).prod

theorem slot_empty (a : Event M Λ → 𝔸) {ω : Finset (Event M Λ)} {τ : Fin M} (h : fib ω τ = ∅) :
    slot a ω τ = 1 := by simp [slot, h]

theorem slot_singleton (a : Event M Λ → 𝔸) {ω : Finset (Event M Λ)} {τ : Fin M} {l : Λ}
    (h : fib ω τ = {l}) : slot a ω τ = a (toLex (τ, l)) := by simp [slot, h]

theorem slot_two (a : Event M Λ → 𝔸) {ω : Finset (Event M Λ)} {τ : Fin M}
    (h : 2 ≤ (fib ω τ).card) : slot a ω τ = 0 := by
  rw [slot, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem fib_cases (ω : Finset (Event M Λ)) (τ : Fin M) :
    fib ω τ = ∅ ∨ (∃ l, fib ω τ = {l}) ∨ 2 ≤ (fib ω τ).card := by
  rcases Nat.lt_or_ge (fib ω τ).card 2 with h | h
  · interval_cases hc : (fib ω τ).card
    · exact Or.inl (Finset.card_eq_zero.1 hc)
    · exact Or.inr (Or.inl (Finset.card_eq_one.1 hc))
  · exact Or.inr (Or.inr h)

theorem vec_two (a : Event M Λ → 𝔸) {ω : Finset (Event M Λ)} {τ : Fin M}
    (h : 2 ≤ (fib ω τ).card) : vec a ω = 0 := by
  refine List.prod_eq_zero ?_
  rw [List.mem_ofFn]
  exact ⟨τ, slot_two a h⟩

theorem vec_empty (a : Event M Λ → 𝔸) : vec a ∅ = 1 := by
  have h : slot a (∅ : Finset (Event M Λ)) = fun _ => 1 := by
    funext τ
    exact slot_empty a (by simp [fib])
  rw [vec, h]
  simp

theorem norm_slot_le {a : Event M Λ → 𝔸} (ha : ∀ e, ‖a e‖ ≤ 1) (ω : Finset (Event M Λ))
    (τ : Fin M) : ‖slot a ω τ‖ ≤ 1 := by
  rcases fib_cases ω τ with h | ⟨l, h⟩ | h
  · rw [slot_empty a h, norm_one]
  · rw [slot_singleton a h]
    exact ha _
  · rw [slot_two a h, norm_zero]
    exact zero_le_one

omit [NormedAlgebra ℂ 𝔸] in
theorem norm_ofFn_prod_le_one {k : ℕ} {Y : Fin k → 𝔸} (hY : ∀ i, ‖Y i‖ ≤ 1) :
    ‖(List.ofFn Y).prod‖ ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons]
    exact (norm_mul_le _ _).trans (mul_le_one₀ (hY 0) (norm_nonneg _) (ih fun i => hY i.succ))

theorem norm_vec_le {a : Event M Λ → 𝔸} (ha : ∀ e, ‖a e‖ ≤ 1) (ω : Finset (Event M Λ)) :
    ‖vec a ω‖ ≤ 1 := norm_ofFn_prod_le_one (norm_slot_le ha ω)

/-- A factor `c` is moved to its place in a product. -/
theorem norm_mul_ofFn_sub_le {k : ℕ} (τ : Fin k) {Y : Fin k → 𝔸} (hY : ∀ i, ‖Y i‖ ≤ 1)
    (hτ : Y τ = 1) (c : 𝔸) {σ : Fin k → ℂ} (hσ : ∀ i, ‖σ i‖ ≤ 1) {δ : Fin k → ℝ}
    (hδ : ∀ i, i < τ → ‖c * Y i - σ i • (Y i * c)‖ ≤ δ i) :
    ‖c * (List.ofFn Y).prod - (∏ i, if i < τ then σ i else 1) •
      (List.ofFn (Function.update Y τ c)).prod‖ ≤ ∑ i, if i < τ then δ i else 0 := by
  induction k with
  | zero => exact τ.elim0
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.prod_univ_succ,
      Fin.sum_univ_succ]
    obtain rfl | ⟨τ, rfl⟩ := Fin.eq_zero_or_eq_succ τ
    · have h1 : ∀ i : Fin k, Function.update Y 0 c i.succ = Y i.succ := fun i =>
        Function.update_of_ne (Fin.succ_ne_zero i) _ _
      simp [hτ, h1]
    · have h0 : Function.update Y τ.succ c 0 = Y 0 :=
        Function.update_of_ne (Fin.succ_ne_zero τ).symm _ _
      have h1 : (fun i : Fin k => Function.update Y τ.succ c i.succ) =
          Function.update (fun i : Fin k => Y i.succ) τ c := by
        funext i
        by_cases hi : i = τ
        · subst hi
          simp
        · rw [Function.update_of_ne hi, Function.update_of_ne fun h => hi (Fin.succ_injective _ h)]
      have hrec := ih τ (Y := fun i => Y i.succ) (fun i => hY i.succ) hτ (σ := fun i => σ i.succ)
        (fun i => hσ i.succ) (δ := fun i => δ i.succ)
        fun i hi => hδ i.succ (Fin.succ_lt_succ_iff.2 hi)
      rw [h0, h1]
      simp only [Fin.succ_lt_succ_iff, Fin.succ_pos, ite_true]
      set R := (List.ofFn fun i : Fin k => Y i.succ).prod
      set R' := (List.ofFn (Function.update (fun i : Fin k => Y i.succ) τ c)).prod
      set z := ∏ i : Fin k, if i < τ then σ i.succ else 1
      have hR : ‖R‖ ≤ 1 := norm_ofFn_prod_le_one fun i => hY i.succ
      have hsplit : c * (Y 0 * R) - (σ 0 * z) • (Y 0 * R') =
          (c * Y 0 - σ 0 • (Y 0 * c)) * R + σ 0 • (Y 0 * (c * R - z • R')) := by
        simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_smul]
        abel
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hR).trans ?_)
        exact hδ 0 (Fin.succ_pos τ)
      · rw [norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hσ 0)).trans ?_
        exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hY 0)).trans hrec)

/-- The norm of the anticommutator of two letters. -/
def anti (a : Event M Λ → 𝔸) (e e' : Event M Λ) : ℝ := ‖a e * a e' + a e' * a e‖

omit [NormOneClass 𝔸] [NormedAlgebra ℂ 𝔸] [Fintype Λ] in
theorem anti_nonneg (a : Event M Λ → 𝔸) (e e' : Event M Λ) : 0 ≤ anti a e e' := norm_nonneg _

theorem norm_mul_vec_sub_le {a : Event M Λ → 𝔸} (ha : ∀ e, ‖a e‖ ≤ 1) {ω : Finset (Event M Λ)}
    {e : Event M Λ} (h : fib ω (slice e) = ∅) :
    ‖a e * vec a ω - jwSign e ω • vec a (insert e ω)‖ ≤
      ∑ e' ∈ ω, if slice e' < slice e then anti a e e' else 0 := by
  have hvec : vec a (insert e ω) =
      (List.ofFn (Function.update (slot a ω) (slice e) (a e))).prod := by
    unfold vec
    congr 2
    funext τ
    by_cases hτ : τ = slice e
    · subst hτ
      have h1 : fib (insert e ω) (slice e) = {(ofLex e).2} := by
        rw [fib_insert, ite_eq_left rfl, h]
        rfl
      rw [slot_singleton a h1, Function.update_self]
      rfl
    · have h1 : fib (insert e ω) τ = fib ω τ := by rw [fib_insert, ite_eq_right hτ]
      rw [Function.update_of_ne hτ, slot, slot, h1]
  have key := norm_mul_ofFn_sub_le (slice e) (norm_slot_le ha ω) (slot_empty a h) (a e)
    (σ := fun τ => (-1 : ℂ) ^ (fib ω τ).card) (fun τ => by simp)
    (δ := fun τ => ∑ e' ∈ ω.filter fun e' => slice e' = τ, anti a e e') ?_
  · rw [hvec, jwSign_eq_prod e ω h]
    refine key.trans (le_of_eq ?_)
    rw [← Finset.sum_fiberwise ω slice]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with hτ
    · refine Finset.sum_congr rfl fun e' he' => ?_
      rw [(Finset.mem_filter.1 he').2, ite_eq_left hτ]
    · refine (Finset.sum_eq_zero fun e' he' => ?_).symm
      rw [(Finset.mem_filter.1 he').2, ite_eq_right hτ]
  · intro τ _
    have hnn : 0 ≤ ∑ e' ∈ ω.filter fun e' => slice e' = τ, anti a e e' :=
      Finset.sum_nonneg fun e' _ => anti_nonneg a e e'
    rcases fib_cases ω τ with h1 | ⟨l, h1⟩ | h1
    · simpa [slot_empty a h1, h1] using hnn
    · rw [slot_singleton a h1, h1, Finset.card_singleton, pow_one, neg_smul, one_smul,
        sub_neg_eq_add]
      have hmem : toLex (τ, l) ∈ ω.filter fun e' => slice e' = τ :=
        Finset.mem_filter.2 ⟨mem_fib.1 (h1 ▸ Finset.mem_singleton_self l), rfl⟩
      exact Finset.single_le_sum (f := fun e' => anti a e e') (fun e' _ => anti_nonneg a e e') hmem
    · simpa [slot_two a h1] using hnn

/-! ### Insertions -/

/-- The action of an operator on the events on families of elements. -/
def act (D : Op (Event M Λ)) (v : Finset (Event M Λ) → 𝔸) (ω : Finset (Event M Λ)) : 𝔸 :=
  ∑ ω', D ω ω' • v ω'

/-- The element of the window with the insertion `D`. -/
def win (a : Event M Λ → 𝔸) (D : Op (Event M Λ)) : 𝔸 := act D (vec a) ∅

omit [NormOneClass 𝔸] in
theorem act_mul (D D' : Op (Event M Λ)) (v : Finset (Event M Λ) → 𝔸) :
    act (D * D') v = act D (act D' v) := by
  funext ω
  simp only [act, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

omit [NormOneClass 𝔸] in
theorem act_ann (e : Event M Λ) (v : Finset (Event M Λ) → 𝔸) (ω : Finset (Event M Λ)) :
    act (ann e) v ω = if e ∈ ω then 0 else jwSign e ω • v (insert e ω) := by
  unfold act ann
  split_ifs with he
  · refine Finset.sum_eq_zero fun ω' _ => ?_
    rw [ite_eq_right, zero_smul]
    rintro ⟨_, rfl⟩
    exact Finset.notMem_erase e ω' he
  · rw [Finset.sum_eq_single (insert e ω)]
    · rw [ite_eq_left ⟨Finset.mem_insert_self e ω, (Finset.erase_insert he).symm⟩]
      congr 1
      unfold jwSign
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl e)]
    · intro ω' _ hne
      rw [ite_eq_right, zero_smul]
      rintro ⟨h1, rfl⟩
      exact hne (Finset.insert_erase h1).symm
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The time-ordered product of two letters, the operator that belongs to `ann e₁ * ann e₂`. -/
def ordPair (a : Event M Λ → 𝔸) (e₁ e₂ : Event M Λ) : 𝔸 :=
  if slice e₂ < slice e₁ then a e₂ * a e₁
  else if slice e₁ < slice e₂ then -(a e₁ * a e₂) else 0

/-- The price for taking a pair out of a window that contains the event `e`. -/
def pairCost (a : Event M Λ → 𝔸) (e₁ e₂ e : Event M Λ) : ℝ :=
  anti a e₁ e + anti a e₂ e + (if slice e = slice e₁ then 1 else 0) +
    if slice e = slice e₂ then 1 else 0

omit [NormOneClass 𝔸] [NormedAlgebra ℂ 𝔸] [Fintype Λ] in
theorem pairCost_nonneg (a : Event M Λ → 𝔸) (e₁ e₂ e : Event M Λ) : 0 ≤ pairCost a e₁ e₂ e := by
  have h1 := anti_nonneg a e₁ e
  have h2 := anti_nonneg a e₂ e
  unfold pairCost
  split_ifs <;> linarith

theorem act_pair_apply (a : Event M Λ → 𝔸) (e₁ e₂ : Event M Λ) (ω : Finset (Event M Λ)) :
    act (ann e₁ * ann e₂) (vec a) ω = if e₁ ∈ ω then 0 else if e₂ ∈ insert e₁ ω then 0 else
      jwSign e₁ ω • jwSign e₂ (insert e₁ ω) • vec a (insert e₂ (insert e₁ ω)) := by
  rw [act_mul, act_ann]
  split_ifs with h1 h2
  · rfl
  · rw [act_ann, ite_eq_left h2, smul_zero]
  · rw [act_ann, ite_eq_right h2]

/-- Two events in one slice give zero. -/
theorem act_pair_of_occupied (a : Event M Λ → 𝔸) (e₁ e₂ : Event M Λ) (ω : Finset (Event M Λ))
    (h : fib ω (slice e₁) ≠ ∅ ∨ fib ω (slice e₂) ≠ ∅ ∨ slice e₁ = slice e₂) :
    act (ann e₁ * ann e₂) (vec a) ω = 0 := by
  rw [act_pair_apply]
  split_ifs with h1 h2
  · rfl
  · rfl
  have hins : ∀ {e : Event M Λ} {ω' : Finset (Event M Λ)}, e ∉ ω' → fib ω' (slice e) ≠ ∅ →
      vec a (insert e ω') = 0 := by
    intro e ω' he hne
    refine vec_two a (τ := slice e) ?_
    have hl : (ofLex e).2 ∉ fib ω' (slice e) := fun h => he (mem_fib.1 h)
    rw [fib_insert, ite_eq_left rfl, Finset.card_insert_of_notMem hl]
    have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
    omega
  have hmono : ∀ τ, fib ω τ ≠ ∅ → fib (insert e₁ ω) τ ≠ ∅ := by
    intro τ hτ
    obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 hτ
    exact Finset.nonempty_iff_ne_empty.1
      ⟨l, mem_fib.2 (Finset.mem_insert_of_mem (mem_fib.1 hl))⟩
  have hzero : vec a (insert e₂ (insert e₁ ω)) = 0 := by
    rcases h with h | h | h
    · rw [Finset.insert_comm]
      refine hins ?_ ?_
      · intro hmem
        rcases Finset.mem_insert.1 hmem with heq | hmem
        · exact h2 (heq ▸ Finset.mem_insert_self _ _)
        · exact h1 hmem
      · obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 h
        exact Finset.nonempty_iff_ne_empty.1
          ⟨l, mem_fib.2 (Finset.mem_insert_of_mem (mem_fib.1 hl))⟩
    · exact hins h2 (hmono _ h)
    · refine hins h2 ?_
      rw [← h]
      exact Finset.nonempty_iff_ne_empty.1 ⟨_, mem_fib_slice (Finset.mem_insert_self e₁ ω)⟩
  rw [hzero, smul_zero, smul_zero]

theorem norm_act_pair_sub_le_of_lt {a : Event M Λ → 𝔸} (ha : ∀ e, ‖a e‖ ≤ 1) {e₁ e₂ : Event M Λ}
    (hlt : slice e₂ < slice e₁) (ω : Finset (Event M Λ)) :
    ‖act (ann e₁ * ann e₂) (vec a) ω - a e₂ * a e₁ * vec a ω‖ ≤ ∑ e ∈ ω, pairCost a e₁ e₂ e := by
  have hv := norm_vec_le ha ω
  by_cases hocc : fib ω (slice e₁) ≠ ∅ ∨ fib ω (slice e₂) ≠ ∅
  · rw [act_pair_of_occupied a e₁ e₂ ω (hocc.imp_right Or.inl), zero_sub, norm_neg]
    have h1 : ‖a e₂ * a e₁ * vec a ω‖ ≤ 1 :=
      (norm_mul_le _ _).trans (mul_le_one₀ ((norm_mul_le _ _).trans
        (mul_le_one₀ (ha _) (norm_nonneg _) (ha _))) (norm_nonneg _) hv)
    refine h1.trans ?_
    obtain ⟨e, he, hcost⟩ : ∃ e ∈ ω, 1 ≤ pairCost a e₁ e₂ e := by
      rcases hocc with h | h
      · obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 h
        refine ⟨_, mem_fib.1 hl, ?_⟩
        have h1 := anti_nonneg a e₁ (toLex (slice e₁, l))
        have h2 := anti_nonneg a e₂ (toLex (slice e₁, l))
        unfold pairCost
        rw [ite_eq_left (show slice (toLex (slice e₁, l) : Event M Λ) = slice e₁ from rfl)]
        split_ifs <;> linarith
      · obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 h
        refine ⟨_, mem_fib.1 hl, ?_⟩
        have h1 := anti_nonneg a e₁ (toLex (slice e₂, l))
        have h2 := anti_nonneg a e₂ (toLex (slice e₂, l))
        unfold pairCost
        rw [ite_eq_left (show slice (toLex (slice e₂, l) : Event M Λ) = slice e₂ from rfl)]
        split_ifs <;> linarith
    exact hcost.trans (Finset.single_le_sum (f := fun e => pairCost a e₁ e₂ e)
      (fun e _ => pairCost_nonneg a e₁ e₂ e) he)
  · push Not at hocc
    obtain ⟨h1, h2⟩ := hocc
    have hn1 : e₁ ∉ ω := fun h => by
      have := mem_fib_slice h
      rw [h1] at this
      simp at this
    have hfib2 : fib (insert e₁ ω) (slice e₂) = ∅ := by
      rw [fib_insert, ite_eq_right hlt.ne, h2]
    have hn2 : e₂ ∉ insert e₁ ω := fun h => by
      have := mem_fib_slice h
      rw [hfib2] at this
      simp at this
    rw [act_pair_apply, ite_eq_right hn1, ite_eq_right hn2]
    have k1 := norm_mul_vec_sub_le ha h1
    have k2 := norm_mul_vec_sub_le ha hfib2
    rw [Finset.sum_insert hn1, ite_eq_right hlt.not_gt, zero_add] at k2
    have hj : ‖jwSign e₁ ω‖ = 1 := by simp [jwSign]
    have hsplit : jwSign e₁ ω • jwSign e₂ (insert e₁ ω) • vec a (insert e₂ (insert e₁ ω)) -
        a e₂ * a e₁ * vec a ω =
        -(jwSign e₁ ω • (a e₂ * vec a (insert e₁ ω) -
          jwSign e₂ (insert e₁ ω) • vec a (insert e₂ (insert e₁ ω)))) -
          a e₂ * (a e₁ * vec a ω - jwSign e₁ ω • vec a (insert e₁ ω)) := by
      rw [mul_sub, smul_sub, mul_smul_comm, mul_assoc]
      abel
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_smul, hj, one_mul]
    have k3 := (norm_mul_le (a e₂) (a e₁ * vec a ω - jwSign e₁ ω • vec a (insert e₁ ω))).trans
      (mul_le_of_le_one_left (norm_nonneg _) (ha e₂))
    refine (add_le_add k2 (k3.trans k1)).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have h3 := anti_nonneg a e₁ e
    have h4 := anti_nonneg a e₂ e
    unfold pairCost
    split_ifs <;> linarith

/-- **Lemma 3.4 (c).** A pair is taken out of the window. -/
theorem norm_act_pair_sub_le {a : Event M Λ → 𝔸} (ha : ∀ e, ‖a e‖ ≤ 1) (e₁ e₂ : Event M Λ)
    (ω : Finset (Event M Λ)) :
    ‖act (ann e₁ * ann e₂) (vec a) ω - ordPair a e₁ e₂ * vec a ω‖ ≤
      ∑ e ∈ ω, pairCost a e₁ e₂ e := by
  unfold ordPair
  rcases lt_trichotomy (slice e₂) (slice e₁) with h | h | h
  · rw [ite_eq_left h]
    exact norm_act_pair_sub_le_of_lt ha h ω
  · rw [ite_eq_right h.not_lt, ite_eq_right h.not_gt,
      act_pair_of_occupied a e₁ e₂ ω (Or.inr (Or.inr h.symm)), zero_mul, sub_zero, norm_zero]
    exact Finset.sum_nonneg fun e _ => pairCost_nonneg a e₁ e₂ e
  · rw [ite_eq_right h.not_gt, ite_eq_left h]
    have h1 : (ann e₁ * ann e₂ : Op (Event M Λ)) = (-1 : ℂ) • (ann e₂ * ann e₁) := by
      rw [neg_one_smul]
      exact eq_neg_of_add_eq_zero_left (isCar_ann.anti e₁ e₂)
    have h2 : act (ann e₁ * ann e₂) (vec a) ω = -act (ann e₂ * ann e₁) (vec a) ω := by
      rw [h1]
      simp only [act, Matrix.smul_apply, smul_assoc]
      rw [← Finset.smul_sum, neg_one_smul]
    rw [h2, neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← norm_neg, neg_sub]
    refine (norm_act_pair_sub_le_of_lt ha h ω).trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
    unfold pairCost
    ring

theorem win_pair {a : Event M Λ → 𝔸} (ha : ∀ e, ‖a e‖ ≤ 1) (e₁ e₂ : Event M Λ) :
    win a (ann e₁ * ann e₂) = ordPair a e₁ e₂ := by
  have h := norm_act_pair_sub_le ha e₁ e₂ ∅
  rw [Finset.sum_empty, vec_empty, mul_one] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

theorem norm_win_le {a : Event M Λ → 𝔸} (ha : ∀ e, ‖a e‖ ≤ 1) (D : Op (Event M Λ)) :
    ‖win a D‖ ≤ ∑ ω, ‖D ∅ ω‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_vec_le ha ω)

theorem win_one (a : Event M Λ → 𝔸) : win a 1 = 1 := by
  unfold win act
  rw [Finset.sum_eq_single ∅]
  · rw [Matrix.one_apply_eq, one_smul, vec_empty]
  · intro ω _ hω
    rw [Matrix.one_apply_ne hω.symm, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem win_add (a : Event M Λ → 𝔸) (D D' : Op (Event M Λ)) :
    win a (D + D') = win a D + win a D' := by
  simp only [win, act, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem win_smul (a : Event M Λ → 𝔸) (z : ℂ) (D : Op (Event M Λ)) :
    win a (z • D) = z • win a D := by
  simp only [win, act, Matrix.smul_apply, smul_assoc, Finset.smul_sum]

/-- `win` as a linear map. -/
def winL (a : Event M Λ → 𝔸) : Op (Event M Λ) →ₗ[ℂ] 𝔸 where
  toFun := win a
  map_add' := win_add a
  map_smul' := win_smul a

theorem norm_win_mul_pair_sub_le {a : Event M Λ → 𝔸} (ha : ∀ e, ‖a e‖ ≤ 1) (e₁ e₂ : Event M Λ)
    (D : Op (Event M Λ)) :
    ‖win a (D * (ann e₁ * ann e₂)) - win a (ann e₁ * ann e₂) * win a D‖ ≤
      ∑ ω, ‖D ∅ ω‖ * ∑ e ∈ ω, pairCost a e₁ e₂ e := by
  have h1 : win a (D * (ann e₁ * ann e₂)) - win a (ann e₁ * ann e₂) * win a D =
      ∑ ω, D ∅ ω • (act (ann e₁ * ann e₂) (vec a) ω - ordPair a e₁ e₂ * vec a ω) := by
    rw [win_pair ha]
    unfold win
    rw [act_mul]
    simp only [act, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_smul_comm]
  rw [h1]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_act_pair_sub_le ha e₁ e₂ ω) (norm_nonneg _)

end Product

end MeissnerFlux.Src
