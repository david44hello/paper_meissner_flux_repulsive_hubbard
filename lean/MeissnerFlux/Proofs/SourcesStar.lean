-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SourcesOrder

/-!
# Reflection of the time in one window (Lemma 3.4 (b) of the paper)

The adjoint of the operator with the insertion `D` is the operator with the insertion that has the
events at the reflected times, with the adjoint letters.
-/

@[expose] public section

namespace MeissnerFlux.Src

open scoped Matrix

variable {Λ : Type*} [Fintype Λ] [LinearOrder Λ] {M : ℕ}

/-- The event at the reflected time. -/
def revE (bar : Equiv.Perm Λ) : Event M Λ ≃ Event M Λ where
  toFun e := toLex (Fin.rev (slice e), bar (ofLex e).2)
  invFun e := toLex (Fin.rev (slice e), bar.symm (ofLex e).2)
  left_inv e := by simp [slice]
  right_inv e := by simp [slice]

/-- The set of the reflected events. -/
def revS (bar : Equiv.Perm Λ) (ω : Finset (Event M Λ)) : Finset (Event M Λ) :=
  ω.map (revE bar).toEmbedding

/-- At most one event in each slice. -/
def Sep (ω : Finset (Event M Λ)) : Prop := ∀ τ, (fib ω τ).card ≤ 1

variable (bar : Equiv.Perm Λ)

omit [Fintype Λ] [LinearOrder Λ] in
theorem slice_revE (e : Event M Λ) : slice (revE bar e) = Fin.rev (slice e) := rfl

omit [Fintype Λ] in
theorem mem_revS {ω : Finset (Event M Λ)} {e : Event M Λ} : revE bar e ∈ revS bar ω ↔ e ∈ ω := by
  unfold revS
  exact Finset.mem_map' (revE bar).toEmbedding

theorem fib_revS (ω : Finset (Event M Λ)) (τ : Fin M) :
    fib (revS bar ω) (Fin.rev τ) = (fib ω τ).map bar.toEmbedding := by
  ext l
  have h1 : toLex (Fin.rev τ, l) = revE (M := M) bar (toLex (τ, bar.symm l)) := by
    simp [revE, slice]
  rw [mem_fib, h1, mem_revS, Finset.mem_map_equiv, mem_fib]

theorem card_fib_revS (ω : Finset (Event M Λ)) (τ : Fin M) :
    (fib (revS bar ω) (Fin.rev τ)).card = (fib ω τ).card := by
  rw [fib_revS, Finset.card_map]

theorem Sep.erase {ω : Finset (Event M Λ)} (h : Sep ω) (e : Event M Λ) : Sep (ω.erase e) :=
  fun τ => (Finset.card_le_card fun l hl =>
    mem_fib.2 (Finset.mem_of_mem_erase (mem_fib.1 hl))).trans (h τ)

theorem Sep.eq_of_slice {ω : Finset (Event M Λ)} (h : Sep ω) {e e' : Event M Λ} (he : e ∈ ω)
    (he' : e' ∈ ω) (hs : slice e = slice e') : e = e' := by
  have h1 := mem_fib_slice he
  have h2 := mem_fib_slice he'
  rw [← hs] at h2
  have h3 := Finset.card_le_one.1 (h (slice e)) _ h1 _ h2
  have h4 : ofLex e = ofLex e' := Prod.ext hs h3
  exact h4

theorem jwSign_revE {ω : Finset (Event M Λ)} (h : Sep ω) {e : Event M Λ} (he : e ∈ ω) :
    jwSign (revE bar e) (revS bar ω) = (-1) ^ (ω.card + 1) * jwSign e ω := by
  have h1 : (revS bar ω).filter (· < revE bar e) =
      (ω.filter fun e' => e < e').map (revE bar).toEmbedding := by
    rw [revS, Finset.filter_map]
    congr 1
    refine Finset.filter_congr fun e' he' => ?_
    change revE bar e' < revE bar e ↔ e < e'
    by_cases hs : slice e = slice e'
    · rw [h.eq_of_slice he he' hs]
      simp
    · have k1 : revE bar e' < revE bar e ↔ slice (revE bar e') < slice (revE bar e) := by
        rw [Prod.Lex.lt_iff]
        refine ⟨fun h2 => h2.resolve_right fun h3 => ?_, Or.inl⟩
        exact hs (Fin.rev_injective h3.1).symm
      have k2 : e < e' ↔ slice e < slice e' := by
        rw [Prod.Lex.lt_iff]
        exact ⟨fun h2 => h2.resolve_right fun h3 => hs h3.1, Or.inl⟩
      rw [k1, k2, slice_revE, slice_revE, Fin.rev_lt_rev]
  have h2 : (ω.filter fun e' => e < e').card + (ω.filter (· < e)).card + 1 = ω.card := by
    have k1 : (ω.erase e).card + 1 = ω.card := Finset.card_erase_add_one he
    rw [← k1, ← Finset.card_union_of_disjoint]
    · congr 2
      ext e'
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
        · exact ⟨h4.ne', h3⟩
        · exact ⟨h4.ne, h3⟩
      · rintro ⟨h3, h4⟩
        exact (lt_or_gt_of_ne h3).elim (fun h5 => Or.inr ⟨h4, h5⟩) fun h5 => Or.inl ⟨h4, h5⟩
    · exact Finset.disjoint_filter.2 fun e' _ h3 h4 => lt_asymm h3 h4
  unfold jwSign
  rw [h1, Finset.card_map, ← h2]
  have h3 : ((-1 : ℂ) ^ (ω.filter (· < e)).card) * (-1) ^ (ω.filter (· < e)).card = 1 := by
    rw [← mul_pow]
    norm_num
  rw [pow_succ, pow_succ, pow_add]
  linear_combination (-(-1 : ℂ) ^ (ω.filter fun e' => e < e').card) * h3

/-! ### Rows of operators under the reflection -/

/-- `v'` is the reflection of `v`, up to sets with two events in one slice. -/
def Rel (v v' : Finset (Event M Λ) → ℂ) : Prop :=
  ∀ ω, Sep ω → v' (revS bar ω) = starRingEnd ℂ (v ω)

/-- `D'` is the reflection of `D`. -/
def Good (D D' : Op (Event M Λ)) : Prop :=
  ∀ v v' : Finset (Event M Λ) → ℂ, Rel bar v v' → Rel bar (v ᵥ* D) (v' ᵥ* D')

theorem Good.one : Good bar (1 : Op (Event M Λ)) 1 := fun v v' h => by simpa using h

theorem Good.mul {D₁ D₁' D₂ D₂' : Op (Event M Λ)} (h₁ : Good bar D₁ D₁') (h₂ : Good bar D₂ D₂') :
    Good bar (D₁ * D₂) (D₁' * D₂') := fun v v' h => by
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  exact h₂ _ _ (h₁ _ _ h)

theorem Good.add {D₁ D₁' D₂ D₂' : Op (Event M Λ)} (h₁ : Good bar D₁ D₁') (h₂ : Good bar D₂ D₂') :
    Good bar (D₁ + D₂) (D₁' + D₂') := fun v v' h ω hω => by
  rw [Matrix.vecMul_add, Matrix.vecMul_add, Pi.add_apply, Pi.add_apply, map_add, h₁ v v' h ω hω,
    h₂ v v' h ω hω]

theorem Good.smul (z : ℂ) {D D' : Op (Event M Λ)} (h : Good bar D D') :
    Good bar (z • D) (starRingEnd ℂ z • D') := fun v v' hv ω hω => by
  rw [Matrix.vecMul_smul, Matrix.vecMul_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, map_mul, h v v' hv ω hω]

theorem Good.zero : Good bar (0 : Op (Event M Λ)) 0 := fun v v' _ ω _ => by simp

theorem Good.sum {ι : Type*} (s : Finset ι) {D D' : ι → Op (Event M Λ)}
    (h : ∀ i ∈ s, Good bar (D i) (D' i)) : Good bar (∑ i ∈ s, D i) (∑ i ∈ s, D' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Good.zero bar
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add bar
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Good.list_prod {ι : Type*} (l : List ι) {D D' : ι → Op (Event M Λ)}
    (h : ∀ i ∈ l, Good bar (D i) (D' i)) : Good bar (l.map D).prod (l.map D').prod := by
  induction l with
  | nil => simpa using Good.one bar
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact (h a (by simp)).mul bar (ih fun i hi => h i (by simp [hi]))

theorem vecMul_ann (v : Finset (Event M Λ) → ℂ) (e : Event M Λ) (ω : Finset (Event M Λ)) :
    (v ᵥ* ann e) ω = if e ∈ ω then v (ω.erase e) * jwSign e ω else 0 := by
  change ∑ ω', v ω' * ann e ω' ω = _
  unfold ann
  split_ifs with h
  · rw [Finset.sum_eq_single (ω.erase e)]
    · simp [h]
    · intro ω' _ hne
      simp [hne]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · simp [h]

theorem rel_ann {v v' : Finset (Event M Λ) → ℂ} (h : Rel bar v v') (e : Event M Λ)
    {ω : Finset (Event M Λ)} (hω : Sep ω) :
    (v' ᵥ* ann (revE bar e)) (revS bar ω) =
      (-1) ^ (ω.card + 1) * starRingEnd ℂ ((v ᵥ* ann e) ω) := by
  rw [vecMul_ann, vecMul_ann]
  simp only [mem_revS]
  split_ifs with he
  · have h1 : (revS bar ω).erase (revE bar e) = revS bar (ω.erase e) := by
      unfold revS
      exact (Finset.map_erase _ _ _).symm
    have h2 : starRingEnd ℂ (jwSign e ω) = jwSign e ω := by simp [jwSign]
    rw [h1, h _ (hω.erase e), jwSign_revE bar hω he, map_mul, h2]
    ring
  · simp

theorem Good.pair (e₁ e₂ : Event M Λ) :
    Good bar (ann e₁ * ann e₂) (-(ann (revE bar e₁) * ann (revE bar e₂))) := by
  intro v v' h ω hω
  rw [Matrix.vecMul_neg, Pi.neg_apply, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
    vecMul_ann (v' ᵥ* ann (revE bar e₁)), vecMul_ann (v ᵥ* ann e₁)]
  simp only [mem_revS]
  split_ifs with he
  · have h1 : (revS bar ω).erase (revE bar e₂) = revS bar (ω.erase e₂) := by
      unfold revS
      exact (Finset.map_erase _ _ _).symm
    have h2 : starRingEnd ℂ (jwSign e₂ ω) = jwSign e₂ ω := by simp [jwSign]
    have h3 : ((-1 : ℂ) ^ (ω.erase e₂).card) * (-1) ^ (ω.erase e₂).card = 1 := by
      rw [← mul_pow]
      norm_num
    rw [h1, rel_ann bar h e₁ (hω.erase e₂), jwSign_revE bar hω he, map_mul, h2,
      ← Finset.card_erase_add_one he]
    simp only [pow_succ]
    linear_combination (starRingEnd ℂ ((v ᵥ* ann e₁) (ω.erase e₂)) * jwSign e₂ ω) * h3
  · simp

/-! ### The adjoint of the window -/

section Star

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℂ 𝔸] [StarRing 𝔸]
  [StarModule ℂ 𝔸]

omit [NormOneClass 𝔸] [NormedAlgebra ℂ 𝔸] [StarModule ℂ 𝔸] in
theorem star_ofFn_prod {k : ℕ} (Y : Fin k → 𝔸) :
    star (List.ofFn Y).prod = (List.ofFn fun i => star (Y (Fin.rev i))).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, star_mul, ih, List.ofFn_succ_last, List.prod_append,
      List.prod_singleton]
    simp only [Fin.rev_castSucc, Fin.rev_last]

variable {bar}

omit [StarModule ℂ 𝔸] in
theorem slot_revS {a : Event M Λ → 𝔸} (ha : ∀ e, star (a e) = a (revE bar e))
    (ω : Finset (Event M Λ)) (τ : Fin M) :
    slot a (revS bar ω) (Fin.rev τ) = star (slot a ω τ) := by
  rcases fib_cases ω τ with h | ⟨l, h⟩ | h
  · rw [slot_empty a h, slot_empty a (by rw [fib_revS, h]; rfl), star_one]
  · have h1 : fib (revS bar ω) (Fin.rev τ) = {bar l} := by
      rw [fib_revS, h, Finset.map_singleton]
      rfl
    rw [slot_singleton a h, slot_singleton a h1, ha]
    rfl
  · rw [slot_two a h, slot_two a (by rw [card_fib_revS]; exact h), star_zero]

omit [StarModule ℂ 𝔸] in
theorem star_vec {a : Event M Λ → 𝔸} (ha : ∀ e, star (a e) = a (revE bar e))
    (ω : Finset (Event M Λ)) : star (vec a ω) = vec a (revS bar ω) := by
  unfold vec
  rw [star_ofFn_prod]
  congr 2
  funext τ
  rw [← slot_revS ha, Fin.rev_rev]

theorem star_win {a : Event M Λ → 𝔸} (ha : ∀ e, star (a e) = a (revE bar e))
    {D D' : Op (Event M Λ)} (h : Good bar D D') : star (win a D) = win a D' := by
  have h0 : Rel bar (Pi.single (∅ : Finset (Event M Λ)) (1 : ℂ))
      (Pi.single (∅ : Finset (Event M Λ)) (1 : ℂ)) := by
    intro ω _
    by_cases hω : ω = ∅
    · subst hω
      have : revS bar (∅ : Finset (Event M Λ)) = ∅ := by simp [revS]
      rw [this]
      simp
    · have : revS bar ω ≠ ∅ := by
        intro h1
        exact hω (Finset.map_eq_empty.1 h1)
      simp [hω, this]
  have h1 := h _ _ h0
  simp only [Rel, Matrix.single_one_vecMul] at h1
  unfold win act
  rw [star_sum]
  have h2 : ∑ ω, D' ∅ ω • vec a ω = ∑ ω, D' ∅ (revS bar ω) • vec a (revS bar ω) :=
    (Equiv.sum_comp (Equiv.finsetCongr (revE bar)) fun ω => D' ∅ ω • vec a ω).symm
  rw [h2]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [star_smul, star_vec ha]
  by_cases hω : Sep ω
  · congr 1
    exact (h1 ω hω).symm
  · unfold Sep at hω
    push Not at hω
    obtain ⟨τ, hτ⟩ := hω
    rw [vec_two a (τ := Fin.rev τ) (by rw [card_fib_revS]; exact hτ), smul_zero, smul_zero]

end Star

end MeissnerFlux.Src
