-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Histories of hops and their loops

A configuration gives for each time step `k` the set of the odd cells before the step and the hop
of the step (or `none`). The ends of the odd space-time cells are joined in pairs by the hops and
by the waiting cells, and with the two ends of each space-time cell this gives closed loops. A
loop is again a configuration.
-/

@[expose] public section

namespace MeissnerFlux.Loops

/-- A configuration: the odd cells at each time and the hop after this time. -/
abbrev Conf (V B T : Type*) : Type _ := T → Finset V × Option B

/-- An end of a space-time cell: `(x, k, false)` is the end of `x` just before the step `k`, and
`(x, k, true)` the one just after it. -/
abbrev HalfEdge (V T : Type*) : Type _ := V × T × Bool

section Defs

variable {V B T : Type*} (p q : B → V) (S : Equiv.Perm T)

/-- The hop `o` touches the cell `x`. -/
def Touch (o : Option B) (x : V) : Prop := ∃ b, o = some b ∧ (x = p b ∨ x = q b)

/-- Each hop changes the parity of its two cells, and nothing else changes a parity. -/
def Consistent (c : Conf V B T) : Prop :=
  ∀ k x, x ∈ (c (S k)).1 ↔ (x ∈ (c k).1 ↔ ¬ Touch p q (c k).2 x)

/-- `γ` is a part of `c` that is not touched by the hops of the rest of `c`. -/
def Sub (γ c : Conf V B T) : Prop :=
  ∀ k, (γ k).1 ⊆ (c k).1 ∧
    ((γ k).2 = (c k).2 ∨ ((γ k).2 = none ∧ ∀ x ∈ (γ k).1, ¬ Touch p q (c k).2 x))

/-- The half-edge `e` belongs to an odd space-time cell of `c`. -/
def In (c : Conf V B T) (e : HalfEdge V T) : Prop :=
  e.1 ∈ (c (if e.2.2 then S e.2.1 else e.2.1)).1

/-- The other end of the same space-time cell. -/
def turn (e : HalfEdge V T) : HalfEdge V T :=
  if e.2.2 then (e.1, S e.2.1, false) else (e.1, S.symm e.2.1, true)

open scoped Classical in
/-- The end that is joined to `e` at the time step of `e`. -/
noncomputable def link (c : Conf V B T) (e : HalfEdge V T) : HalfEdge V T :=
  match (c e.2.1).2 with
  | none => (e.1, e.2.1, !e.2.2)
  | some b =>
    if e.1 = p b then
      (q b, e.2.1, if (p b ∈ (c e.2.1).1 ↔ q b ∈ (c e.2.1).1) then e.2.2 else !e.2.2)
    else if e.1 = q b then
      (p b, e.2.1, if (p b ∈ (c e.2.1).1 ↔ q b ∈ (c e.2.1).1) then e.2.2 else !e.2.2)
    else (e.1, e.2.1, !e.2.2)

/-- Two half-edges belong to the same loop. -/
def Conn (c : Conf V B T) : HalfEdge V T → HalfEdge V T → Prop :=
  Relation.EqvGen fun e e' => e' = link p q c e ∨ e' = turn S e

variable [Fintype V] [Fintype T]

open scoped Classical in
/-- The number of hops. -/
noncomputable def hops (c : Conf V B T) : ℕ := (Finset.univ.filter fun k => (c k).2 ≠ none).card

/-- The number of odd space-time cells. -/
def size (c : Conf V B T) : ℕ := ∑ k, (c k).1.card

open scoped Classical in
/-- The number of hops on bonds of the plane. -/
noncomputable def planeHops (pl : B → Prop) (c : Conf V B T) : ℕ :=
  (Finset.univ.filter fun k => ∃ b, (c k).2 = some b ∧ pl b).card

/-- A single loop with an odd number of hops on the plane. -/
def IsLoop (pl : B → Prop) (γ : Conf V B T) : Prop :=
  Consistent p q S γ ∧ (∀ e e', In S γ e → In S γ e' → Conn p q S γ e e') ∧ Odd (planeHops pl γ)

open scoped Classical in
/-- The finite set of the winding loops. -/
noncomputable def loops [Fintype B] (pl : B → Prop) : Finset (Conf V B T) :=
  Finset.univ.filter (IsLoop p q S pl)

/-- The weight of a loop. -/
noncomputable def weight (a z : ℝ) (γ : Conf V B T) : ℝ := a ^ hops γ * z ^ size γ

end Defs

section Basic

variable {V B T : Type*} {p q : B → V} {S : Equiv.Perm T}

theorem turn_turn (e : HalfEdge V T) : turn S (turn S e) = e := by
  obtain ⟨x, k, σ⟩ := e
  cases σ <;> simp [turn]

theorem turn_ne (e : HalfEdge V T) : turn S e ≠ e := by
  obtain ⟨x, k, σ⟩ := e
  cases σ <;> simp [turn]

theorem in_turn (c : Conf V B T) (e : HalfEdge V T) : In S c (turn S e) ↔ In S c e := by
  obtain ⟨x, k, σ⟩ := e
  cases σ <;> simp [turn, In]

theorem Consistent.touched {c : Conf V B T} (hc : Consistent p q S c) {k : T} {x : V}
    (h : Touch p q (c k).2 x) : x ∈ (c (S k)).1 ↔ x ∉ (c k).1 := by
  have := hc k x
  tauto

theorem Consistent.not_touched {c : Conf V B T} (hc : Consistent p q S c) {k : T} {x : V}
    (h : ¬ Touch p q (c k).2 x) : x ∈ (c (S k)).1 ↔ x ∈ (c k).1 := by
  have := hc k x
  tauto

theorem link_of_not_touch (c : Conf V B T) {k : T} {x : V} (h : ¬ Touch p q (c k).2 x)
    (σ : Bool) : link p q c (x, k, σ) = (x, k, !σ) := by
  unfold link
  rcases hb : (c k).2 with _ | b
  · simp
  · have h1 : x ≠ p b := fun hx => h ⟨b, hb, Or.inl hx⟩
    have h2 : x ≠ q b := fun hx => h ⟨b, hb, Or.inr hx⟩
    simp [h1, h2]

open scoped Classical in
theorem link_p (c : Conf V B T) {k : T} {b : B} (h : (c k).2 = some b) (σ : Bool) :
    link p q c (p b, k, σ) = (q b, k, if (p b ∈ (c k).1 ↔ q b ∈ (c k).1) then σ else !σ) := by
  simp [link, h]

open scoped Classical in
theorem link_q (hpq : ∀ b, p b ≠ q b) (c : Conf V B T) {k : T} {b : B} (h : (c k).2 = some b)
    (σ : Bool) :
    link p q c (q b, k, σ) = (p b, k, if (p b ∈ (c k).1 ↔ q b ∈ (c k).1) then σ else !σ) := by
  simp [link, h, (hpq b).symm]

theorem link_step (hpq : ∀ b, p b ≠ q b) (c : Conf V B T) (e : HalfEdge V T) :
    (link p q c e).2.1 = e.2.1 := by
  obtain ⟨x, k, σ⟩ := e
  by_cases ht : Touch p q (c k).2 x
  · obtain ⟨b, hb, rfl | rfl⟩ := ht
    · rw [link_p c hb]
    · rw [link_q hpq c hb]
  · rw [link_of_not_touch c ht]

theorem link_link (hpq : ∀ b, p b ≠ q b) (c : Conf V B T) (e : HalfEdge V T) :
    link p q c (link p q c e) = e := by
  obtain ⟨x, k, σ⟩ := e
  by_cases ht : Touch p q (c k).2 x
  · obtain ⟨b, hb, rfl | rfl⟩ := ht
    · rw [link_p c hb, link_q hpq c hb]
      split_ifs <;> simp
    · rw [link_q hpq c hb, link_p c hb]
      split_ifs <;> simp
  · rw [link_of_not_touch c ht, link_of_not_touch c ht, Bool.not_not]

theorem link_ne (hpq : ∀ b, p b ≠ q b) (c : Conf V B T) (e : HalfEdge V T) :
    link p q c e ≠ e := by
  obtain ⟨x, k, σ⟩ := e
  by_cases ht : Touch p q (c k).2 x
  · obtain ⟨b, hb, rfl | rfl⟩ := ht
    · rw [link_p c hb]
      exact fun h => hpq b (congrArg Prod.fst h).symm
    · rw [link_q hpq c hb]
      exact fun h => hpq b (congrArg Prod.fst h)
  · rw [link_of_not_touch c ht]
    simp

theorem in_link (hpq : ∀ b, p b ≠ q b) {c : Conf V B T} (hc : Consistent p q S c)
    (e : HalfEdge V T) : In S c (link p q c e) ↔ In S c e := by
  obtain ⟨x, k, σ⟩ := e
  by_cases ht : Touch p q (c k).2 x
  · obtain ⟨b, hb, hx⟩ := ht
    have h1 := hc.touched (x := p b) ⟨b, hb, Or.inl rfl⟩
    have h2 := hc.touched (x := q b) ⟨b, hb, Or.inr rfl⟩
    rcases hx with rfl | rfl
    · rw [link_p c hb]
      split_ifs with h3 <;> cases σ <;> simp [In, h1, h2] <;> tauto
    · rw [link_q hpq c hb]
      split_ifs with h3 <;> cases σ <;> simp [In, h1, h2] <;> tauto
  · have h1 := hc.not_touched ht
    rw [link_of_not_touch c ht]
    cases σ <;> simp [In, h1]

theorem Sub.hop_eq {γ c : Conf V B T} (h : Sub p q γ c) {k : T} {b : B}
    (hb : (γ k).2 = some b) : (c k).2 = some b := by
  rcases (h k).2 with h1 | ⟨h1, _⟩
  · exact h1.symm.trans hb
  · exact absurd (h1.symm.trans hb) (by simp)

theorem link_congr (hpq : ∀ b, p b ≠ q b) {γ c : Conf V B T} (hγ : Consistent p q S γ)
    (hc : Consistent p q S c) (h : Sub p q γ c) {e : HalfEdge V T} (he : In S γ e) :
    link p q γ e = link p q c e := by
  obtain ⟨x, k, σ⟩ := e
  obtain ⟨hsub, hhop⟩ := h k
  rcases hhop with hhop | ⟨hnone, hhop⟩
  · by_cases ht : Touch p q (c k).2 x
    · obtain ⟨b, hb, hx⟩ := ht
      have hb' : (γ k).2 = some b := hhop.trans hb
      have hP : ∀ y, y = p b ∨ y = q b → (y ∈ (γ k).1 ↔ y ∈ (c k).1) := fun y hy => by
        have h1 := hc.touched (x := y) ⟨b, hb, hy⟩
        have h2 := hγ.touched (x := y) ⟨b, hb', hy⟩
        have h3 : y ∈ (γ k).1 → y ∈ (c k).1 := fun hh => hsub hh
        have h4 : y ∈ (γ (S k)).1 → y ∈ (c (S k)).1 := fun hh => (h (S k)).1 hh
        tauto
      have h1 := hP _ (Or.inl rfl)
      have h2 := hP _ (Or.inr rfl)
      rcases hx with rfl | rfl
      · rw [link_p c hb, link_p γ hb']
        split_ifs <;> first | rfl | (exfalso; tauto)
      · rw [link_q hpq c hb, link_q hpq γ hb']
        split_ifs <;> first | rfl | (exfalso; tauto)
    · rw [link_of_not_touch c ht, link_of_not_touch γ (by rwa [hhop])]
  · have ht' : ¬ Touch p q (γ k).2 x := by simp [Touch, hnone]
    have hx : x ∈ (γ k).1 := by
      cases σ
      · simpa [In] using he
      · exact (hγ.not_touched ht').1 (by simpa [In] using he)
    rw [link_of_not_touch c (hhop x hx), link_of_not_touch γ ht']

theorem Conn.refl (c : Conf V B T) (e : HalfEdge V T) : Conn p q S c e e := Relation.EqvGen.refl _

theorem Conn.symm {c : Conf V B T} {e e' : HalfEdge V T} (h : Conn p q S c e e') :
    Conn p q S c e' e := Relation.EqvGen.symm _ _ h

theorem Conn.trans {c : Conf V B T} {e e' e'' : HalfEdge V T} (h : Conn p q S c e e')
    (h' : Conn p q S c e' e'') : Conn p q S c e e'' := Relation.EqvGen.trans _ _ _ h h'

theorem conn_link (c : Conf V B T) (e : HalfEdge V T) : Conn p q S c e (link p q c e) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

theorem conn_turn (c : Conf V B T) (e : HalfEdge V T) : Conn p q S c e (turn S e) :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

/-- A set which is closed under `link` and `turn` contains with each half-edge its loop. -/
theorem Conn.mem_iff {c : Conf V B T} {P : HalfEdge V T → Prop}
    (h1 : ∀ e, P (link p q c e) ↔ P e) (h2 : ∀ e, P (turn S e) ↔ P e) {e e' : HalfEdge V T}
    (h : Conn p q S c e e') : P e ↔ P e' := by
  induction h with
  | rel e e' h =>
    rcases h with rfl | rfl
    · exact (h1 e).symm
    · exact (h2 e).symm
  | refl e => rfl
  | symm e e' _ ih => exact ih.symm
  | trans e e' e'' _ _ ih ih' => exact ih.trans ih'

theorem Conn.in_iff (hpq : ∀ b, p b ≠ q b) {c : Conf V B T} (hc : Consistent p q S c)
    {e e' : HalfEdge V T} (h : Conn p q S c e e') : In S c e ↔ In S c e' :=
  h.mem_iff (in_link hpq hc) (in_turn c)

theorem conn_transfer (hpq : ∀ b, p b ≠ q b) {γ c : Conf V B T} (hγ : Consistent p q S γ)
    (hc : Consistent p q S c) (hsub : Sub p q γ c) {e e' : HalfEdge V T}
    (h : Conn p q S c e e') :
    (In S γ e ↔ In S γ e') ∧ (In S γ e → Conn p q S γ e e') := by
  induction h with
  | rel e e' h =>
    rcases h with rfl | rfl
    · refine ⟨⟨fun he => ?_, fun he => ?_⟩, fun he => ?_⟩
      · rw [← link_congr hpq hγ hc hsub he]
        exact (in_link hpq hγ e).2 he
      · have h1 := link_congr hpq hγ hc hsub he
        rw [link_link hpq] at h1
        rw [← h1]
        exact (in_link hpq hγ _).2 he
      · rw [← link_congr hpq hγ hc hsub he]
        exact conn_link γ e
    · exact ⟨(in_turn γ e).symm, fun _ => conn_turn γ e⟩
  | refl e => exact ⟨Iff.rfl, fun _ => Conn.refl γ e⟩
  | symm e e' _ ih => exact ⟨ih.1.symm, fun he => (ih.2 (ih.1.2 he)).symm⟩
  | trans e e' e'' _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun he => (ih.2 he).trans (ih'.2 (ih.1.1 he))⟩

theorem conn_of_sub (hpq : ∀ b, p b ≠ q b) {γ c : Conf V B T} (hγ : Consistent p q S γ)
    (hc : Consistent p q S c) (hsub : Sub p q γ c) {e e' : HalfEdge V T} (he : In S γ e)
    (h : Conn p q S γ e e') : Conn p q S c e e' := by
  induction h with
  | rel e e' h =>
    rcases h with rfl | rfl
    · rw [link_congr hpq hγ hc hsub he]
      exact conn_link c e
    · exact conn_turn c e
  | refl e => exact Conn.refl c e
  | symm e e' h ih => exact (ih ((Conn.in_iff hpq hγ h).2 he)).symm
  | trans e e' e'' h _ ih ih' => exact (ih he).trans (ih' ((Conn.in_iff hpq hγ h).1 he))

theorem side_unique {c : Conf V B T} (hc : Consistent p q S c) {k : T} {x : V}
    (h : Touch p q (c k).2 x) {σ σ' : Bool} (h1 : In S c (x, k, σ)) (h2 : In S c (x, k, σ')) :
    σ = σ' := by
  have := hc.touched h
  cases σ <;> cases σ' <;> simp_all [In]

theorem exists_side {c : Conf V B T} (hc : Consistent p q S c) {k : T} {x : V}
    (h : Touch p q (c k).2 x) : ∃ σ, In S c (x, k, σ) := by
  have := hc.touched h
  by_cases hx : x ∈ (c k).1
  · exact ⟨false, by simpa [In] using hx⟩
  · exact ⟨true, by simpa [In] using this.2 hx⟩

/-- The two odd ends at a hop belong to the same loop. -/
theorem conn_of_touch (hpq : ∀ b, p b ≠ q b) {c : Conf V B T} (hc : Consistent p q S c) {k : T}
    {x x' : V} (h : Touch p q (c k).2 x) (h' : Touch p q (c k).2 x') {σ σ' : Bool}
    (h1 : In S c (x, k, σ)) (h2 : In S c (x', k, σ')) : Conn p q S c (x, k, σ) (x', k, σ') := by
  by_cases hx : x = x'
  · subst hx
    rw [side_unique hc h h1 h2]
    exact Conn.refl _ _
  · have h3 := conn_link (p := p) (q := q) (S := S) c (x, k, σ)
    have h4 : ∃ σ'', link p q c (x, k, σ) = (x', k, σ'') := by
      obtain ⟨b, hb, hxb⟩ := h
      obtain ⟨b', hb', hxb'⟩ := h'
      obtain rfl : b = b' := Option.some_injective _ (hb.symm.trans hb')
      rcases hxb with rfl | rfl <;> rcases hxb' with rfl | rfl
      · exact absurd rfl hx
      · exact ⟨_, link_p c hb σ⟩
      · exact ⟨_, link_q hpq c hb σ⟩
      · exact absurd rfl hx
    obtain ⟨σ'', h4⟩ := h4
    rw [h4] at h3
    rwa [side_unique hc h' ((h3.in_iff hpq hc).1 h1) h2] at h3

end Basic

section Loops

variable {V B T : Type*} {p q : B → V} {S : Equiv.Perm T} [Fintype V]

variable (p q S) in
open scoped Classical in
/-- The loop of the half-edge `e`, as a configuration. -/
noncomputable def res (c : Conf V B T) (e : HalfEdge V T) : Conf V B T := fun k =>
  (Finset.univ.filter fun x => Conn p q S c e (x, k, false),
    if ∃ x σ, Touch p q (c k).2 x ∧ Conn p q S c e (x, k, σ) then (c k).2 else none)

theorem in_res (c : Conf V B T) (e e' : HalfEdge V T) :
    In S (res p q S c e) e' ↔ Conn p q S c e e' := by
  obtain ⟨x, k, σ⟩ := e'
  cases σ
  · simp [In, res]
  · have h := conn_turn (p := p) (q := q) (S := S) c (x, k, true)
    simp only [In, res, turn, ite_true, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨fun h1 => h1.trans h.symm, fun h1 => h1.trans h⟩

theorem res_congr {c : Conf V B T} {e e' : HalfEdge V T} (h : Conn p q S c e e') :
    res p q S c e = res p q S c e' := by
  have h1 : Conn p q S c e = Conn p q S c e' :=
    funext fun e'' => propext ⟨fun h2 => h.symm.trans h2, fun h2 => h.trans h2⟩
  unfold res
  rw [h1]

theorem touch_res {c : Conf V B T} (hpq : ∀ b, p b ≠ q b)
    {e : HalfEdge V T} (k : T) (x : V) :
    Touch p q (res p q S c e k).2 x ↔ Touch p q (c k).2 x ∧ ∃ σ, Conn p q S c e (x, k, σ) := by
  constructor
  · intro h
    by_cases h1 : ∃ x σ, Touch p q (c k).2 x ∧ Conn p q S c e (x, k, σ)
    · have h2 : (res p q S c e k).2 = (c k).2 := by simp only [res]; exact ite_eq_left h1
      rw [h2] at h
      refine ⟨h, ?_⟩
      obtain ⟨y, σ, hy, hconn⟩ := h1
      by_cases hyx : y = x
      · exact ⟨σ, hyx ▸ hconn⟩
      · obtain ⟨b, hb, hxb⟩ := h
        obtain ⟨b', hb', hyb⟩ := hy
        obtain rfl : b = b' := Option.some_injective _ (hb.symm.trans hb')
        have h3 := hconn.trans (conn_link c (y, k, σ))
        rcases hyb with rfl | rfl <;> rcases hxb with rfl | rfl
        · exact absurd rfl hyx
        · rw [link_p c hb] at h3
          exact ⟨_, h3⟩
        · rw [link_q hpq c hb] at h3
          exact ⟨_, h3⟩
        · exact absurd rfl hyx
    · have h2 : (res p q S c e k).2 = none := by simp only [res]; exact ite_eq_right h1
      rw [h2] at h
      obtain ⟨b, hb, _⟩ := h
      exact absurd hb (by simp)
  · rintro ⟨h, σ, hσ⟩
    have h2 : (res p q S c e k).2 = (c k).2 := by simp only [res]; exact ite_eq_left ⟨x, σ, h, hσ⟩
    rwa [h2]

theorem res_consistent (hpq : ∀ b, p b ≠ q b) {c : Conf V B T} (hc : Consistent p q S c)
    {e : HalfEdge V T} (he : In S c e) : Consistent p q S (res p q S c e) := by
  intro k x
  have h1 : x ∈ (res p q S c e (S k)).1 ↔ Conn p q S c e (x, k, true) := in_res c e (x, k, true)
  have h2 : x ∈ (res p q S c e k).1 ↔ Conn p q S c e (x, k, false) := in_res c e (x, k, false)
  rw [h1, h2, touch_res hpq]
  by_cases ht : Touch p q (c k).2 x
  · have h3 : ¬ (Conn p q S c e (x, k, true) ∧ Conn p q S c e (x, k, false)) := fun ⟨h4, h5⟩ =>
      absurd (side_unique hc ht ((h4.in_iff hpq hc).1 he) ((h5.in_iff hpq hc).1 he)) (by simp)
    simp only [Bool.exists_bool, ht, true_and]
    tauto
  · have h4 := conn_link (p := p) (q := q) (S := S) c (x, k, false)
    rw [link_of_not_touch c ht] at h4
    simp only [ht, false_and, not_false_eq_true, iff_true]
    exact ⟨fun h5 => h5.trans h4.symm, fun h5 => h5.trans h4⟩

theorem res_sub (hpq : ∀ b, p b ≠ q b) {c : Conf V B T} (hc : Consistent p q S c)
    {e : HalfEdge V T} (he : In S c e) : Sub p q (res p q S c e) c := by
  intro k
  have h2 : ∀ x, x ∈ (res p q S c e k).1 ↔ Conn p q S c e (x, k, false) :=
    fun x => in_res c e (x, k, false)
  refine ⟨fun x hx => (((h2 x).1 hx).in_iff hpq hc).1 he, ?_⟩
  by_cases h1 : ∃ x σ, Touch p q (c k).2 x ∧ Conn p q S c e (x, k, σ)
  · left
    simp only [res]
    exact ite_eq_left h1
  · right
    refine ⟨by simp only [res]; exact ite_eq_right h1, fun x hx ht => h1 ⟨x, false, ht, (h2 x).1 hx⟩⟩

theorem res_conn (hpq : ∀ b, p b ≠ q b) {c : Conf V B T} (hc : Consistent p q S c)
    {e : HalfEdge V T} (he : In S c e) (e₁ e₂ : HalfEdge V T) (h1 : In S (res p q S c e) e₁)
    (h2 : In S (res p q S c e) e₂) : Conn p q S (res p q S c e) e₁ e₂ :=
  (conn_transfer hpq (res_consistent hpq hc he) hc (res_sub hpq hc he)
    (((in_res c e e₁).1 h1).symm.trans ((in_res c e e₂).1 h2))).2 h1

/-- A connected part of `c` is the loop of each of its half-edges. -/
theorem eq_res (hpq : ∀ b, p b ≠ q b) {c γ : Conf V B T} (hc : Consistent p q S c)
    (hγ : Consistent p q S γ) (hconn : ∀ e e', In S γ e → In S γ e' → Conn p q S γ e e')
    (hsub : Sub p q γ c) {e : HalfEdge V T} (he : In S γ e) : γ = res p q S c e := by
  have hin : ∀ e', In S γ e' ↔ Conn p q S c e e' := fun e' =>
    ⟨fun h => conn_of_sub hpq hγ hc hsub he (hconn e e' he h),
      fun h => (conn_transfer hpq hγ hc hsub h).1.1 he⟩
  funext k
  refine Prod.ext ?_ ?_
  · ext x
    exact (hin (x, k, false)).trans (in_res c e (x, k, false)).symm
  · rcases (hsub k).2 with h | ⟨h, h'⟩
    · by_cases h1 : ∃ x σ, Touch p q (c k).2 x ∧ Conn p q S c e (x, k, σ)
      · rw [h]
        simp only [res]
        exact (ite_eq_left h1).symm
      · have h2 : (res p q S c e k).2 = none := by simp only [res]; exact ite_eq_right h1
        rw [h2]
        by_contra h3
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h3
        have ht : Touch p q (γ k).2 (p b) := ⟨b, hb, Or.inl rfl⟩
        obtain ⟨σ, hσ⟩ := exists_side hγ ht
        exact h1 ⟨p b, σ, h ▸ ht, (hin _).1 hσ⟩
    · have h1 : ¬ ∃ x σ, Touch p q (c k).2 x ∧ Conn p q S c e (x, k, σ) := by
        rintro ⟨x, σ, ht, hx⟩
        have ht' : ¬ Touch p q (γ k).2 x := by simp [Touch, h]
        have h2 := (hin _).2 hx
        refine h' x ?_ ht
        cases σ
        · simpa [In] using h2
        · exact (hγ.not_touched ht').1 (by simpa [In] using h2)
      rw [h]
      simp only [res]
      exact (ite_eq_right h1).symm

variable [Fintype T]

theorem IsLoop.exists_in {pl : B → Prop} {γ : Conf V B T} (h : IsLoop p q S pl γ) :
    ∃ k b, (γ k).2 = some b ∧ pl b := by
  classical
  obtain ⟨k, hk⟩ := Finset.card_pos.1 h.2.2.pos
  obtain ⟨b, hb⟩ := (Finset.mem_filter.1 hk).2
  exact ⟨k, b, hb⟩

open scoped Classical in
/-- The sign of a configuration is the product of the signs of its loops. -/
theorem sign_eq [Fintype B] (hpq : ∀ b, p b ≠ q b) (pl : B → Prop) {c : Conf V B T}
    (hc : Consistent p q S c) :
    (-1 : ℂ) ^ planeHops pl c = (-1) ^ ((loops p q S pl).filter fun γ => Sub p q γ c).card := by
  have hanchor : ∀ k, (c k).2 ≠ none → ∃ e : HalfEdge V T, e.2.1 = k ∧ Touch p q (c k).2 e.1 ∧
      In S c e := fun k hk => by
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hk
    have ht : Touch p q (c k).2 (p b) := ⟨b, hb, Or.inl rfl⟩
    obtain ⟨σ, hσ⟩ := exists_side hc ht
    exact ⟨(p b, k, σ), rfl, ht, hσ⟩
  let f : T → Conf V B T := fun k =>
    if hk : (c k).2 ≠ none then res p q S c (hanchor k hk).choose else c
  have hf : ∀ k, (c k).2 ≠ none → ∀ x σ, Touch p q (c k).2 x → In S c (x, k, σ) →
      f k = res p q S c (x, k, σ) := fun k hk x σ ht hσ => by
    have h1 : f k = res p q S c (hanchor k hk).choose := dite_eq_left hk
    obtain ⟨h2, h3, h4⟩ := (hanchor k hk).choose_spec
    rw [h1]
    refine res_congr ?_
    revert h2 h3 h4
    generalize (hanchor k hk).choose = e₀
    obtain ⟨y, k', σ'⟩ := e₀
    intro h2 h3 h4
    obtain rfl : k = k' := h2.symm
    exact conn_of_touch hpq hc h3 ht h4 hσ
  set P := Finset.univ.filter fun k => ∃ b, (c k).2 = some b ∧ pl b with hP
  have hP0 : ∀ k ∈ P, (c k).2 ≠ none := fun k hk => by
    obtain ⟨b, hb, _⟩ := (Finset.mem_filter.1 hk).2
    simp [hb]
  have hfiber : ∀ k₀ ∈ P, (P.filter fun k => f k = f k₀).card = planeHops pl (f k₀) := by
    intro k₀ hk₀
    obtain ⟨⟨x₀, k', σ₀⟩, hk', ht₀, hin₀⟩ := hanchor k₀ (hP0 k₀ hk₀)
    obtain rfl : k₀ = k' := hk'.symm
    rw [hf _ (hP0 _ hk₀) x₀ σ₀ ht₀ hin₀, planeHops]
    congr 1
    ext k
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨b, hb, hplb⟩, hk⟩
      have hne : (c k).2 ≠ none := by simp [hb]
      have ht : Touch p q (c k).2 (p b) := ⟨b, hb, Or.inl rfl⟩
      obtain ⟨σ, hσ⟩ := exists_side hc ht
      rw [hf k hne _ σ ht hσ] at hk
      have h1 : Touch p q (res p q S c (p b, k, σ) k).2 (p b) :=
        (touch_res hpq k (p b)).2 ⟨ht, σ, Conn.refl _ _⟩
      obtain ⟨b', hb', _⟩ := h1
      refine ⟨b, ?_, hplb⟩
      rw [← hk, hb', ← (res_sub hpq hc hσ).hop_eq hb', hb]
    · rintro ⟨b, hb, hplb⟩
      have h3 : (c k).2 = some b := (res_sub hpq hc hin₀).hop_eq hb
      refine ⟨⟨b, h3, hplb⟩, ?_⟩
      have h4 : Touch p q (res p q S c (x₀, k₀, σ₀) k).2 (p b) := ⟨b, hb, Or.inl rfl⟩
      obtain ⟨ht, σ, hσ⟩ := (touch_res hpq k (p b)).1 h4
      rw [hf k (by simp [h3]) _ σ ht ((hσ.in_iff hpq hc).1 hin₀)]
      exact (res_congr hσ).symm
  have hloops : (loops p q S pl).filter (fun γ => Sub p q γ c) =
      (P.image f).filter fun γ => Odd (planeHops pl γ) := by
    ext γ
    simp only [loops, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hγ, hsub⟩
      obtain ⟨k, b, hb, hplb⟩ := hγ.exists_in
      have h1 : (c k).2 = some b := hsub.hop_eq hb
      have ht : Touch p q (γ k).2 (p b) := ⟨b, hb, Or.inl rfl⟩
      obtain ⟨σ, hσ⟩ := exists_side hγ.1 ht
      have h3 := eq_res hpq hc hγ.1 hγ.2.1 hsub hσ
      refine ⟨⟨k, ?_, ?_⟩, hγ.2.2⟩
      · rw [hP]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b, h1, hplb⟩
      · have h4 : In S c (p b, k, σ) := (conn_of_sub hpq hγ.1 hc hsub hσ (Conn.refl _ _)).in_iff
          hpq hc |>.1 (by
            cases σ
            · exact (hsub k).1 hσ
            · exact (hsub (S k)).1 hσ)
        rw [hf k (by simp [h1]) _ σ ⟨b, h1, Or.inl rfl⟩ h4]
        exact h3.symm
    · rintro ⟨⟨k, hk, rfl⟩, hodd⟩
      obtain ⟨⟨x₀, k', σ₀⟩, hk', ht₀, hin₀⟩ := hanchor k (hP0 k hk)
      obtain rfl : k = k' := hk'.symm
      rw [hf _ (hP0 _ hk) x₀ σ₀ ht₀ hin₀] at hodd ⊢
      exact ⟨⟨res_consistent hpq hc hin₀, res_conn hpq hc hin₀, hodd⟩, res_sub hpq hc hin₀⟩
  have h1 : (-1 : ℂ) ^ planeHops pl c = ∏ k ∈ P, (-1 : ℂ) := by rw [Finset.prod_const]; rfl
  clear_value P
  rw [h1, hloops, ← Finset.prod_const, Finset.prod_filter,
    ← Finset.prod_fiberwise_of_maps_to (g := f) (t := P.image f)
      fun k hk => Finset.mem_image_of_mem f hk]
  refine Finset.prod_congr rfl fun γ hγ => ?_
  obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.1 hγ
  rw [Finset.prod_const, hfiber k₀ hk₀]
  split_ifs with hodd
  · exact hodd.neg_one_pow
  · exact (Nat.not_odd_iff_even.1 hodd).neg_one_pow

/-- Different loops of a configuration are disjoint. -/
theorem disjoint_of_ne (hpq : ∀ b, p b ≠ q b) {pl : B → Prop} {c γ γ' : Conf V B T}
    (hc : Consistent p q S c) (hγ : IsLoop p q S pl γ) (hγ' : IsLoop p q S pl γ')
    (h : Sub p q γ c) (h' : Sub p q γ' c) (hne : γ ≠ γ') (k : T) :
    Disjoint (γ k).1 (γ' k).1 ∧ ((γ k).2 = none ∨ (γ' k).2 = none) := by
  have key : ∀ e, In S γ e → ¬ In S γ' e := fun e h1 h2 =>
    hne ((eq_res hpq hc hγ.1 hγ.2.1 h h1).trans (eq_res hpq hc hγ'.1 hγ'.2.1 h' h2).symm)
  constructor
  · rw [Finset.disjoint_left]
    exact fun x h1 h2 => key (x, k, false) h1 h2
  · by_contra hcon
    push Not at hcon
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hcon.1
    obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.1 hcon.2
    have h1 : (c k).2 = some b := h.hop_eq hb
    have h2 : (c k).2 = some b' := h'.hop_eq hb'
    obtain rfl : b = b' := Option.some_injective _ (h1.symm.trans h2)
    have ht : Touch p q (γ k).2 (p b) := ⟨b, hb, Or.inl rfl⟩
    have ht' : Touch p q (γ' k).2 (p b) := ⟨b, hb', Or.inl rfl⟩
    have hct : Touch p q (c k).2 (p b) := ⟨b, h1, Or.inl rfl⟩
    obtain ⟨σ, hσ⟩ := exists_side hγ.1 ht
    obtain ⟨σ', hσ'⟩ := exists_side hγ'.1 ht'
    have hup : ∀ {γ : Conf V B T}, Sub p q γ c → ∀ {σ}, In S γ (p b, k, σ) →
        In S c (p b, k, σ) := fun {γ} hs {σ} hi => by
      cases σ
      · exact (hs k).1 hi
      · exact (hs (S k)).1 hi
    obtain rfl := side_unique hc hct (hup h hσ) (hup h' hσ')
    exact key _ hσ hσ'

end Loops

end MeissnerFlux.Loops
