-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.LoopsComb

/-!
# The sum over the winding loops

We follow each loop from a hop on the plane. The walk `walk γ s₀ i` gives the ends at which the
loop enters its `i`-th space-time cell.
-/

@[expose] public section

namespace MeissnerFlux.Loops

variable {V B T : Type*} {p q : B → V} {S : Equiv.Perm T}

/-! ### The walk along a loop -/

variable (p q S) in
/-- One step of the walk: to the other end of the cell and over the link. -/
noncomputable def walkStep (γ : Conf V B T) (e : HalfEdge V T) : HalfEdge V T :=
  link p q γ (turn S e)

variable (p q S) in
/-- The walk from `s₀`. -/
noncomputable def walk (γ : Conf V B T) (s₀ : HalfEdge V T) (i : ℕ) : HalfEdge V T :=
  (walkStep p q S γ)^[i] s₀

theorem walk_zero (γ : Conf V B T) (s₀ : HalfEdge V T) : walk p q S γ s₀ 0 = s₀ := rfl

theorem walk_succ (γ : Conf V B T) (s₀ : HalfEdge V T) (i : ℕ) :
    walk p q S γ s₀ (i + 1) = link p q γ (turn S (walk p q S γ s₀ i)) :=
  Function.iterate_succ_apply' _ _ _

theorem walk_succ' (γ : Conf V B T) (s₀ : HalfEdge V T) (i : ℕ) :
    walk p q S γ s₀ (i + 1) = walk p q S γ (walkStep p q S γ s₀) i :=
  Function.iterate_succ_apply _ _ _

theorem walk_add (γ : Conf V B T) (s₀ : HalfEdge V T) (i j : ℕ) :
    walk p q S γ s₀ (i + j) = walk p q S γ (walk p q S γ s₀ j) i :=
  Function.iterate_add_apply _ _ _ _

theorem walkStep_injective (hpq : ∀ b, p b ≠ q b) (γ : Conf V B T) :
    Function.Injective (walkStep p q S γ) := fun e e' h => by
  have h1 := congrArg (fun e => turn S (link p q γ e)) h
  simpa only [walkStep, link_link hpq, turn_turn] using h1

theorem walk_injective (hpq : ∀ b, p b ≠ q b) (γ : Conf V B T) (i : ℕ) :
    Function.Injective fun s₀ => walk p q S γ s₀ i := (walkStep_injective hpq γ).iterate i

theorem walk_ne_turn_self (hpq : ∀ b, p b ≠ q b) (γ : Conf V B T) (i : ℕ) :
    ∀ s : HalfEdge V T, walk p q S γ s i ≠ turn S s := by
  induction i using Nat.twoStepInduction with
  | zero => exact fun s h => turn_ne s h.symm
  | one => exact fun s h => link_ne hpq γ (turn S s) h
  | more i ih _ =>
    intro s h
    rw [walk_succ, walk_succ'] at h
    have h1 := congrArg (fun e => turn S (link p q γ e)) h
    simp only [link_link hpq, turn_turn] at h1
    exact ih _ h1

/-- The walk never enters a cell at the end at which it leaves it at some other time. -/
theorem walk_ne_turn (hpq : ∀ b, p b ≠ q b) (γ : Conf V B T) (s₀ : HalfEdge V T) (i j : ℕ) :
    walk p q S γ s₀ i ≠ turn S (walk p q S γ s₀ j) := by
  rcases le_total j i with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [walk_add]
    exact walk_ne_turn_self hpq γ k _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    intro h1
    rw [walk_add] at h1
    have h2 := congrArg (turn S) h1
    rw [turn_turn] at h2
    exact walk_ne_turn_self hpq γ k _ h2.symm

theorem in_walk (hpq : ∀ b, p b ≠ q b) {γ : Conf V B T} (hγ : Consistent p q S γ)
    {s₀ : HalfEdge V T} (h : In S γ s₀) (i : ℕ) : In S γ (walk p q S γ s₀ i) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [walk_succ, in_link hpq hγ, in_turn]; exact ih

theorem walk_injOn (hpq : ∀ b, p b ≠ q b) {γ : Conf V B T} {s₀ : HalfEdge V T} {j : ℕ}
    (h : ∀ i, 0 < i → i ≤ j → walk p q S γ s₀ i ≠ s₀) :
    Set.InjOn (walk p q S γ s₀) (Finset.range (j + 1)) := by
  have key : ∀ i i', i < i' → i' ≤ j → walk p q S γ s₀ i ≠ walk p q S γ s₀ i' := by
    intro i i' hlt hle heq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    rw [walk_add] at heq
    exact h k (by omega) (by omega) (walk_injective hpq γ i heq).symm
  intro i hi i' hi' heq
  simp only [Finset.coe_range, Set.mem_Iio] at hi hi'
  rcases lt_trichotomy i i' with h1 | h1 | h1
  · exact absurd heq (key i i' h1 (by omega))
  · exact h1
  · exact absurd heq.symm (key i' i h1 (by omega))

/-- A closed walk visits the whole loop. -/
theorem in_iff_walk (hpq : ∀ b, p b ≠ q b) {γ : Conf V B T} (hγ : Consistent p q S γ)
    (hconn : ∀ e e', In S γ e → In S γ e' → Conn p q S γ e e') {s₀ : HalfEdge V T}
    (h₀ : In S γ s₀) {j : ℕ} (hclose : walk p q S γ s₀ (j + 1) = s₀) (e : HalfEdge V T) :
    In S γ e ↔ ∃ i < j + 1, e = walk p q S γ s₀ i ∨ e = turn S (walk p q S γ s₀ i) := by
  constructor
  · intro he
    let P : HalfEdge V T → Prop := fun e =>
      ∃ i < j + 1, e = walk p q S γ s₀ i ∨ e = turn S (walk p q S γ s₀ i)
    have h1 : ∀ e, P e → P (link p q γ e) := by
      rintro e ⟨i, hi, rfl | rfl⟩
      · rcases i with _ | i
        · refine ⟨j, by omega, Or.inr ?_⟩
          rw [walk_zero]
          nth_rw 1 [← hclose]
          rw [walk_succ, link_link hpq]
        · refine ⟨i, by omega, Or.inr ?_⟩
          rw [walk_succ, link_link hpq]
      · rw [← walk_succ]
        by_cases hij : i + 1 < j + 1
        · exact ⟨i + 1, hij, Or.inl rfl⟩
        · obtain rfl : i = j := by omega
          exact ⟨0, by omega, Or.inl hclose⟩
    have h2 : ∀ e, P e → P (turn S e) := by
      rintro e ⟨i, hi, rfl | rfl⟩
      · exact ⟨i, hi, Or.inr rfl⟩
      · exact ⟨i, hi, Or.inl (turn_turn _)⟩
    have h3 : P s₀ := ⟨0, by omega, Or.inl rfl⟩
    refine ((hconn s₀ e h₀ he).mem_iff (P := P) (fun e => ⟨fun h => ?_, h1 e⟩)
      (fun e => ⟨fun h => ?_, h2 e⟩)).1 h3
    · simpa only [link_link hpq] using h1 _ h
    · simpa only [turn_turn] using h2 _ h
  · rintro ⟨i, _, rfl | rfl⟩
    · exact in_walk hpq hγ h₀ i
    · exact (in_turn γ _).2 (in_walk hpq hγ h₀ i)

/-- A configuration is determined by its odd half-edges. -/
theorem ext_of_in
    (hinj : ∀ b b', (∀ x, (x = p b ∨ x = q b) ↔ (x = p b' ∨ x = q b')) → b = b')
    {γ γ' : Conf V B T} (hγ : Consistent p q S γ) (hγ' : Consistent p q S γ')
    (h : ∀ e, In S γ e ↔ In S γ' e) : γ = γ' := by
  have hA : ∀ k x, x ∈ (γ k).1 ↔ x ∈ (γ' k).1 := fun k x => h (x, k, false)
  have hT : ∀ k x, Touch p q (γ k).2 x ↔ Touch p q (γ' k).2 x := fun k x => by
    have h1 := hγ k x
    have h2 := hγ' k x
    rw [hA, hA] at h1
    tauto
  funext k
  refine Prod.ext (Finset.ext (hA k)) ?_
  rcases hb : (γ k).2 with _ | b <;> rcases hb' : (γ' k).2 with _ | b'
  · rfl
  · obtain ⟨b, h1, _⟩ := (hT k (p b')).2 ⟨b', hb', Or.inl rfl⟩
    simp [hb] at h1
  · obtain ⟨b', h1, _⟩ := (hT k (p b)).1 ⟨b, hb, Or.inl rfl⟩
    simp [hb'] at h1
  · refine congrArg some (hinj b b' fun x => ?_)
    have h1 := hT k x
    simpa [Touch, hb, hb'] using h1

/-! ### Sums over the half-edges of a loop -/

section Sums

variable [Fintype V] [Fintype T]

open scoped Classical in
/-- `1` if the hop at the step of `e` touches the cell of `e`. -/
noncomputable def touchCount (p q : B → V) (γ : Conf V B T) (e : HalfEdge V T) : ℕ :=
  if Touch p q (γ e.2.1).2 e.1 then 1 else 0

theorem touchCount_link (hpq : ∀ b, p b ≠ q b) (γ : Conf V B T) (e : HalfEdge V T) :
    touchCount p q γ (link p q γ e) = touchCount p q γ e := by
  obtain ⟨x, k, σ⟩ := e
  by_cases ht : Touch p q (γ k).2 x
  · obtain ⟨b, hb, hx⟩ := ht
    have h1 : Touch p q (γ k).2 (p b) := ⟨b, hb, Or.inl rfl⟩
    have h2 : Touch p q (γ k).2 (q b) := ⟨b, hb, Or.inr rfl⟩
    rcases hx with rfl | rfl
    · rw [link_p γ hb]; simp [touchCount, h1, h2]
    · rw [link_q hpq γ hb]; simp [touchCount, h1, h2]
  · rw [link_of_not_touch γ ht]; simp [touchCount]

open scoped Classical in
theorem sum_halfEdge (f : HalfEdge V T → ℕ) (γ : Conf V B T) :
    ∑ e ∈ Finset.univ.filter (In S γ), f e =
      ∑ k, ((∑ x, if x ∈ (γ k).1 then f (x, k, false) else 0) +
        ∑ x, if x ∈ (γ (S k)).1 then f (x, k, true) else 0) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
  simp [In, add_comm]

open scoped Classical in
theorem card_halfEdge (γ : Conf V B T) :
    (Finset.univ.filter (In S γ)).card = 2 * size γ := by
  rw [Finset.card_eq_sum_ones, sum_halfEdge]
  simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_add_distrib, size]
  rw [Equiv.sum_comp S fun k => (γ k).1.card, two_mul]

open scoped Classical in
theorem sum_touchCount (hpq : ∀ b, p b ≠ q b) {γ : Conf V B T} (hγ : Consistent p q S γ) :
    ∑ e ∈ Finset.univ.filter (In S γ), touchCount p q γ e = 2 * hops γ := by
  rw [sum_halfEdge, hops, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  have h1 : ∀ x, ((if x ∈ (γ k).1 then touchCount p q γ (x, k, false) else 0) +
      if x ∈ (γ (S k)).1 then touchCount p q γ (x, k, true) else 0) =
        if Touch p q (γ k).2 x then 1 else 0 := by
    intro x
    by_cases ht : Touch p q (γ k).2 x
    · have h2 := hγ.touched ht
      by_cases hx : x ∈ (γ k).1 <;> simp [touchCount, ht, h2, hx]
    · simp [touchCount, ht]
  rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.card_filter]
  rcases hb : (γ k).2 with _ | b
  · simp [Touch]
  · have h2 : (Finset.univ.filter fun x => Touch p q (some b) x) = {p b, q b} := by
      ext x
      simp [Touch]
    rw [h2, Finset.card_pair (hpq b)]
    simp

open scoped Classical in
/-- The sum over a loop as a sum over the walk. -/
theorem sum_loop (hpq : ∀ b, p b ≠ q b) {γ : Conf V B T} (hγ : Consistent p q S γ)
    (hconn : ∀ e e', In S γ e → In S γ e' → Conn p q S γ e e') {s₀ : HalfEdge V T}
    (h₀ : In S γ s₀) {j : ℕ} (hclose : walk p q S γ s₀ (j + 1) = s₀)
    (hfirst : ∀ i, 0 < i → i ≤ j → walk p q S γ s₀ i ≠ s₀) (f : HalfEdge V T → ℕ)
    (hf : ∀ e, f (link p q γ e) = f e) :
    ∑ e ∈ Finset.univ.filter (In S γ), f e =
      2 * ∑ i ∈ Finset.range (j + 1), f (turn S (walk p q S γ s₀ i)) := by
  have hinj := walk_injOn hpq hfirst
  have h1 : Finset.univ.filter (In S γ) =
      (Finset.range (j + 1)).image (walk p q S γ s₀) ∪
        (Finset.range (j + 1)).image fun i => turn S (walk p q S γ s₀ i) := by
    ext e
    rw [Finset.mem_filter, in_iff_walk hpq hγ hconn h₀ hclose]
    simp only [Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl | rfl⟩
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨i, hi, Or.inl rfl⟩
      · exact ⟨i, hi, Or.inr rfl⟩
  have h2 : Disjoint ((Finset.range (j + 1)).image (walk p q S γ s₀))
      ((Finset.range (j + 1)).image fun i => turn S (walk p q S γ s₀ i)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨i', _, h3⟩ := Finset.mem_image.1 he'
    exact walk_ne_turn hpq γ s₀ i i' h3.symm
  have h3 : ∑ i ∈ Finset.range (j + 1), f (walk p q S γ s₀ i) =
      ∑ i ∈ Finset.range (j + 1), f (turn S (walk p q S γ s₀ i)) := by
    rw [Finset.sum_range_succ', walk_zero, Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [walk_succ, hf]
    · nth_rw 1 [← hclose]
      rw [walk_succ, hf]
  rw [h1, Finset.sum_union h2, Finset.sum_image hinj, Finset.sum_image, h3, two_mul]
  intro i hi i' hi' h4
  exact hinj hi hi' (by simpa only [turn_turn] using congrArg (turn S) h4)

end Sums

/-! ### The exploration of the loops -/

section Explore

variable [Fintype V] [Fintype T] [Fintype B]

/-- The factor for the unexplored part of the loops with `a` hops so far. -/
noncomputable def tailBound (r : ℝ) (ℓ a : ℕ) : ℝ := if a < ℓ then 2 * r ^ (ℓ - a) else 1

theorem tailBound_nonneg {r : ℝ} (hr : 0 ≤ r) (ℓ a : ℕ) : 0 ≤ tailBound r ℓ a := by
  unfold tailBound
  split_ifs <;> positivity

theorem tailBound_step {r : ℝ} (hr1 : r ≤ 1 / 2) (ℓ a : ℕ) :
    r * (tailBound r ℓ (a + 1) + if ℓ ≤ a + 1 then 1 else 0) ≤ tailBound r ℓ a := by
  unfold tailBound
  by_cases h1 : a + 1 < ℓ
  · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega),
      show ℓ - a = ℓ - (a + 1) + 1 by omega, pow_succ]
    exact le_of_eq (by ring)
  · rw [ite_eq_right h1, ite_eq_left (by omega)]
    by_cases h2 : a < ℓ
    · rw [ite_eq_left h2, show ℓ - a = 1 by omega]
      linarith
    · rw [ite_eq_right h2]
      linarith

open scoped Classical in
theorem explore (hpq : ∀ b, p b ≠ q b)
    (hinj : ∀ b b', (∀ x, (x = p b ∨ x = q b) ↔ (x = p b' ∨ x = q b')) → b = b')
    (pl : B → Prop) {D ℓ : ℕ}
    (hlong : ∀ γ : Conf V B T, IsLoop p q S pl γ → ℓ ≤ hops γ)
    (hdeg : ∀ x, (Finset.univ.filter fun b => x = p b ∨ x = q b).card ≤ D)
    {a z r : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hr : 0 ≤ r)
    (hr1 : r ≤ 1 / 2) (hstep : 2 * D * a * z ≤ r * (1 - z)) (k₀ : T) (b₀ : B) (σ₀ : Bool)
    (fuel : ℕ) : ∀ (j m : ℕ) (G : Finset (Conf V B T)) (s : HalfEdge V T),
    Fintype.card (HalfEdge V T) ≤ fuel + j →
    (∀ γ ∈ G, IsLoop p q S pl γ ∧ (γ k₀).2 = some b₀ ∧ In S γ (q b₀, k₀, σ₀)) →
    (∀ γ ∈ G, ∀ γ' ∈ G, ∀ i ≤ j,
      walk p q S γ (q b₀, k₀, σ₀) i = walk p q S γ' (q b₀, k₀, σ₀) i) →
    (∀ γ ∈ G, walk p q S γ (q b₀, k₀, σ₀) j = s) →
    (∀ γ ∈ G, ∀ i, 0 < i → i ≤ j → walk p q S γ (q b₀, k₀, σ₀) i ≠ (q b₀, k₀, σ₀)) →
    (∀ γ ∈ G, 1 + ∑ i ∈ Finset.range j,
      touchCount p q γ (turn S (walk p q S γ (q b₀, k₀, σ₀) i)) = m) →
    ∑ γ ∈ G, weight a z γ ≤
      a ^ m * z ^ j * (tailBound r ℓ m + if ℓ ≤ m ∧ s.1 = p b₀ then 1 else 0) := by
  have hrhs : ∀ (m j : ℕ) (s : HalfEdge V T), 0 ≤ a ^ m * z ^ j *
      (tailBound r ℓ m + if ℓ ≤ m ∧ s.1 = p b₀ then 1 else 0) := fun m j s => by
    have := tailBound_nonneg hr ℓ m
    split_ifs <;> positivity
  induction fuel with
  | zero =>
    intro j m G s hfuel h1 h2 h3 h4 h5
    rcases G.eq_empty_or_nonempty with rfl | ⟨γ, hγ⟩
    · simpa using hrhs m j s
    · exfalso
      have h6 := Finset.card_le_card_of_injOn (walk p q S γ (q b₀, k₀, σ₀))
        (s := Finset.range (j + 1)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        (walk_injOn hpq (h4 γ hγ))
      rw [Finset.card_range, Finset.card_univ] at h6
      omega
  | succ fuel ih =>
    intro j m G s hfuel h1 h2 h3 h4 h5
    set s₀ : HalfEdge V T := (q b₀, k₀, σ₀) with hs₀
    have hnext : ∀ γ ∈ G, walk p q S γ s₀ (j + 1) = link p q γ (turn S s) := fun γ hγ => by
      rw [walk_succ, h3 γ hγ]
    have hcell : (turn S s).1 = s.1 := by unfold turn; split_ifs <;> rfl
    by_cases hc : s.1 = p b₀ ∧ (turn S s).2.1 = k₀
    · -- all loops close at the next step
      have hclose : ∀ γ ∈ G, walk p q S γ s₀ (j + 1) = s₀ := by
        intro γ hγ
        obtain ⟨⟨hcons, _, _⟩, hb, hin⟩ := h1 γ hγ
        have h6 : In S γ (walk p q S γ s₀ (j + 1)) := in_walk hpq hcons hin _
        have h7 : turn S s = (p b₀, k₀, (turn S s).2.2) :=
          Prod.ext (hcell.trans hc.1) (Prod.ext hc.2 rfl)
        rw [hnext γ hγ, h7, link_p γ hb] at h6 ⊢
        rw [side_unique hcons ⟨b₀, hb, Or.inr rfl⟩ h6 hin]
      rcases G.eq_empty_or_nonempty with rfl | ⟨γ, hγ⟩
      · simpa using hrhs m j s
      obtain ⟨⟨hcons, hconn, hodd⟩, hb, hin⟩ := h1 γ hγ
      have huniq : G = {γ} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨hγ, fun γ' hγ' => ?_⟩
        obtain ⟨⟨hcons', hconn', _⟩, _, hin'⟩ := h1 γ' hγ'
        refine ext_of_in hinj hcons' hcons fun e => ?_
        rw [in_iff_walk hpq hcons' hconn' hin' (hclose γ' hγ'),
          in_iff_walk hpq hcons hconn hin (hclose γ hγ)]
        refine exists_congr fun i => and_congr_right fun hi => ?_
        rw [h2 γ' hγ' γ hγ i (by omega)]
      have hsize : size γ = j + 1 := by
        have h6 := sum_loop hpq hcons hconn hin (hclose γ hγ) (h4 γ hγ) (fun _ => 1)
          fun _ => rfl
        rw [← Finset.card_eq_sum_ones, card_halfEdge] at h6
        simpa using h6
      have hhops : hops γ = m := by
        have h6 := sum_loop hpq hcons hconn hin (hclose γ hγ) (h4 γ hγ) (touchCount p q γ)
          (touchCount_link hpq γ)
        rw [sum_touchCount hpq hcons, Finset.sum_range_succ, h3 γ hγ] at h6
        have h7 : touchCount p q γ (turn S s) = 1 := by
          rw [touchCount, hc.2, hcell, hc.1]
          exact ite_eq_left ⟨b₀, hb, Or.inl rfl⟩
        have h8 := h5 γ hγ
        omega
      have hm : ℓ ≤ m := hhops ▸ hlong γ ⟨hcons, hconn, hodd⟩
      rw [huniq, Finset.sum_singleton, weight, hsize, hhops, ite_eq_left ⟨hm, hc.1⟩, pow_succ,
        ← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := tailBound_nonneg hr ℓ m
      linarith
    · -- no loop closes at the next step
      set v := s.1 with hv
      set k' := (turn S s).2.1 with hk'
      set σ' := (turn S s).2.2 with hσ'
      have hturn : turn S s = (v, k', σ') := Prod.ext hcell rfl
      have hopen : ∀ γ ∈ G, walk p q S γ s₀ (j + 1) ≠ s₀ := by
        intro γ hγ h6
        obtain ⟨_, hb, _⟩ := h1 γ hγ
        rw [hnext γ hγ] at h6
        have h7 := congrArg (link p q γ) h6
        rw [link_link hpq, hs₀, link_q hpq γ hb, hturn] at h7
        exact hc ⟨congrArg Prod.fst h7, congrArg (fun e => e.2.1) h7⟩
      let other : B → V := fun b => if v = p b then q b else p b
      let H : Finset (HalfEdge V T) :=
        ((Finset.univ.filter fun b => v = p b ∨ v = q b) ×ˢ (Finset.univ : Finset Bool)).image
          fun bt => (other bt.1, k', bt.2)
      have hHcard : (H.card : ℝ) ≤ 2 * D := by
        have h6 : H.card ≤ D * 2 := by
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
          exact Nat.mul_le_mul_right 2 (hdeg v)
        have h7 : (H.card : ℝ) ≤ ((D * 2 : ℕ) : ℝ) := Nat.cast_le.2 h6
        push_cast at h7
        linarith
      have hHne : ∀ e ∈ H, e.1 ≠ v := by
        intro e he
        obtain ⟨⟨b, τ⟩, hbt, rfl⟩ := Finset.mem_image.1 he
        have h6 := (Finset.mem_filter.1 (Finset.mem_product.1 hbt).1).2
        simp only [other]
        split_ifs with h7
        · rw [h7]; exact (hpq b).symm
        · rw [h6.resolve_left h7]; exact hpq b
      have hnot : ∀ γ ∈ G, touchCount p q γ (turn S s) = 0 →
          walk p q S γ s₀ (j + 1) = (v, k', !σ') := by
        intro γ hγ h6
        have h7 : ¬ Touch p q (γ k').2 v := fun h => by
          rw [hturn, touchCount, ite_eq_left h] at h6
          exact one_ne_zero h6
        rw [hnext γ hγ, hturn, link_of_not_touch γ h7]
      have hyes : ∀ γ ∈ G, touchCount p q γ (turn S s) ≠ 0 →
          walk p q S γ s₀ (j + 1) ∈ H := by
        intro γ hγ h6
        have h7 : Touch p q (γ k').2 v := by
          by_contra h
          rw [hturn, touchCount, ite_eq_right h] at h6
          exact h6 rfl
        obtain ⟨b, hb, hvb⟩ := h7
        have h8 : ∃ τ, link p q γ (v, k', σ') = (other b, k', τ) := by
          by_cases h9 : v = p b
          · simp only [other, ite_eq_left h9]
            rw [h9]
            exact ⟨_, link_p γ hb σ'⟩
          · simp only [other, ite_eq_right h9]
            rw [hvb.resolve_left h9]
            exact ⟨_, link_q hpq γ hb σ'⟩
        obtain ⟨τ, h8⟩ := h8
        rw [hnext γ hγ, hturn, h8]
        exact Finset.mem_image.2 ⟨(b, τ), Finset.mem_product.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hvb⟩, Finset.mem_univ _⟩, rfl⟩
      have hvert : (v, k', !σ') ∉ H := fun h => hHne _ h rfl
      have hmaps : ∀ γ ∈ G, walk p q S γ s₀ (j + 1) ∈ insert (v, k', !σ') H := fun γ hγ => by
        by_cases h6 : touchCount p q γ (turn S s) = 0
        · rw [hnot γ hγ h6]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hyes γ hγ h6)
      -- the loops with a given next step
      have hsub : ∀ (e : HalfEdge V T) (m' : ℕ),
          (∀ γ ∈ G, walk p q S γ s₀ (j + 1) = e → touchCount p q γ (turn S s) + m = m') →
          ∑ γ ∈ G with walk p q S γ s₀ (j + 1) = e, weight a z γ ≤
            a ^ m' * z ^ (j + 1) * (tailBound r ℓ m' + if ℓ ≤ m' ∧ e.1 = p b₀ then 1 else 0) := by
        intro e m' hm'
        refine ih (j + 1) m' _ e (by omega) (fun γ hγ => h1 γ (Finset.mem_filter.1 hγ).1)
          (fun γ hγ γ' hγ' i hi => ?_) (fun γ hγ => (Finset.mem_filter.1 hγ).2)
          (fun γ hγ i hi0 hi => ?_) (fun γ hγ => ?_)
        · obtain ⟨hγ1, hγ2⟩ := Finset.mem_filter.1 hγ
          obtain ⟨hγ1', hγ2'⟩ := Finset.mem_filter.1 hγ'
          rcases Nat.lt_or_ge i (j + 1) with h6 | h6
          · exact h2 γ hγ1 γ' hγ1' i (by omega)
          · obtain rfl : i = j + 1 := by omega
            exact hγ2.trans hγ2'.symm
        · obtain ⟨hγ1, hγ2⟩ := Finset.mem_filter.1 hγ
          rcases Nat.lt_or_ge i (j + 1) with h6 | h6
          · exact h4 γ hγ1 i hi0 (by omega)
          · obtain rfl : i = j + 1 := by omega
            exact hopen γ hγ1
        · obtain ⟨hγ1, hγ2⟩ := Finset.mem_filter.1 hγ
          have h6 := h5 γ hγ1
          have h7 := hm' γ hγ1 hγ2
          rw [Finset.sum_range_succ, h3 γ hγ1]
          omega
      have htouch : ∀ γ ∈ G, touchCount p q γ (turn S s) = 0 ∨
          touchCount p q γ (turn S s) = 1 := fun γ _ => by
        unfold touchCount; split_ifs <;> simp
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_insert hvert]
      have hbd1 := hsub (v, k', !σ') m fun γ hγ h6 => by
        rcases htouch γ hγ with h7 | h7
        · omega
        · exact absurd (h6 ▸ hyes γ hγ (by omega)) hvert
      have hbd2 : ∀ e ∈ H, ∑ γ ∈ G with walk p q S γ s₀ (j + 1) = e, weight a z γ ≤
          a ^ (m + 1) * z ^ (j + 1) *
            (tailBound r ℓ (m + 1) + if ℓ ≤ m + 1 then 1 else 0) := by
        intro e he
        refine (hsub e (m + 1) fun γ hγ h6 => ?_).trans ?_
        · rcases htouch γ hγ with h7 | h7
          · have h8 := hnot γ hγ h7
            rw [h6] at h8
            exact absurd (h8 ▸ he) hvert
          · omega
        · refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
          split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; tauto)
      have hbd3 := Finset.sum_le_sum hbd2
      rw [Finset.sum_const, nsmul_eq_mul] at hbd3
      refine (add_le_add hbd1 hbd3).trans ?_
      set X := tailBound r ℓ (m + 1) + if ℓ ≤ m + 1 then (1 : ℝ) else 0 with hX
      have hX0 : 0 ≤ X := by
        have := tailBound_nonneg hr ℓ (m + 1)
        rw [hX]; split_ifs <;> positivity
      have hX1 : r * X ≤ tailBound r ℓ m := tailBound_step hr1 ℓ m
      set χ : ℝ := if ℓ ≤ m ∧ v = p b₀ then 1 else 0 with hχ
      have hχ0 : 0 ≤ χ := by rw [hχ]; split_ifs <;> positivity
      have hW : 0 ≤ a ^ m * z ^ j := by positivity
      have h8 : (H.card : ℝ) * (a * z * X) ≤ (1 - z) * tailBound r ℓ m := by
        calc (H.card : ℝ) * (a * z * X) ≤ 2 * D * (a * z * X) :=
              mul_le_mul_of_nonneg_right hHcard (by positivity)
          _ = 2 * D * a * z * X := by ring
          _ ≤ r * (1 - z) * X := mul_le_mul_of_nonneg_right hstep hX0
          _ = (1 - z) * (r * X) := by ring
          _ ≤ (1 - z) * tailBound r ℓ m := mul_le_mul_of_nonneg_left hX1 (by linarith)
      calc a ^ m * z ^ (j + 1) * (tailBound r ℓ m + χ) +
            H.card * (a ^ (m + 1) * z ^ (j + 1) * X)
          = a ^ m * z ^ j * (z * (tailBound r ℓ m + χ) + H.card * (a * z * X)) := by ring
        _ ≤ a ^ m * z ^ j * (tailBound r ℓ m + χ) := by
            refine mul_le_mul_of_nonneg_left ?_ hW
            nlinarith [mul_le_mul_of_nonneg_right hz1 hχ0]

open scoped Classical in
/-- The sum of the weights of the winding loops. We follow each loop from a hop on the plane. -/
theorem sum_weight_le (hpq : ∀ b, p b ≠ q b)
    (hinj : ∀ b b', (∀ x, (x = p b ∨ x = q b) ↔ (x = p b' ∨ x = q b')) → b = b')
    (pl : B → Prop) {D ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hlong : ∀ γ : Conf V B T, IsLoop p q S pl γ → ℓ ≤ hops γ)
    (hdeg : ∀ x, (Finset.univ.filter fun b => x = p b ∨ x = q b).card ≤ D)
    {a z r : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hr : 0 ≤ r)
    (hr1 : r ≤ 1 / 2) (hstep : 2 * D * a * z ≤ r * (1 - z)) :
    ∑ γ ∈ loops p q S pl, weight a z γ ≤
      (Finset.univ.filter pl).card * Fintype.card T * (4 * a * r ^ (ℓ - 1)) := by
  have hw : ∀ γ : Conf V B T, 0 ≤ weight a z γ := fun γ => by unfold weight; positivity
  have key : ∀ (b : B) (k : T) (σ : Bool), ∑ γ ∈ loops p q S pl with
      (γ k).2 = some b ∧ In S γ (q b, k, σ), weight a z γ ≤ 2 * a * r ^ (ℓ - 1) := by
    intro b k σ
    have h := explore hpq hinj pl hlong hdeg ha hz hz1 hr hr1 hstep k b σ
      (Fintype.card (HalfEdge V T)) 0 1
      ((loops p q S pl).filter fun γ => (γ k).2 = some b ∧ In S γ (q b, k, σ)) (q b, k, σ)
      le_rfl
      (fun γ hγ => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hγ
        exact ⟨(Finset.mem_filter.1 h1).2, h2⟩)
      (fun γ _ γ' _ i hi => by
        obtain rfl : i = 0 := by omega
        rfl)
      (fun γ _ => rfl) (fun γ _ i h0 h1 => by omega) (fun γ _ => by simp)
    refine h.trans (le_of_eq ?_)
    rw [tailBound, ite_eq_left (by omega), ite_eq_right (by omega)]
    ring
  calc ∑ γ ∈ loops p q S pl, weight a z γ
      ≤ ∑ γ ∈ loops p q S pl, ∑ b ∈ Finset.univ.filter pl, ∑ k : T, ∑ σ : Bool,
          if (γ k).2 = some b ∧ In S γ (q b, k, σ) then weight a z γ else 0 := by
        refine Finset.sum_le_sum fun γ hγ => ?_
        have hloop : IsLoop p q S pl γ := (Finset.mem_filter.1 hγ).2
        obtain ⟨k, b, hb, hplb⟩ := hloop.exists_in
        obtain ⟨σ, hσ⟩ := exists_side hloop.1 (x := q b) ⟨b, hb, Or.inr rfl⟩
        have h0 : ∀ b k σ, 0 ≤ if (γ k).2 = some b ∧ In S γ (q b, k, σ) then weight a z γ
            else 0 := fun b k σ => by split_ifs; exacts [hw γ, le_rfl]
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun b => ∑ k : T, ∑ σ : Bool,
            if (γ k).2 = some b ∧ In S γ (q b, k, σ) then weight a z γ else 0)
          (fun b _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ _ => h0 b k σ)
          (Finset.mem_filter.2 ⟨Finset.mem_univ b, hplb⟩))
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun k => ∑ σ : Bool,
            if (γ k).2 = some b ∧ In S γ (q b, k, σ) then weight a z γ else 0)
          (fun k _ => Finset.sum_nonneg fun σ _ => h0 b k σ) (Finset.mem_univ k))
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun σ : Bool => if (γ k).2 = some b ∧ In S γ (q b, k, σ) then weight a z γ else 0)
          (fun σ _ => h0 b k σ) (Finset.mem_univ σ))
        exact (ite_eq_left ⟨hb, hσ⟩).ge
    _ = ∑ b ∈ Finset.univ.filter pl, ∑ k : T, ∑ σ : Bool, ∑ γ ∈ loops p q S pl with
          (γ k).2 = some b ∧ In S γ (q b, k, σ), weight a z γ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ b ∈ Finset.univ.filter pl, ∑ k : T, ∑ σ : Bool, 2 * a * r ^ (ℓ - 1) :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun σ _ =>
          key b k σ
    _ = (Finset.univ.filter pl).card * Fintype.card T * (4 * a * r ^ (ℓ - 1)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
        push_cast
        ring

end Explore

end MeissnerFlux.Loops
