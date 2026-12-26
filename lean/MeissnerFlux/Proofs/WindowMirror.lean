-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.WindowSigns

/-!
# The mirror identity for one window

The events in the left half and the mirror images of the events in the right half are events with
letters of the left half. The sum over the hops through the planes is a sum over sets of events.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux.Win

open scoped Matrix Matrix.Norms.L2Operator

/-- The two halves: the modes `S` of the left half, the mirror map `W`, the letters of the left half
(`isL`) with their operators `cL`, the mirror image `θ` of a letter, and the factors `z` in
`c_l = z_l Θ(c_{θ l})` for the letters `l` of the right half. -/
structure Halves (N Λ : Type*) [Fintype N] [LinearOrder N] where
  /-- the modes of the left half -/
  S : Set N
  /-- the matrix of the mirror map -/
  W : Op N
  /-- the letters of the left half -/
  isL : Λ → Prop
  /-- the mirror image of a letter -/
  θ : Λ → Λ
  /-- the factors of the letters of the right half -/
  z : Λ → ℂ
  /-- the operators of the letters of the left half -/
  cL : Λ → Op N
  unitary : Wᴴ * W = 1
  map_mem : ∀ A ∈ modeAlg S, mirror W A ∈ modeAlg Sᶜ
  map_parity : mirror W (parity N) = parity N
  θ_inj : Function.Injective θ
  cL_mem : ∀ l, cL l ∈ modeAlg S
  cL_odd : ∀ l, IsOddOp (cL l)

/-- The factor `(-i)^n (-1)^{n(n-1)/2}`. -/
noncomputable def chi (n : ℕ) : ℂ := if Even n then 1 else -Complex.I

theorem chi_eq (n : ℕ) : chi n = (-Complex.I) ^ n * (-1) ^ n.choose 2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chi]
  | one => simp [chi]
  | more n ih _ =>
    have h1 : chi (n + 2) = chi n := by
      unfold chi
      simp [Nat.even_add]
    have h2 : (-1 : ℂ) ^ (n * 2) = 1 := by rw [mul_comm, pow_mul]; simp
    rw [h1, ih, choose_two_add, pow_add, pow_add, pow_add, h2]
    simp

theorem shift_smul {E N : Type*} [Fintype E] [LinearOrder E] [Fintype N] [LinearOrder N]
    (u : Finset E) (a : ℂ) (v : Finset E → Op N) (h : Finset E) :
    shift u (a • v) h = a • shift u v h := by
  unfold shift
  split_ifs
  · rw [Pi.smul_apply, smul_comm]
  · rw [smul_zero]

theorem shift_add {E N : Type*} [Fintype E] [LinearOrder E] [Fintype N] [LinearOrder N]
    (u : Finset E) (v v' : Finset E → Op N) (h : Finset E) :
    shift u (v + v') h = shift u v h + shift u v' h := by
  unfold shift
  split_ifs
  · rw [Pi.add_apply, smul_add]
  · rw [add_zero]

theorem norm_chi (n : ℕ) : ‖chi n‖ = 1 := by
  unfold chi
  split_ifs <;> simp

namespace Halves

variable {N Λ : Type*} [Fintype N] [LinearOrder N] [Fintype Λ] [LinearOrder Λ]
  (H : Halves N Λ) {M : ℕ}

open scoped Classical in
/-- The operators of all letters. -/
noncomputable def letter (l : Λ) : Op N :=
  if H.isL l then H.cL l else H.z l • mirror H.W (H.cL (H.θ l))

open scoped Classical in
/-- The events in the left half. -/
noncomputable def leftEv (ω : Finset (Event M Λ)) : Finset (Event M Λ) :=
  ω.filter fun m => H.isL (evLetter m)

open scoped Classical in
/-- The events in the right half. -/
noncomputable def rightEv (ω : Finset (Event M Λ)) : Finset (Event M Λ) :=
  ω.filter fun m => ¬H.isL (evLetter m)

/-- The mirror image of an event. -/
def evMap (m : Event M Λ) : Event M Λ := toLex (evSlice m, H.θ (evLetter m))

theorem evMap_inj : Function.Injective (H.evMap (M := M)) := by
  intro m m' h
  have h1 := congrArg (fun x : Event M Λ => (ofLex x).1) h
  have h2 := H.θ_inj (congrArg (fun x : Event M Λ => (ofLex x).2) h)
  exact ofLex.injective (Prod.ext h1 h2)

theorem disjoint_leftEv (ω : Finset (Event M Λ)) : Disjoint (H.leftEv ω) (H.rightEv ω) := by
  rw [Finset.disjoint_left]
  intro m h1 h2
  simp only [leftEv, rightEv, Finset.mem_filter] at h1 h2
  exact h2.2 h1.2

theorem leftEv_union (ω : Finset (Event M Λ)) : H.leftEv ω ∪ H.rightEv ω = ω := by
  ext m
  simp only [leftEv, rightEv, Finset.mem_union, Finset.mem_filter]
  tauto

theorem mem_leftEv {ω : Finset (Event M Λ)} {m : Event M Λ} :
    m ∈ H.leftEv ω ↔ m ∈ ω ∧ H.isL (evLetter m) := by simp [leftEv]

theorem mem_rightEv {ω : Finset (Event M Λ)} {m : Event M Λ} :
    m ∈ H.rightEv ω ↔ m ∈ ω ∧ ¬H.isL (evLetter m) := by simp [rightEv]

theorem leftEv_insert_left {m : Event M Λ} (hm : H.isL (evLetter m)) (ω : Finset (Event M Λ)) :
    H.leftEv (insert m ω) = insert m (H.leftEv ω) := by
  simp [leftEv, Finset.filter_insert, hm]

theorem rightEv_insert_left {m : Event M Λ} (hm : H.isL (evLetter m)) (ω : Finset (Event M Λ)) :
    H.rightEv (insert m ω) = H.rightEv ω := by
  simp [rightEv, Finset.filter_insert, hm]

theorem leftEv_insert_right {m : Event M Λ} (hm : ¬H.isL (evLetter m)) (ω : Finset (Event M Λ)) :
    H.leftEv (insert m ω) = H.leftEv ω := by
  simp [leftEv, Finset.filter_insert, hm]

theorem rightEv_insert_right {m : Event M Λ} (hm : ¬H.isL (evLetter m))
    (ω : Finset (Event M Λ)) : H.rightEv (insert m ω) = insert m (H.rightEv ω) := by
  simp [rightEv, Finset.filter_insert, hm]

/-- The vector of the whole lattice that belongs to two vectors `v`, `u` of the left half, with a
sum over the hops `h` through the planes. The sign `s` is `1` in the end. -/
noncomputable def lift (g : Λ → ℂ) (s : ℂ) (v u : Finset (Event M Λ) → Op N)
    (ω : Finset (Event M Λ)) : Op N :=
  ((∏ m ∈ H.rightEv ω, H.z (evLetter m)) * crossSign (H.leftEv ω) (H.rightEv ω) *
      s ^ (H.leftEv ω).card) •
    ∑ h : Finset (Event M Λ), (((-1) ^ (H.rightEv ω).card * s) ^ h.card * chi h.card *
        ∏ m ∈ h, g (evLetter m)) •
      (shift (H.leftEv ω) v h * mirror H.W (shift ((H.rightEv ω).image H.evMap) u h))

theorem lift_ann_left (g : Λ → ℂ) {m : Event M Λ} (hm : H.isL (evLetter m))
    (v u : Finset (Event M Λ) → Op N) :
    act (ann m) (H.lift g 1 v u) = H.lift g 1 (act (ann m) v) u := by
  funext ω
  rw [act_ann]
  by_cases hω : m ∈ ω
  · have hL : m ∈ H.leftEv ω := H.mem_leftEv.2 ⟨hω, hm⟩
    rw [ite_eq_left hω]
    unfold lift
    rw [Finset.sum_eq_zero, smul_zero]
    intro h _
    rw [shift_ann, ite_eq_left hL, Matrix.zero_mul, smul_zero]
  · have hL : m ∉ H.leftEv ω := fun h => hω (H.mem_leftEv.1 h).1
    rw [ite_eq_right hω]
    unfold lift
    rw [H.leftEv_insert_left hm, H.rightEv_insert_left hm, crossSign_insert_left hL]
    have hj : jwSign m ω = jwSign m (H.leftEv ω) * jwSign m (H.rightEv ω) := by
      rw [← jwSign_union m (H.disjoint_leftEv ω), H.leftEv_union]
    rw [hj, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [shift_ann, ite_eq_right hL, Matrix.smul_mul]
    simp only [smul_smul, one_pow, mul_one]
    congr 1
    linear_combination (∏ m ∈ H.rightEv ω, H.z (evLetter m)) *
      crossSign (H.leftEv ω) (H.rightEv ω) * jwSign m (H.leftEv ω) *
      ((-1) ^ (H.rightEv ω).card) ^ h.card * chi h.card * (∏ m ∈ h, g (evLetter m)) *
      jwSign_sq m (H.rightEv ω)

end Halves

/-- The vector is zero on the sets with two events in one slice. -/
def SepSupp {N Λ : Type*} [Fintype N] [LinearOrder N] [Fintype Λ] [LinearOrder Λ] {M : ℕ}
    (u : Finset (Event M Λ) → Op N) : Prop := ∀ ω, ¬Sep ω → u ω = 0

section SepSupp

variable {N Λ : Type*} [Fintype N] [LinearOrder N] [Fintype Λ] [LinearOrder Λ] {M : ℕ}

theorem SepSupp.ann {u : Finset (Event M Λ) → Op N} (hu : SepSupp u) (m : Event M Λ) :
    SepSupp (act (MeissnerFlux.ann m) u) := by
  intro ω hω
  rw [act_ann, hu _ fun h => hω (h.mono (Finset.subset_insert m ω))]
  simp

theorem SepSupp.add {u u' : Finset (Event M Λ) → Op N} (hu : SepSupp u) (hu' : SepSupp u') :
    SepSupp (u + u') := by
  intro ω hω
  rw [Pi.add_apply, hu ω hω, hu' ω hω, add_zero]

theorem SepSupp.smul (z : ℂ) {u : Finset (Event M Λ) → Op N} (hu : SepSupp u) :
    SepSupp (z • u) := by
  intro ω hω
  rw [Pi.smul_apply, hu ω hω, smul_zero]

theorem SepSupp.sum {ι : Type*} (s : Finset ι) (u : ι → Finset (Event M Λ) → Op N)
    (hu : ∀ i ∈ s, SepSupp (u i)) : SepSupp (∑ i ∈ s, u i) := by
  intro ω hω
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => hu i hi ω hω

theorem sepSupp_windowVec (e I : Op N) (c : Λ → Op N) : SepSupp (windowVec e I c M) :=
  fun _ hω => windowVec_of_not_sep e I c hω

end SepSupp

namespace Halves

variable {N Λ : Type*} [Fintype N] [LinearOrder N] [Fintype Λ] [LinearOrder Λ]
  (H : Halves N Λ) {M : ℕ}

/-- The mirror image does not change the order of events in different slices. -/
theorem jwSign_evMap {R : Finset (Event M Λ)} {m : Event M Λ} (hm : m ∉ R)
    (hs : Sep (insert (H.evMap m) (R.image H.evMap))) :
    jwSign (H.evMap m) (R.image H.evMap) = jwSign m R := by
  unfold jwSign
  congr 1
  have h1 : (R.image H.evMap).filter (· < H.evMap m) = (R.filter (· < m)).image H.evMap := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨m', hm', rfl⟩, hlt⟩
      refine ⟨m', ⟨hm', ?_⟩, rfl⟩
      rcases Prod.Lex.toLex_lt_toLex.1 hlt with h | ⟨h, -⟩
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
      · have := hs _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm')) _
          (Finset.mem_insert_self _ _) h
        exact absurd (H.evMap_inj this ▸ hm') hm
    · rintro ⟨m', ⟨hm', hlt⟩, rfl⟩
      refine ⟨⟨m', hm', rfl⟩, ?_⟩
      rcases Prod.Lex.toLex_lt_toLex.1 hlt with h | ⟨h, -⟩
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
      · have := hs _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm')) _
          (Finset.mem_insert_self _ _) h
        exact absurd (H.evMap_inj this ▸ hm') hm
  rw [h1, Finset.card_image_of_injective _ H.evMap_inj]

theorem lift_ann_right (g : Λ → ℂ) (s : ℂ) {m : Event M Λ} (hm : ¬H.isL (evLetter m))
    (v : Finset (Event M Λ) → Op N) {u : Finset (Event M Λ) → Op N} (hu : SepSupp u) :
    act (ann m) (H.lift g s v u) =
      H.z (evLetter m) • H.lift g (-s) v (act (ann (H.evMap m)) u) := by
  funext ω
  rw [act_ann, Pi.smul_apply]
  by_cases hω : m ∈ ω
  · have hR : m ∈ H.rightEv ω := H.mem_rightEv.2 ⟨hω, hm⟩
    rw [ite_eq_left hω]
    unfold lift
    rw [Finset.sum_eq_zero, smul_zero, smul_zero]
    intro h _
    rw [shift_ann, ite_eq_left (Finset.mem_image_of_mem _ hR), Mir.zero, Matrix.mul_zero, smul_zero]
  · have hR : m ∉ H.rightEv ω := fun h => hω (H.mem_rightEv.1 h).1
    have hL : m ∉ H.leftEv ω := fun h => hω (H.mem_leftEv.1 h).1
    have hR' : H.evMap m ∉ (H.rightEv ω).image H.evMap := by
      intro h
      obtain ⟨m', hm', e⟩ := Finset.mem_image.1 h
      exact hR (H.evMap_inj e ▸ hm')
    rw [ite_eq_right hω]
    unfold lift
    rw [H.leftEv_insert_right hm, H.rightEv_insert_right hm, Finset.prod_insert hR,
      crossSign_insert_right hR hL, Finset.image_insert, Finset.card_insert_of_notMem hR]
    have hj : jwSign m ω = jwSign m (H.leftEv ω) * jwSign m (H.rightEv ω) := by
      rw [← jwSign_union m (H.disjoint_leftEv ω), H.leftEv_union]
    rw [hj, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [shift_ann, ite_eq_right hR', Mir.smul, star_jwSign']
    set X := mirror H.W (shift (insert (H.evMap m) ((H.rightEv ω).image H.evMap)) u h) with hX
    have key : jwSign (H.evMap m) ((H.rightEv ω).image H.evMap) • X =
        jwSign m (H.rightEv ω) • X := by
      by_cases hs : Sep (insert (H.evMap m) ((H.rightEv ω).image H.evMap))
      · rw [H.jwSign_evMap hR hs]
      · have : X = 0 := by
          rw [hX]
          unfold shift
          split_ifs
          · rw [hu _ fun h' => hs (h'.mono Finset.subset_union_left), smul_zero, Mir.zero]
          · exact Mir.zero
        rw [this, smul_zero, smul_zero]
    rw [key, Matrix.mul_smul]
    simp only [smul_smul]
    congr 1
    have e1 : (-1 : ℂ) ^ ((H.rightEv ω).card + 1) * s = (-1) ^ (H.rightEv ω).card * -s := by
      rw [pow_succ]
      ring
    have e2 : (-s) ^ (H.leftEv ω).card = (-1) ^ (H.leftEv ω).card * s ^ (H.leftEv ω).card := by
      rw [neg_pow]
    rw [e1, e2]
    linear_combination H.z (evLetter m) * (∏ m ∈ H.rightEv ω, H.z (evLetter m)) *
      crossSign (H.leftEv ω) (H.rightEv ω) * jwSign m (H.rightEv ω) *
      (-1) ^ (H.leftEv ω).card * s ^ (H.leftEv ω).card *
      ((-1) ^ (H.rightEv ω).card * -s) ^ h.card * chi h.card * (∏ m ∈ h, g (evLetter m)) *
      jwSign_sq m (H.leftEv ω)

/-- A pair of events in the right half acts on the vector of the right half. -/
theorem lift_pair_right (g : Λ → ℂ) {m m' : Event M Λ} (hm : ¬H.isL (evLetter m))
    (hm' : ¬H.isL (evLetter m')) (v : Finset (Event M Λ) → Op N)
    {u : Finset (Event M Λ) → Op N} (hu : SepSupp u) :
    act (ann m) (act (ann m') (H.lift g 1 v u)) = (H.z (evLetter m) * H.z (evLetter m')) •
      H.lift g 1 v (act (ann (H.evMap m)) (act (ann (H.evMap m')) u)) := by
  rw [H.lift_ann_right g 1 hm' v hu, act_smul_right, H.lift_ann_right g _ hm v (hu.ann _),
    neg_neg, smul_smul, mul_comm]

theorem lift_empty (g : Λ → ℂ) (v u : Finset (Event M Λ) → Op N) :
    H.lift g 1 v u ∅ = ∑ h : Finset (Event M Λ), (chi h.card * ∏ m ∈ h, g (evLetter m)) •
      (v h * mirror H.W (u h)) := by
  have h1 : H.leftEv (∅ : Finset (Event M Λ)) = ∅ := by simp [leftEv]
  have h2 : H.rightEv (∅ : Finset (Event M Λ)) = ∅ := by simp [rightEv]
  unfold lift
  rw [h1, h2, Finset.image_empty, shift_empty, shift_empty]
  simp [crossSign]

/-! ### Linearity -/

theorem lift_add_left (g : Λ → ℂ) (s : ℂ) (v v' u : Finset (Event M Λ) → Op N) :
    H.lift g s (v + v') u = H.lift g s v u + H.lift g s v' u := by
  funext ω
  rw [Pi.add_apply]
  unfold lift
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← smul_add, ← Matrix.add_mul, shift_add]

theorem lift_smul_left (g : Λ → ℂ) (s a : ℂ) (v u : Finset (Event M Λ) → Op N) :
    H.lift g s (a • v) u = a • H.lift g s v u := by
  funext ω
  rw [Pi.smul_apply]
  unfold lift
  rw [smul_comm a]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [shift_smul, Matrix.smul_mul, smul_comm a]

theorem lift_add_right (g : Λ → ℂ) (s : ℂ) (v u u' : Finset (Event M Λ) → Op N) :
    H.lift g s v (u + u') = H.lift g s v u + H.lift g s v u' := by
  funext ω
  rw [Pi.add_apply]
  unfold lift
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← smul_add, ← Matrix.mul_add, ← Mir.add, shift_add]

theorem lift_smul_right (g : Λ → ℂ) (s a : ℂ) (v u : Finset (Event M Λ) → Op N) :
    H.lift g s v (a • u) = starRingEnd ℂ a • H.lift g s v u := by
  funext ω
  rw [Pi.smul_apply]
  unfold lift
  rw [smul_comm (starRingEnd ℂ a)]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [shift_smul, Mir.smul, Matrix.mul_smul, smul_comm (starRingEnd ℂ a)]

theorem lift_zero_left (g : Λ → ℂ) (s : ℂ) (u : Finset (Event M Λ) → Op N) :
    H.lift g s 0 u = 0 := by
  have := H.lift_smul_left g s 0 0 u
  rwa [zero_smul, zero_smul] at this

theorem lift_zero_right (g : Λ → ℂ) (s : ℂ) (v : Finset (Event M Λ) → Op N) :
    H.lift g s v 0 = 0 := by
  have := H.lift_smul_right g s 0 v 0
  rwa [zero_smul, map_zero, zero_smul] at this

theorem lift_sum_left (g : Λ → ℂ) (s : ℂ) {ι : Type*} (t : Finset ι)
    (v : ι → Finset (Event M Λ) → Op N) (u : Finset (Event M Λ) → Op N) :
    H.lift g s (∑ i ∈ t, v i) u = ∑ i ∈ t, H.lift g s (v i) u := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [lift_zero_left]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lift_add_left, ih]

theorem lift_sum_right (g : Λ → ℂ) (s : ℂ) {ι : Type*} (t : Finset ι)
    (v : Finset (Event M Λ) → Op N) (u : ι → Finset (Event M Λ) → Op N) :
    H.lift g s v (∑ i ∈ t, u i) = ∑ i ∈ t, H.lift g s v (u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [lift_zero_right]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lift_add_right, ih]

end Halves

end MeissnerFlux.Win
