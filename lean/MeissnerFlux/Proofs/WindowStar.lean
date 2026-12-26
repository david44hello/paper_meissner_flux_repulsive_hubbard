-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.WindowMirror

/-!
# The product of the slices as a sum over the hops through the planes
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux.Win

open scoped Matrix Matrix.Norms.L2Operator

section Fun

variable {Λ : Type*} [Fintype Λ] [LinearOrder Λ] {M : ℕ}

/-- Sets of events as functions of the slice. -/
def fibEquiv : Finset (Event M Λ) ≃ (Fin M → Finset Λ) where
  toFun h τ := fib h τ
  invFun f := Finset.univ.filter fun m => evLetter m ∈ f (evSlice m)
  left_inv h := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fib]
    exact Iff.rfl
  right_inv f := by
    funext τ
    ext l
    simp only [mem_fib, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl

theorem fib_union (U V : Finset (Event M Λ)) (τ : Fin M) :
    fib (U ∪ V) τ = fib U τ ∪ fib V τ := by
  ext l
  simp [mem_fib]

theorem disjoint_iff_fib (U V : Finset (Event M Λ)) :
    Disjoint U V ↔ ∀ τ, Disjoint (fib U τ) (fib V τ) := by
  constructor
  · intro h τ
    rw [Finset.disjoint_left]
    exact fun l hl hl' => Finset.disjoint_left.1 h (mem_fib.1 hl) (mem_fib.1 hl')
  · intro h
    rw [Finset.disjoint_left]
    exact fun m hm hm' => Finset.disjoint_left.1 (h (ofLex m).1)
      (show (ofLex m).2 ∈ fib U (ofLex m).1 from mem_fib.2 hm) (mem_fib.2 hm')

theorem sum_small {A : Type*} [AddCommMonoid A] (F : Finset Λ → A)
    (hF : ∀ u, 2 ≤ u.card → F u = 0) : ∑ u, F u = F ∅ + ∑ l, F {l} := by
  classical
  have h1 : ∑ u, F u = ∑ u ∈ insert ∅ (Finset.univ.image fun l : Λ => ({l} : Finset Λ)), F u := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => hF u ?_
    rcases finset_cases u with rfl | ⟨l, rfl⟩ | h
    · exact absurd (Finset.mem_insert_self _ _) hu
    · exact absurd (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ l))) hu
    · exact h
  rw [h1, Finset.sum_insert (by simp), Finset.sum_image fun l _ l' _ h => by simpa using h]

end Fun

namespace Halves

variable {N Λ : Type*} [Fintype N] [LinearOrder N] [Fintype Λ] [LinearOrder Λ]
  (H : Halves N Λ) {M : ℕ}

/-- The operator of a slice of the left half with the insertions `w` and the hops `u`. -/
noncomputable def sliceL (e : Op N) (w u : Finset Λ) : Op N :=
  if Disjoint w u then slOp e 1 H.cL (w ∪ u) else 0

theorem sliceL_mem {e : Op N} (he : e ∈ modeAlg H.S) (w u : Finset Λ) :
    H.sliceL e w u ∈ modeAlg H.S := by
  unfold sliceL slOp
  split_ifs
  · exact mul_mem (mul_mem he (one_mem _)) he
  · exact mul_mem (mul_mem he (Subalgebra.sum_mem _ fun l _ => H.cL_mem l)) he
  · exact zero_mem _
  · exact zero_mem _

theorem sliceL_graded {e : Op N} (he : IsEvenOp e) (w u : Finset Λ) :
    IsGraded (w.card + u.card) (H.sliceL e w u) := by
  unfold sliceL
  split_ifs with h
  · rw [← Finset.card_union_of_disjoint h]
    rcases finset_cases (w ∪ u) with h1 | ⟨l, h1⟩ | h1
    · rw [h1, slOp_empty, Finset.card_empty]
      exact (he.isGraded.mul isEvenOp_one.isGraded).mul he.isGraded
    · rw [h1, slOp_singleton, Finset.card_singleton]
      exact (he.isGraded.mul (H.cL_odd l).isGraded).mul he.isGraded
    · rw [slOp_of_two_le _ _ _ h1]
      exact isGraded_zero _
  · exact isGraded_zero _

theorem shift_windowVec (e : Op N) (U h : Finset (Event M Λ)) :
    shift U (windowVec e 1 H.cL M) h =
      crossSign U h • (List.ofFn fun τ => H.sliceL e (fib U τ) (fib h τ)).prod := by
  unfold shift
  split_ifs with hd
  · rw [windowVec_eq]
    congr 3
    funext τ
    unfold sliceL
    rw [ite_eq_left ((disjoint_iff_fib U h).1 hd τ), fib_union]
  · rw [disjoint_iff_fib] at hd
    push Not at hd
    obtain ⟨τ, hτ⟩ := hd
    rw [List.prod_eq_zero, smul_zero]
    refine List.mem_ofFn.2 ⟨τ, ?_⟩
    unfold sliceL
    rw [ite_eq_right hτ]

open scoped Classical in
theorem fib_leftEv (ω : Finset (Event M Λ)) (τ : Fin M) :
    fib (H.leftEv ω) τ = (fib ω τ).filter H.isL := by
  ext l
  rw [mem_fib, H.mem_leftEv, Finset.mem_filter, mem_fib]
  exact Iff.rfl

open scoped Classical in
theorem fib_rightEv (ω : Finset (Event M Λ)) (τ : Fin M) :
    fib (H.rightEv ω) τ = (fib ω τ).filter fun l => ¬H.isL l := by
  ext l
  rw [mem_fib, H.mem_rightEv, Finset.mem_filter, mem_fib]
  exact Iff.rfl

theorem fib_image (U : Finset (Event M Λ)) (τ : Fin M) :
    fib (U.image H.evMap) τ = (fib U τ).image H.θ := by
  ext l
  simp only [mem_fib, Finset.mem_image]
  constructor
  · rintro ⟨m, hm, e⟩
    have h1 : (ofLex m).1 = τ := congrArg (fun x : Event M Λ => (ofLex x).1) e
    have h2 : H.θ (ofLex m).2 = l := congrArg (fun x : Event M Λ => (ofLex x).2) e
    refine ⟨(ofLex m).2, ?_, h2⟩
    rw [← h1]
    exact hm
  · rintro ⟨l', hl', rfl⟩
    exact ⟨_, hl', rfl⟩

/-- Even operators of the two halves can be moved out of a slice. -/
theorem slice_key {eX eY X Y : Op N} (hX : eX ∈ modeAlg H.S) (hXe : IsEvenOp eX)
    (hY : eY ∈ modeAlg H.S) (hYe : IsEvenOp eY) (hX' : X ∈ modeAlg H.S) (hY' : Y ∈ modeAlg H.S) :
    eX * X * eX * mirror H.W (eY * Y * eY) =
      eX * mirror H.W eY * (X * mirror H.W Y) * (eX * mirror H.W eY) := by
  have hYm : IsEvenOp (mirror H.W eY) :=
    (hYe.isGraded.mirror H.unitary H.map_parity).isEvenOp ⟨0, rfl⟩
  have c1 : ∀ Z ∈ modeAlg H.S, mirror H.W eY * Z = Z * mirror H.W eY := fun Z hZ =>
    commute_of_even (H.map_mem eY hY) (by rwa [compl_compl]) hYm
  have c2 : eX * mirror H.W Y = mirror H.W Y * eX := commute_of_even hX (H.map_mem Y hY') hXe
  rw [Mir.mul H.unitary, Mir.mul H.unitary]
  calc eX * X * eX * (mirror H.W eY * mirror H.W Y * mirror H.W eY)
      = eX * X * (eX * mirror H.W eY) * mirror H.W Y * mirror H.W eY := by
        simp only [Matrix.mul_assoc]
    _ = eX * X * (mirror H.W eY * eX) * mirror H.W Y * mirror H.W eY := by rw [c1 eX hX]
    _ = eX * (X * mirror H.W eY) * (eX * mirror H.W Y) * mirror H.W eY := by
        simp only [Matrix.mul_assoc]
    _ = eX * (mirror H.W eY * X) * (mirror H.W Y * eX) * mirror H.W eY := by rw [c1 X hX', c2]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The sum over the hops through the planes in one slice. -/
noncomputable def hopSum (g : Λ → ℂ) : Op N :=
  ∑ l, (-Complex.I * g l) • (H.cL l * mirror H.W (H.cL l))

open scoped Classical in
/-- One slice as a sum over the hops. -/
theorem slice_eq (g : Λ → ℂ) {eX eY : Op N} (hX : eX ∈ modeAlg H.S) (hXe : IsEvenOp eX)
    (hY : eY ∈ modeAlg H.S) (hYe : IsEvenOp eY) {w : Finset Λ} (hw : w.card ≤ 1) :
    slOp (eX * mirror H.W eY) (1 + H.hopSum g) H.letter w =
      ∑ u : Finset Λ, ((∏ l ∈ w.filter fun l => ¬H.isL l, H.z l) *
        ((∏ l ∈ u, g l) * (-Complex.I) ^ u.card)) •
          (H.sliceL eX (w.filter H.isL) u *
            mirror H.W (H.sliceL eY ((w.filter fun l => ¬H.isL l).image H.θ) u)) := by
  have key := fun {X Y : Op N} (hX' : X ∈ modeAlg H.S) (hY' : Y ∈ modeAlg H.S) =>
    H.slice_key hX hXe hY hYe hX' hY'
  have hone : (1 : Op N) ∈ modeAlg H.S := one_mem _
  have h2 : ∀ (e : Op N) (v u : Finset Λ), 2 ≤ v.card + u.card → H.sliceL e v u = 0 := by
    intro e v u h
    unfold sliceL
    split_ifs with hd
    · exact slOp_of_two_le _ _ _ (by rwa [Finset.card_union_of_disjoint hd])
    · rfl
  rw [sum_small _ fun u hu => by rw [h2 eX _ u (by omega), Matrix.zero_mul, smul_zero]]
  rcases finset_cases w with rfl | ⟨l, rfl⟩ | h
  · have e1 : ∀ (e : Op N) (u : Finset Λ), H.sliceL e ∅ u = slOp e 1 H.cL u := by
      intro e u
      simp [sliceL]
    simp only [Finset.filter_empty, Finset.image_empty, e1, slOp_empty, slOp_singleton,
      Finset.prod_empty, Finset.prod_singleton, Finset.card_empty, Finset.card_singleton,
      pow_zero, pow_one, one_mul, one_smul, mul_one]
    have k0 := key hone hone
    rw [Matrix.mul_one, Matrix.mul_one, Mir.one H.unitary, Matrix.mul_one, Matrix.mul_one] at k0
    rw [k0, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    congr 1
    unfold hopSum
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [key (H.cL_mem l) (H.cL_mem l), Matrix.mul_smul, Matrix.smul_mul, mul_comm (g l)]
  · have e1 : ∀ (e : Op N) (u : Finset Λ), H.sliceL e u ∅ = slOp e 1 H.cL u := by
      intro e u
      simp [sliceL]
    by_cases hl : H.isL l
    · have f1 : ({l} : Finset Λ).filter H.isL = {l} := by simp [Finset.filter_singleton, hl]
      have f2 : (({l} : Finset Λ).filter fun l => ¬H.isL l) = ∅ := by
        simp [Finset.filter_singleton, hl]
      rw [f1, f2, Finset.sum_eq_zero fun l' _ => by
        rw [h2 eX {l} {l'} (by simp), Matrix.zero_mul, smul_zero]]
      simp only [Finset.image_empty, e1, slOp_empty, slOp_singleton, Finset.prod_empty,
        Finset.card_empty, pow_zero, mul_one, one_smul, add_zero]
      have k0 := key (H.cL_mem l) hone
      rw [Matrix.mul_one, Mir.one H.unitary, Matrix.mul_one] at k0
      rw [k0]
      unfold letter
      rw [ite_eq_left hl]
    · have f1 : ({l} : Finset Λ).filter H.isL = ∅ := by simp [Finset.filter_singleton, hl]
      have f2 : (({l} : Finset Λ).filter fun l => ¬H.isL l) = {l} := by
        simp [Finset.filter_singleton, hl]
      rw [f1, f2, Finset.image_singleton, Finset.sum_eq_zero fun l' _ => by
        rw [h2 eY {H.θ l} {l'} (by simp), Mir.zero, Matrix.mul_zero, smul_zero]]
      simp only [e1, slOp_empty, slOp_singleton, Finset.prod_empty, Finset.prod_singleton,
        Finset.card_empty, pow_zero, mul_one, add_zero]
      have k0 := key hone (H.cL_mem (H.θ l))
      rw [Matrix.mul_one, Matrix.one_mul] at k0
      rw [k0]
      unfold letter
      rw [ite_eq_right hl, Matrix.mul_smul, Matrix.smul_mul]
  · omega

/-- The identity of the signs. -/
theorem sign_identity {l r h : Fin M → ℕ} (hl : ∀ τ, l τ + h τ ≤ 1) (hr : ∀ τ, r τ + h τ ≤ 1) :
    (-1 : ℂ) ^ below l r * ((-1) ^ ∑ τ, r τ) ^ (∑ τ, h τ) * chi (∑ τ, h τ) * (-1) ^ below l h *
        (-1) ^ below r h =
      (-Complex.I) ^ (∑ τ, h τ) * (-1) ^ below (fun τ => l τ + h τ) fun τ => r τ + h τ := by
  have h1 : below h r + below r h = (∑ τ, h τ) * ∑ τ, r τ := below_add_below h r fun τ => by
    have := hr τ
    rcases Nat.eq_zero_or_pos (h τ) with e | e
    · rw [e, zero_mul]
    · rw [(by omega : r τ = 0), mul_zero]
  have h2 := below_self h fun τ => by have := hl τ; omega
  rw [below_add_left, below_add_right, below_add_right, chi_eq, h2, ← pow_mul,
    mul_comm (∑ τ, r τ), ← h1]
  simp only [pow_add]
  have h3 : (-1 : ℂ) ^ below r h * (-1) ^ below r h = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination (-1 : ℂ) ^ below l r * (-1) ^ below h r * (-Complex.I) ^ (∑ τ, h τ) *
    (-1) ^ (∑ τ, h τ).choose 2 * (-1) ^ below l h * h3

open scoped Classical in
/-- **The mirror identity.** On the sets of events with at most one event in each slice, the lifted
vector is the product of the slices of the whole lattice. -/
theorem lift_windowVec (g : Λ → ℂ) {eX eY : Op N} (hX : eX ∈ modeAlg H.S) (hXe : IsEvenOp eX)
    (hY : eY ∈ modeAlg H.S) (hYe : IsEvenOp eY) {ω : Finset (Event M Λ)} (hω : Sep ω) :
    H.lift g 1 (windowVec eX 1 H.cL M) (windowVec eY 1 H.cL M) ω =
      windowVec (eX * mirror H.W eY) (1 + H.hopSum g) H.letter M ω := by
  rw [sep_iff] at hω
  set wl : Fin M → Finset Λ := fun τ => fib (H.leftEv ω) τ with hwl
  set wr : Fin M → Finset Λ := fun τ => fib ((H.rightEv ω).image H.evMap) τ with hwr
  have ewl : ∀ τ, wl τ = (fib ω τ).filter H.isL := fun τ => H.fib_leftEv ω τ
  have ewr : ∀ τ, wr τ = ((fib ω τ).filter fun l => ¬H.isL l).image H.θ := fun τ => by
    rw [hwr]
    simp only [H.fib_image, H.fib_rightEv]
  have cwr : ∀ τ, (wr τ).card = (fib (H.rightEv ω) τ).card := fun τ => by
    rw [hwr]
    simp only [H.fib_image]
    exact Finset.card_image_of_injective _ H.θ_inj
  have hlr : ∀ τ, (wl τ).card * (fib (H.rightEv ω) τ).card = 0 := fun τ => by
    have h1 := hω τ
    have h2 := Finset.card_filter_add_card_filter_not (s := fib ω τ) H.isL
    rw [ewl, H.fib_rightEv]
    rcases Nat.eq_zero_or_pos ((fib ω τ).filter H.isL).card with e | e
    · rw [e, zero_mul]
    · rw [(by omega : ((fib ω τ).filter fun l => ¬H.isL l).card = 0), mul_zero]
  rw [windowVec_eq]
  have hslice : (fun τ => slOp (eX * mirror H.W eY) (1 + H.hopSum g) H.letter (fib ω τ)) =
      fun τ => ∑ u : Finset Λ, ((∏ l ∈ (fib ω τ).filter fun l => ¬H.isL l, H.z l) *
        ((∏ l ∈ u, g l) * (-Complex.I) ^ u.card)) •
          (H.sliceL eX (wl τ) u * mirror H.W (H.sliceL eY (wr τ) u)) := by
    funext τ
    rw [H.slice_eq g hX hXe hY hYe (hω τ), ewl, ewr]
  rw [hslice, ofFn_sum_prod, ← fibEquiv.sum_comp]
  unfold lift
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [H.shift_windowVec, H.shift_windowVec, Mir.smul, star_crossSign, ofFn_smul_prod,
    ofFn_mul_mirror H.unitary H.map_mem H.map_parity _ _ _ _ (fun τ => H.sliceL_mem hX _ _)
      (fun τ => H.sliceL_mem hY _ _) (fun τ => H.sliceL_graded hXe _ _)
      fun τ => H.sliceL_graded hYe _ _,
    Matrix.smul_mul, Matrix.mul_smul]
  change _ • _ • _ • _ • ((List.ofFn fun τ => H.sliceL eX (wl τ) (fib h τ)).prod *
    mirror H.W (List.ofFn fun τ => H.sliceL eY (wr τ) (fib h τ)).prod) =
    (∏ τ, ((∏ l ∈ (fib ω τ).filter fun l => ¬H.isL l, H.z l) *
      ((∏ l ∈ fib h τ, g l) * (-Complex.I) ^ (fib h τ).card))) •
      ((-1 : ℂ) ^ below (fun τ => (wl τ).card + (fib h τ).card)
        fun τ => (wr τ).card + (fib h τ).card) •
      ((List.ofFn fun τ => H.sliceL eX (wl τ) (fib h τ)).prod *
    mirror H.W (List.ofFn fun τ => H.sliceL eY (wr τ) (fib h τ)).prod)
  by_cases hgood : ∀ τ, (wl τ).card + (fib h τ).card ≤ 1 ∧ (wr τ).card + (fib h τ).card ≤ 1
  · have hz : ∀ p q : ℕ, p + q ≤ 1 → p * q = 0 := fun p q hpq => by
      rcases Nat.eq_zero_or_pos p with e | e
      · rw [e, zero_mul]
      · rw [(by omega : q = 0), mul_zero]
    rw [crossSign_event (H.leftEv ω) (H.rightEv ω) hlr,
      crossSign_event (H.leftEv ω) h fun τ => hz _ _ (hgood τ).1,
      crossSign_event ((H.rightEv ω).image H.evMap) h fun τ => hz _ _ (hgood τ).2]
    simp only [smul_smul]
    congr 1
    have s1 := sign_identity (fun τ => (hgood τ).1) fun τ => (hgood τ).2
    have s2 : ∏ m ∈ H.rightEv ω, H.z (evLetter m) =
        ∏ τ, ∏ l ∈ (fib ω τ).filter fun l => ¬H.isL l, H.z l := by
      rw [prod_event]
      refine Finset.prod_congr rfl fun τ _ => ?_
      rw [H.fib_rightEv]
      rfl
    have s3 : ∏ m ∈ h, g (evLetter m) = ∏ τ, ∏ l ∈ fib h τ, g l := by
      rw [prod_event]
      rfl
    have s4 : (H.rightEv ω).card = ∑ τ, (wr τ).card := by
      rw [card_eq_sum_fib]
      exact Finset.sum_congr rfl fun τ _ => (cwr τ).symm
    have s5 : (fun τ => (fib (H.rightEv ω) τ).card) = fun τ => (wr τ).card :=
      funext fun τ => (cwr τ).symm
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← s2, ← s3,
      s5, s4, card_eq_sum_fib h, one_pow]
    simp only [hwl, hwr] at s1 ⊢
    linear_combination (∏ m ∈ H.rightEv ω, H.z (evLetter m)) * (∏ m ∈ h, g (evLetter m)) * s1
  · push Not at hgood
    obtain ⟨τ, hτ⟩ := hgood
    have hzero : (List.ofFn fun τ => H.sliceL eX (wl τ) (fib h τ)).prod *
        mirror H.W (List.ofFn fun τ => H.sliceL eY (wr τ) (fib h τ)).prod = 0 := by
      have hs : ∀ (e : Op N) (v u : Finset Λ), 2 ≤ v.card + u.card → H.sliceL e v u = 0 := by
        intro e v u h
        unfold sliceL
        split_ifs with hd
        · exact slOp_of_two_le _ _ _ (by rwa [Finset.card_union_of_disjoint hd])
        · rfl
      by_cases h1 : (wl τ).card + (fib h τ).card ≤ 1
      · have h2 : (List.ofFn fun τ => H.sliceL eY (wr τ) (fib h τ)).prod = 0 :=
          List.prod_eq_zero (List.mem_ofFn.2 ⟨τ, hs _ _ _ (hτ h1)⟩)
        rw [h2, Mir.zero, Matrix.mul_zero]
      · have h2 : (List.ofFn fun τ => H.sliceL eX (wl τ) (fib h τ)).prod = 0 :=
          List.prod_eq_zero (List.mem_ofFn.2 ⟨τ, hs _ _ _ (by omega)⟩)
        rw [h2, Matrix.zero_mul]
    rw [hzero]
    simp

end Halves

end MeissnerFlux.Win
