-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.OneScaleLower
public import MeissnerFlux.Proofs.OneScaleTaylor

/-!
# The upper bound for the lowest energy (Proposition 7.4)

The trial state is the rotation of a state on the doublets.
-/

@[expose] public section

namespace MeissnerFlux.OneScale

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] {S : CellData C}

/-! ### The generator of the rotation and its commutators -/

section Gen

variable (G : GoodCell S)

/-- The part of the generator that belongs to a bond. -/
noncomputable def agen (b : Bond d L) : Op (Mode d L C) := (bwav G b)ᴴ - bwav G b

/-- The generator of the rotation. -/
noncomputable def agenSum (d L : ℕ) [NeZero d] [NeZero L] : Op (Mode d L C) :=
  ∑ b : Bond d L, agen G b

theorem agenSum_adjoint : (agenSum G d L)ᴴ = -agenSum G d L := by
  unfold agenSum agen
  rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, neg_sub]

theorem norm_agen_le (b : Bond d L) : ‖agen G b‖ ≤ 2 * wavC G := by
  unfold agen
  refine (norm_sub_le _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  linarith [norm_bwav_le G b]

theorem modeAlg_adjoint {M : Type*} [Fintype M] [LinearOrder M] {P : Set M} {X : Op M}
    (hX : X ∈ modeAlg P) : Xᴴ ∈ modeAlg P := by
  unfold modeAlg at hX
  induction hX using Algebra.adjoin_induction with
  | mem Y hY =>
    obtain ⟨m, hm, rfl | rfl⟩ := hY
    · exact cre_mem_modeAlg hm
    · unfold cre
      rw [Matrix.conjTranspose_conjTranspose]
      exact ann_mem_modeAlg hm
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    exact Subalgebra.smul_mem _ (one_mem _) _
  | add X Y _ _ hX hY =>
    rw [Matrix.conjTranspose_add]
    exact add_mem hX hY
  | mul X Y _ _ hX hY =>
    rw [Matrix.conjTranspose_mul]
    exact mul_mem hY hX

theorem agen_mem (b : Bond d L) : agen G b ∈ modeAlg (cellModes C {b.1, bondEnd b}) := by
  have h : bwav G b ∈ modeAlg (cellModes C {b.1, bondEnd b}) :=
    Subalgebra.smul_mem _ (wav_mem G _ _) _
  exact sub_mem (modeAlg_adjoint h) h

theorem agen_even (b : Bond d L) : IsEvenOp (agen G b) := by
  have h : IsEvenOp (bwav G b) := IsEvenOp.smul _ (wav_even G _ _)
  exact IsEvenOp.sub h.adjoint h

/-- An operator that belongs to the cells of `P`. -/
def Loc (P : Finset (Torus d L)) (Y : Op (Mode d L C)) : Prop :=
  Y ∈ modeAlg (cellModes C (P : Set (Torus d L)))

theorem adj_eq_sum {P : Finset (Torus d L)} {Y : Op (Mode d L C)} (hY : Loc P Y)
    [DecidableEq (Bond d L)] :
    adj (agenSum G d L) Y = ∑ b ∈ P.biUnion bondsAt, adj (agen G b) Y := by
  have h1 : adj (agenSum G d L) Y = ∑ b : Bond d L, adj (agen G b) Y := by
    unfold adj agenSum
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [h1]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
  have h2 : ∀ x ∈ P, b.1 ≠ x ∧ bondEnd b ≠ x := by
    intro x hx
    have h3 : b ∉ bondsAt x := fun h => hb (Finset.mem_biUnion.2 ⟨x, hx, h⟩)
    rw [mem_bondsAt, not_or] at h3
    exact h3
  have hsub : cellModes C (P : Set (Torus d L)) ⊆ (cellModes C {b.1, bondEnd b})ᶜ := by
    intro m hm hmb
    have hm' : m.cell ∈ P := hm
    rcases hmb with h | h
    · exact (h2 _ hm').1 h.symm
    · exact (h2 _ hm').2 h.symm
  have h4 := commute_of_even (agen_mem G b) (modeAlg_mono hsub hY) (agen_even G b)
  unfold adj
  rw [h4, sub_self]

/-- The commutator with the generator: norm and support. -/
theorem adj_bound {P : Finset (Torus d L)} {Y : Op (Mode d L C)} (hY : Loc P Y) {p : ℕ}
    (hp : P.card ≤ p) :
    ‖adj (agenSum G d L) Y‖ ≤ 8 * d * wavC G * p * ‖Y‖ ∧
      ∃ P' : Finset (Torus d L), P'.card ≤ (1 + 4 * d) * p ∧ Loc P' (adj (agenSum G d L) Y) := by
  classical
  have hw := wavC_nonneg G
  have hcard : (P.biUnion bondsAt).card ≤ 2 * d * p := by
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun x _ => card_bondsAt x).trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hp
  constructor
  · rw [adj_eq_sum G hY]
    have h1 : ∀ b ∈ P.biUnion bondsAt, ‖adj (agen G b) Y‖ ≤ 4 * wavC G * ‖Y‖ := by
      intro b _
      unfold adj
      refine (norm_sub_le _ _).trans ?_
      have h2 := Matrix.l2_opNorm_mul Y (agen G b)
      have h3 := Matrix.l2_opNorm_mul (agen G b) Y
      have h4 := norm_agen_le G b
      nlinarith [norm_nonneg Y, norm_nonneg (agen G b)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h1).trans ?_)
    rw [nsmul_eq_mul]
    have h5 : ((P.biUnion bondsAt).card : ℝ) ≤ 2 * d * p := by exact_mod_cast hcard
    calc _ ≤ 2 * (d : ℝ) * p * (4 * wavC G * ‖Y‖) := by gcongr
      _ = _ := by ring
  · refine ⟨P ∪ (P.biUnion bondsAt).biUnion fun b => {b.1, bondEnd b}, ?_, ?_⟩
    · refine (Finset.card_union_le _ _).trans ?_
      have h1 : ((P.biUnion bondsAt).biUnion fun b : Bond d L => {b.1, bondEnd b}).card ≤
          (P.biUnion bondsAt).card * 2 :=
        Finset.card_biUnion_le_card_mul _ _ _ fun b _ => Finset.card_le_two
      nlinarith
    · rw [adj_eq_sum G hY]
      refine sum_mem fun b hb => ?_
      have h1 : cellModes C (P : Set (Torus d L)) ⊆ cellModes C
          ((P ∪ (P.biUnion bondsAt).biUnion fun b => {b.1, bondEnd b} : Finset (Torus d L)) :
            Set (Torus d L)) := fun m hm => Finset.mem_union_left _ hm
      have h2 : cellModes C {b.1, bondEnd b} ⊆ cellModes C
          ((P ∪ (P.biUnion bondsAt).biUnion fun b => {b.1, bondEnd b} : Finset (Torus d L)) :
            Set (Torus d L)) := by
        intro m hm
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, hb, ?_⟩)
        rw [Finset.mem_insert, Finset.mem_singleton]
        exact hm
      have h3 := modeAlg_mono h1 hY
      have h4 := modeAlg_mono h2 (agen_mem G b)
      exact sub_mem (mul_mem h3 h4) (mul_mem h4 h3)

theorem loc_cellMap (x : Torus d L) (X : CellOp C) : Loc {x} (cellMap S x X) := by
  unfold Loc
  rw [Finset.coe_singleton]
  exact cellMap_mem S x X

theorem loc_hop (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) (b : Bond d L)
    [DecidableEq (Torus d L)] :
    Loc {b.1, bondEnd b} (hop S b.1 b.2 0) := by
  unfold Loc
  rw [hop_eq_kin S hL hL4, Finset.coe_insert, Finset.coe_singleton]
  exact Subalgebra.smul_mem _ (kin_mem _ _) _

/-- The constant of the commutators. -/
noncomputable def comC (d : ℕ) : ℝ := 8 * d * wavC G * (1 + 4 * d) ^ 2

theorem comC_nonneg : 0 ≤ comC G d := by
  have := wavC_nonneg G
  unfold comC
  positivity

theorem norm_adj_one {P : Finset (Torus d L)} {Y : Op (Mode d L C)} (hY : Loc P Y)
    (hp : P.card ≤ 2) : ‖adj (agenSum G d L) Y‖ ≤ 2 * comC G d * ‖Y‖ := by
  have h := (adj_bound G hY hp).1
  refine h.trans ?_
  have hw := wavC_nonneg G
  unfold comC
  have h1 : (1 : ℝ) ≤ (1 + 4 * d) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have h2 : 0 ≤ 8 * d * wavC G * 2 * ‖Y‖ := by positivity
  push_cast
  nlinarith

theorem norm_adj_two {P : Finset (Torus d L)} {Y : Op (Mode d L C)} (hY : Loc P Y)
    (hp : P.card ≤ 2) :
    ‖adj (agenSum G d L) (adj (agenSum G d L) Y)‖ ≤ 4 * comC G d ^ 2 * ‖Y‖ := by
  obtain ⟨h1, P', hP', hY'⟩ := adj_bound G hY hp
  have h2 := (adj_bound G hY' hP').1
  have hw := wavC_nonneg G
  refine h2.trans ?_
  unfold comC
  push_cast at h1 ⊢
  have h3 : (1 : ℝ) ≤ 1 + 4 * d := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have h4 : (1 : ℝ) ≤ (1 + 4 * d) ^ 3 := one_le_pow₀ h3
  calc _ ≤ 8 * (d : ℝ) * wavC G * ((1 + 4 * d) * 2) * (8 * d * wavC G * 2 * ‖Y‖) := by gcongr
    _ = 4 * (8 * d * wavC G) ^ 2 * (1 + 4 * d) * ‖Y‖ * 1 := by ring
    _ ≤ 4 * (8 * d * wavC G) ^ 2 * (1 + 4 * d) * ‖Y‖ * (1 + 4 * d) ^ 3 := by gcongr
    _ = _ := by ring

theorem norm_adj_three {P : Finset (Torus d L)} {Y : Op (Mode d L C)} (hY : Loc P Y)
    (hp : P.card ≤ 2) :
    ‖adj (agenSum G d L) (adj (agenSum G d L) (adj (agenSum G d L) Y))‖ ≤
      8 * comC G d ^ 3 * ‖Y‖ := by
  obtain ⟨h1, P', hP', hY'⟩ := adj_bound G hY hp
  obtain ⟨h2, P'', hP'', hY''⟩ := adj_bound G hY' hP'
  have h3 := (adj_bound G hY'' hP'').1
  have hw := wavC_nonneg G
  refine h3.trans ?_
  unfold comC
  push_cast at h1 h2 ⊢
  have h4 : (1 : ℝ) ≤ 1 + 4 * d := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have h5 : (1 : ℝ) ≤ (1 + 4 * d) ^ 3 := one_le_pow₀ h4
  have h6 : ‖adj (agenSum G d L) (adj (agenSum G d L) Y)‖ ≤
      8 * d * wavC G * ((1 + 4 * d) * 2) * (8 * d * wavC G * 2 * ‖Y‖) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  calc _ ≤ 8 * (d : ℝ) * wavC G * ((1 + 4 * d) * ((1 + 4 * d) * 2)) *
        (8 * d * wavC G * ((1 + 4 * d) * 2) * (8 * d * wavC G * 2 * ‖Y‖)) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = 8 * (8 * d * wavC G) ^ 3 * (1 + 4 * d) ^ 3 * ‖Y‖ * 1 := by ring
    _ ≤ 8 * (8 * d * wavC G) ^ 3 * (1 + 4 * d) ^ 3 * ‖Y‖ * (1 + 4 * d) ^ 3 := by gcongr
    _ = _ := by ring

end Gen

/-! ### Mean values in a state on the doublets -/

variable {G : GoodCell S} {D : Op (Mode d L C)}

theorem IsCalm.exc_mul_zero (hD : IsCalm G D 0) (x : Torus d L) (X : Op (Mode d L C)) :
    (D * (excited G x * X)).trace = 0 := by
  have h := hD.norm_exc_mul x X
  rw [mul_zero] at h
  exact norm_le_zero_iff.1 h

theorem IsCalm.mul_exc_zero (hD : IsCalm G D 0) (x : Torus d L) (X : Op (Mode d L C)) :
    (D * (X * excited G x)).trace = 0 := by
  have h := hD.norm_mul_exc x X
  rw [mul_zero] at h
  exact norm_le_zero_iff.1 h

theorem IsCalm.odd_zero (hD : IsCalm G D 0) {x : Torus d L} {X : Op (Mode d L C)}
    (hX : OddAt S x X) : (D * X).trace = 0 := by
  have h := hD.norm_odd hX
  rw [mul_zero] at h
  exact norm_le_zero_iff.1 h

theorem IsCalm.dbl_mul (hD : IsCalm G D 0) (x : Torus d L) (X : Op (Mode d L C)) :
    (D * (dbl G x * X)).trace = (D * X).trace := by
  have h := hD.exc_mul_zero x X
  rw [excited_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.trace_sub] at h
  exact (sub_eq_zero.1 h).symm

theorem h₀_mul_exc (G : GoodCell S) (x : Torus d L) :
    cellMap S x G.h₀ = cellMap S x G.h₀ * excited G x := by
  unfold excited
  rw [← map_mul, Matrix.mul_sub, Matrix.mul_one, h₀_mul_proj, sub_zero]

theorem exc_mul_h₀ (G : GoodCell S) (x : Torus d L) :
    cellMap S x G.h₀ = excited G x * cellMap S x G.h₀ := by
  unfold excited
  rw [← map_mul, Matrix.sub_mul, Matrix.one_mul, proj_mul_h₀, sub_zero]

theorem IsCalm.mul_h₀ (hD : IsCalm G D 0) (x : Torus d L) (X : Op (Mode d L C)) :
    (D * (X * cellMap S x G.h₀)).trace = 0 := by
  rw [h₀_mul_exc, ← Matrix.mul_assoc X]
  exact hD.mul_exc_zero x _

theorem IsCalm.h₀_mul (hD : IsCalm G D 0) (x : Torus d L) (X : Op (Mode d L C)) :
    (D * (cellMap S x G.h₀ * X)).trace = 0 := by
  rw [exc_mul_h₀, Matrix.mul_assoc (excited G x)]
  exact hD.exc_mul_zero x _

theorem bwav_exc_mul (G : GoodCell S) (hL4 : 4 ≤ L) {b : Bond d L} {x : Torus d L}
    (hb : b ∈ bondsAt x) : bwav G b = excited G x * bwav G b := by
  rw [excited_eq, Matrix.sub_mul, dbl_mul_bwav G hL4 hb, Matrix.one_mul, sub_zero]

theorem IsCalm.bwav_mul (hD : IsCalm G D 0) (hL4 : 4 ≤ L) (b : Bond d L)
    (X : Op (Mode d L C)) : (D * (bwav G b * X)).trace = 0 := by
  rw [bwav_exc_mul G hL4 (mem_bondsAt.2 (Or.inl rfl)), Matrix.mul_assoc (excited G b.1)]
  exact hD.exc_mul_zero _ _

theorem IsCalm.mul_bwav_adj (hD : IsCalm G D 0) (hL4 : 4 ≤ L) (b : Bond d L)
    (X : Op (Mode d L C)) : (D * (X * (bwav G b)ᴴ)).trace = 0 := by
  rw [bwav_exc_mul G hL4 (mem_bondsAt.2 (Or.inl rfl)), Matrix.conjTranspose_mul, excited_adjoint,
    ← Matrix.mul_assoc X]
  exact hD.mul_exc_zero _ _

/-- Two different bonds have different cells. -/
theorem exists_end_ne (hL4 : 4 ≤ L) {b b' : Bond d L} (hne : b ≠ b') :
    ∃ z, b ∈ bondsAt z ∧ z ≠ b'.1 ∧ z ≠ bondEnd b' := by
  by_cases h : b' ∈ bondsAt b.1
  · obtain ⟨z, hz, h1, h2, _⟩ := exists_other_end hL4 (mem_bondsAt.2 (Or.inl rfl)) h hne
    exact ⟨z, mem_bondsAt.2 (hz.imp Eq.symm Eq.symm), h1, h2⟩
  · rw [mem_bondsAt, not_or] at h
    exact ⟨b.1, mem_bondsAt.2 (Or.inl rfl), Ne.symm h.1, Ne.symm h.2⟩

theorem agen_evenAt (G : GoodCell S) {b : Bond d L} {z : Torus d L} (h1 : z ≠ b.1)
    (h2 : z ≠ bondEnd b) : EvenAt S z (agen G b) :=
  evenAt_of_mem (P := {b.1, bondEnd b}) (by simp [h1, h2]) (agen_mem G b)

/-- The second commutator of `h_x`. -/
theorem IsCalm.adj_adj_h₀ (hD : IsCalm G D 0) (hL4 : 4 ≤ L) (x : Torus d L) :
    (D * adj (agenSum G d L) (adj (agenSum G d L) (cellMap S x G.h₀))).trace =
      2 * ∑ b ∈ bondsAt x, (D * ((bwav G b)ᴴ * cellMap S x G.h₀ * bwav G b)).trace := by
  classical
  obtain ⟨h, hh⟩ : ∃ h, h = cellMap S x G.h₀ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = agenSum G d L := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = ∑ b ∈ bondsAt x, agen G b := ⟨_, rfl⟩
  have hr : ∀ X, (D * (X * h)).trace = 0 := hh ▸ hD.mul_h₀ x
  have hl : ∀ X, (D * (h * X)).trace = 0 := hh ▸ hD.h₀_mul x
  have hcomm : (A - A₁) * h = h * (A - A₁) := by
    have h1 := adj_eq_sum G (loc_cellMap (S := S) x G.h₀)
    rw [Finset.singleton_biUnion, ← hh, ← hA] at h1
    have h2 : ∑ b ∈ bondsAt x, adj (agen G b) h = h * A₁ - A₁ * h := by
      unfold adj
      rw [hA₁, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
    rw [h2] at h1
    unfold adj at h1
    have h3 : (A - A₁) * h - h * (A - A₁) = (h * A₁ - A₁ * h) - (h * A - A * h) := by
      noncomm_ring
    rw [h1, sub_self] at h3
    exact sub_eq_zero.1 h3
  have hsplit : A * h * A = A₁ * h * A₁ + A₁ * (A - A₁) * h + h * ((A - A₁) * A) := by
    have h1 : A * h * A = A₁ * h * A₁ + A₁ * (h * (A - A₁)) + (A - A₁) * h * A := by noncomm_ring
    have h2 : A₁ * (h * (A - A₁)) = A₁ * (A - A₁) * h := by rw [← hcomm, Matrix.mul_assoc]
    have h3 : (A - A₁) * h * A = h * ((A - A₁) * A) := by rw [hcomm, Matrix.mul_assoc]
    rw [h1, h2, h3]
  have h1 : (D * (A * h * A)).trace = (D * (A₁ * h * A₁)).trace := by
    rw [hsplit, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, hr, hl,
      add_zero, add_zero]
  have hdd : adj A (adj A h) = h * (A * A) - (2 : ℂ) • (A * h * A) + A * A * h := by
    unfold adj
    rw [two_smul]
    noncomm_ring
  have hterm : ∀ b ∈ bondsAt x, ∀ b' ∈ bondsAt x, (D * (agen G b * h * agen G b')).trace =
      if b = b' then -(D * ((bwav G b)ᴴ * h * bwav G b)).trace else 0 := by
    intro b hb b' hb'
    have h2 : agen G b * h * agen G b' = (agen G b * h) * (bwav G b')ᴴ -
        (bwav G b)ᴴ * h * bwav G b' + bwav G b * (h * bwav G b') := by
      unfold agen
      noncomm_ring
    rw [h2, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
      hD.mul_bwav_adj hL4, hD.bwav_mul hL4, zero_sub, add_zero]
    split_ifs with hbb
    · rw [hbb]
    · obtain ⟨z, hz⟩ := cross_oddAt G hL4 hb hb' hbb G.h₀
      rw [← hh] at hz
      rw [hD.odd_zero hz, neg_zero]
  have h3 : (D * (A₁ * h * A₁)).trace =
      -∑ b ∈ bondsAt x, (D * ((bwav G b)ᴴ * h * bwav G b)).trace := by
    have h4 : (D * (A₁ * h * A₁)).trace =
        ∑ b ∈ bondsAt x, ∑ b' ∈ bondsAt x, (D * (agen G b * h * agen G b')).trace := by
      rw [hA₁]
      simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
      rw [Finset.sum_comm]
    rw [h4, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.sum_congr rfl fun b' hb' => hterm b hb b' hb', Finset.sum_ite_eq, ite_eq_left hb]
  rw [← hh, ← hA, hdd, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, hr, hl, h1, h3, smul_eq_mul]
  ring

/-- The commutator of the hopping. -/
theorem IsCalm.adj_hop (hD : IsCalm G D 0) (hL : Even L) (hL4 : 4 ≤ L) (b : Bond d L) :
    (D * adj (agenSum G d L) (hop S b.1 b.2 0)).trace.re = -2 * (D * beff G b).trace.re := by
  classical
  obtain ⟨K, hK⟩ : ∃ K, K = hop S b.1 b.2 0 := ⟨_, rfl⟩
  have hKh : Kᴴ = K := hK ▸ (hop_isHermitian S _ _ _).eq
  have h1 : adj (agenSum G d L) K = ∑ b' : Bond d L, adj (agen G b') K := by
    unfold adj agenSum
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  have h2 : ∀ b' : Bond d L, b' ≠ b → (D * adj (agen G b') K).trace = 0 := by
    intro b' hne
    obtain ⟨z, hz, hz1, hz2⟩ := exists_end_ne hL4 hne.symm
    have h3 : OddAt S z K := hK ▸ hop_oddAt S hL hL4 hz
    have h4 := agen_evenAt G hz1 hz2
    unfold adj
    rw [Matrix.mul_sub, Matrix.trace_sub, hD.odd_zero (h3.mul_even h4),
      hD.odd_zero (h4.mul_odd h3), sub_zero]
  have h5 : (D * (K * bwav G b)).trace = (D * beff G b).trace := by
    rw [← hop_mul_bwav G hL hL4, Matrix.mul_assoc (dbl G b.1), hD.dbl_mul, hD.dbl_mul, hK]
  have h6 : adj (agen G b) K = K * (bwav G b)ᴴ - K * bwav G b - (K * bwav G b)ᴴ +
      bwav G b * K := by
    unfold adj agen
    rw [Matrix.conjTranspose_mul, hKh]
    noncomm_ring
  rw [← hK, h1, Matrix.mul_sum, Matrix.trace_sum,
    Finset.sum_eq_single b (fun b' _ hne => h2 b' hne) (by simp), h6, Matrix.mul_add,
    Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    hD.mul_bwav_adj hL4, hD.bwav_mul hL4, add_zero, zero_sub, Complex.sub_re, Complex.neg_re,
    hD.dens.re_adjoint, h5]
  ring

/-- The constant of the upper bound. -/
noncomputable def upC (G : GoodCell S) (d : ℕ) (r : ℝ) : ℝ :=
  8 * comC G d ^ 3 * ‖G.h₀‖ + d * (4 * comC G d ^ 2 * kinC C) + 2 * comC G d * r

/-- **The upper bound for the lowest energy**, for each state on the doublets. -/
theorem IsCalm.upper (hL : Even L) (hL4 : 4 ≤ L) (hD : IsCalm G D 0) {t' r : ℝ} (ht' : 0 ≤ t')
    {g : CellOp C} (hg : gᴴ = g) (hgr : ‖g‖ ≤ r * t' ^ 2) :
    sInf (spectrum ℝ (∑ x : Torus d L, cellMap S x G.h₀ +
        (t' : ℂ) • ∑ b : Bond d L, hop S b.1 b.2 0 + ∑ x : Torus d L, cellMap S x g)) ≤
      -(t' ^ 2 * ∑ b : Bond d L, (D * beff G b).trace.re) +
        ∑ x : Torus d L, (D * cellMap S x g).trace.re + upC G d r * t' ^ 3 * (L : ℝ) ^ d := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, A = agenSum G d L := ⟨_, rfl⟩
  have hAh : Aᴴ = -A := hA ▸ agenSum_adjoint G
  have hc := comC_nonneg (d := d) G
  obtain ⟨V, hV⟩ : ∃ V, V = NormedSpace.exp (t' • A) := ⟨_, rfl⟩
  have hVh : Vᴴ = NormedSpace.exp (t' • -A) := hV ▸ exp_adjoint hAh t'
  have hVV : Vᴴ * V = 1 := by rw [hVh, hV, exp_neg_mul_exp]
  have hdens : IsDens (V * D * Vᴴ) := by
    refine ⟨hD.dens.pos.mul_mul_conjTranspose_same V, ?_⟩
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hVV, Matrix.mul_one, hD.dens.tr]
  have hmove : ∀ Y, (V * D * Vᴴ * Y).trace = (D * rot A t' Y).trace := by
    intro Y
    unfold rot
    rw [← hVh, ← hV]
    calc (V * D * Vᴴ * Y).trace = (V * (D * Vᴴ * Y)).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hre : ∀ Y, (D * Y).trace.re ≤ ‖Y‖ := fun Y =>
    (Complex.re_le_norm _).trans (hD.dens.norm_le Y)
  have hsm : ∀ (s : ℝ) (Y : Op (Mode d L C)), (D * s • Y).trace.re = s * (D * Y).trace.re := by
    intro s Y
    rw [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  have hherm : (∑ x : Torus d L, cellMap S x G.h₀ + (t' : ℂ) • ∑ b : Bond d L, hop S b.1 b.2 0 +
      ∑ x : Torus d L, cellMap S x g).IsHermitian := by
    refine (Matrix.IsHermitian.add (isHermitian_finset_sum _ _ fun x _ => ?_)
      (IsHermitian.real_smul_complex (isHermitian_finset_sum _ _ fun b _ =>
        hop_isHermitian S _ _ _) t')).add (isHermitian_finset_sum _ _ fun x _ => ?_)
    · exact (cellMap_posSemidef S x (h₀_posSemidef G)).isHermitian
    · rw [Matrix.IsHermitian, cellMap_adjoint, hg]
  -- the three kinds of terms
  have ha : ∀ x : Torus d L, (V * D * Vᴴ * cellMap S x G.h₀).trace.re ≤
      t' ^ 2 * ∑ b ∈ bondsAt x, (D * ((bwav G b)ᴴ * cellMap S x G.h₀ * bwav G b)).trace.re +
        8 * comC G d ^ 3 * ‖G.h₀‖ * t' ^ 3 := by
    intro x
    obtain ⟨h, hh⟩ : ∃ h, h = cellMap S x G.h₀ := ⟨_, rfl⟩
    have h1 : (D * h).trace = 0 := by
      have := hD.h₀_mul x 1
      rwa [Matrix.mul_one, ← hh] at this
    have h2 : (D * adj A h).trace = 0 := by
      unfold adj
      rw [Matrix.mul_sub, Matrix.trace_sub, hh, hD.h₀_mul, hD.mul_h₀, sub_zero]
    have h3 : (D * adj A (adj A h)).trace.re =
        2 * ∑ b ∈ bondsAt x, (D * ((bwav G b)ᴴ * h * bwav G b)).trace.re := by
      rw [hA, hh, hD.adj_adj_h₀ hL4 x, ← Complex.re_sum]
      simp
    have h4 := norm_adj_three G (loc_cellMap (S := S) x G.h₀) (by simp)
    rw [norm_cellMap, ← hh, ← hA] at h4
    have h5 := hre (rot A t' h - h - t' • adj A h - (t' ^ 2 / 2) • adj A (adj A h))
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re, hsm, hsm, h1, h2, h3] at h5
    have h6 := h5.trans ((rot_three hAh ht' h).trans
      (mul_le_mul_of_nonneg_right h4 (by positivity)))
    rw [← hh, hmove]
    simp only [Complex.zero_re] at h6
    linarith
  have hb : ∀ b : Bond d L, (V * D * Vᴴ * hop S b.1 b.2 0).trace.re ≤
      -(2 * t' * (D * beff G b).trace.re) + 4 * comC G d ^ 2 * kinC C * t' ^ 2 := by
    intro b
    obtain ⟨K, hK⟩ : ∃ K, K = hop S b.1 b.2 0 := ⟨_, rfl⟩
    have h1 : (D * K).trace = 0 :=
      hD.odd_zero (hK ▸ hop_oddAt S hL hL4 (mem_bondsAt.2 (Or.inl rfl)))
    have h2 : (D * adj A K).trace.re = -2 * (D * beff G b).trace.re := by
      rw [hA, hK]
      exact hD.adj_hop hL hL4 b
    have h4 := norm_adj_two G (loc_hop S hL hL4 b) Finset.card_le_two
    rw [← hK, ← hA] at h4
    have h7 : ‖K‖ ≤ kinC C := hK ▸ norm_hop_le S hL hL4 b
    have h5 := hre (rot A t' K - K - t' • adj A K)
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re,
      Complex.sub_re, hsm, h1, h2] at h5
    have h6 := h5.trans ((rot_two hAh ht' K).trans (mul_le_mul_of_nonneg_right
      (h4.trans (mul_le_mul_of_nonneg_left h7 (by positivity))) (by positivity)))
    rw [← hK, hmove]
    simp only [Complex.zero_re] at h6
    linarith
  have hg' : ∀ x : Torus d L, (V * D * Vᴴ * cellMap S x g).trace.re ≤
      (D * cellMap S x g).trace.re + 2 * comC G d * r * t' ^ 3 := by
    intro x
    have h4 := norm_adj_one G (loc_cellMap (S := S) x g) (by simp)
    rw [norm_cellMap, ← hA] at h4
    have h5 := hre (rot A t' (cellMap S x g) - cellMap S x g)
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h5
    have h6 := h5.trans ((rot_one hAh ht' _).trans (mul_le_mul_of_nonneg_right
      (h4.trans (mul_le_mul_of_nonneg_left hgr (by positivity))) ht'))
    rw [hmove]
    linarith
  refine (hdens.ground_le hherm).trans ?_
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
    Matrix.mul_sum, Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum,
    Matrix.trace_sum, Complex.re_sum, Complex.re_sum, Complex.re_sum]
  have s1 := Finset.sum_le_sum fun (x : Torus d L) (_ : x ∈ Finset.univ) => ha x
  have s2 := Finset.sum_le_sum fun (b : Bond d L) (_ : b ∈ Finset.univ) => hb b
  have s3 := Finset.sum_le_sum fun (x : Torus d L) (_ : x ∈ Finset.univ) => hg' x
  have h8 := sum_bondsAt (d := d) (L := L) (R := ℝ) hL4
    fun x b => (D * ((bwav G b)ᴴ * cellMap S x G.h₀ * bwav G b)).trace.re
  have h9 : ∀ b : Bond d L, (D * ((bwav G b)ᴴ * cellMap S b.1 G.h₀ * bwav G b)).trace.re +
      (D * ((bwav G b)ᴴ * cellMap S (bondEnd b) G.h₀ * bwav G b)).trace.re =
        (D * beff G b).trace.re := by
    intro b
    rw [← bwav_h₀_bwav G hL hL4, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
      Complex.add_re]
  simp only [h9] at h8
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h8, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_torus] at s1
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    card_torus] at s2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_torus] at s3
  have s4 := mul_le_mul_of_nonneg_left s2 ht'
  unfold upC
  refine (add_le_add (add_le_add s1 s4) s3).trans (le_of_eq ?_)
  ring

end MeissnerFlux.OneScale
