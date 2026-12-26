-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.OneScalePair
public import MeissnerFlux.Proofs.OneScaleDensity
public import MeissnerFlux.Proofs.LatticeOps

/-!
# The energy of a state with few excited cells is at least the one of the effective interaction

The square is completed in each cell separately, so no rotation is needed here.
-/

@[expose] public section

namespace MeissnerFlux.OneScale

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] {S : CellData C}

/-! ### Bonds -/

open scoped Classical in
/-- The bonds that contain the cell `x`. -/
noncomputable def bondsAt (x : Torus d L) : Finset (Bond d L) :=
  Finset.univ.filter fun b => b.1 = x ∨ bondEnd b = x

theorem mem_bondsAt {x : Torus d L} {b : Bond d L} : b ∈ bondsAt x ↔ b.1 = x ∨ bondEnd b = x := by
  simp [bondsAt]

theorem bond_ne (hL4 : 4 ≤ L) (b : Bond d L) : b.1 ≠ bondEnd b := ne_add_unitVec hL4 b.1 b.2

theorem card_bondsAt (x : Torus d L) : (bondsAt x).card ≤ 2 * d := by
  classical
  have h1 : bondsAt x ⊆ (Finset.univ.image fun j : Fin d => ((x, j) : Bond d L)) ∪
      Finset.univ.image fun j : Fin d => ((x - unitVec j, j) : Bond d L) := by
    intro b hb
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases mem_bondsAt.1 hb with h | h
    · exact Or.inl ⟨b.2, Finset.mem_univ _, by rw [← h]⟩
    · refine Or.inr ⟨b.2, Finset.mem_univ _, ?_⟩
      rw [← h, bondEnd, add_sub_cancel_right]
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
  have h2 : ∀ f : Fin d → Bond d L, (Finset.univ.image f).card ≤ d := fun f =>
    Finset.card_image_le.trans (by simp)
  linarith [h2 fun j => (x, j), h2 fun j => (x - unitVec j, j)]

/-- The sum over the cells and their bonds is the sum over the bonds and their ends. -/
theorem sum_bondsAt (hL4 : 4 ≤ L) {R : Type*} [AddCommMonoid R] (f : Torus d L → Bond d L → R) :
    ∑ x, ∑ b ∈ bondsAt x, f x b = ∑ b : Bond d L, (f b.1 b + f (bondEnd b) b) := by
  classical
  simp only [bondsAt, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hne := bond_ne hL4 b
  rw [← Finset.sum_filter]
  have h1 : (Finset.univ.filter fun x : Torus d L => b.1 = x ∨ bondEnd b = x) =
      {b.1, bondEnd b} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact or_congr eq_comm eq_comm
  rw [h1, Finset.sum_pair hne]

omit [NeZero d] [NeZero L] in
private lemma unitVec_inj (hL4 : 4 ≤ L) {j k : Fin d}
    (h : (unitVec j : Torus d L) = unitVec k) : j = k := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  by_contra hjk
  have h1 := congrFun h j
  simp [unitVec, hjk] at h1

omit [NeZero d] [NeZero L] in
private lemma unitVec_add_ne (hL4 : 4 ≤ L) (j k : Fin d) :
    (unitVec j : Torus d L) + unitVec k ≠ 0 := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  intro h
  have h1 := congrFun h j
  by_cases hjk : j = k
  · subst hjk
    have h2 : ((2 : ℕ) : ZMod L) = 0 := by
      simp only [unitVec, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h1
      rw [← h1]
      norm_num
    have h3 := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 L).1 h2)
    omega
  · simp [unitVec, hjk] at h1

/-- Two different bonds at one cell have different other ends. -/
theorem exists_other_end (hL4 : 4 ≤ L) {x : Torus d L} {b b' : Bond d L} (hb : b ∈ bondsAt x)
    (hb' : b' ∈ bondsAt x) (hne : b ≠ b') :
    ∃ z, (z = b.1 ∨ z = bondEnd b) ∧ z ≠ b'.1 ∧ z ≠ bondEnd b' ∧ z ≠ x := by
  obtain ⟨u, j⟩ := b
  obtain ⟨v, k⟩ := b'
  have h1 := mem_bondsAt.1 hb
  have h2 := mem_bondsAt.1 hb'
  have hj := bond_ne hL4 ((u, j) : Bond d L)
  have hk := bond_ne hL4 ((v, k) : Bond d L)
  simp only [bondEnd] at h1 h2 hj hk ⊢
  rcases h1 with rfl | rfl
  · refine ⟨u + unitVec j, Or.inr rfl, ?_, ?_, hj.symm⟩
    · rcases h2 with rfl | h2
      · exact hj.symm
      · intro h3
        rw [← h3, add_assoc] at h2
        exact unitVec_add_ne hL4 j k (add_eq_left.1 h2)
    · rcases h2 with rfl | h2
      · intro h3
        exact hne (by rw [unitVec_inj hL4 (add_left_cancel h3)])
      · rw [h2]
        exact hj.symm
  · refine ⟨u, Or.inl rfl, ?_, ?_, hj⟩
    · rcases h2 with h2 | h2
      · rw [h2]
        exact hj
      · rintro rfl
        exact hne (by rw [unitVec_inj hL4 (add_left_cancel h2)])
    · rcases h2 with h2 | h2
      · intro h3
        rw [h2, add_assoc] at h3
        exact unitVec_add_ne hL4 j k (left_eq_add.1 h3)
      · rw [h2]
        exact hj

variable (G : GoodCell S)

/-! ### The operators of a bond -/

/-- The first order of the wave operator, with the signs of the bond. -/
noncomputable def bwav (b : Bond d L) : Op (Mode d L C) := bsn b.1 b.2 • wav G b.1 (bondEnd b)

/-- The effective interaction of a bond, with the opposite sign. -/
noncomputable def beff (b : Bond d L) : Op (Mode d L C) := eff G b.1 (bondEnd b)

/-- The projection onto the excited states. -/
theorem excited_eq (x : Torus d L) : excited G x = 1 - dbl G x := by
  unfold excited dbl
  rw [map_sub, map_one]

theorem excited_adjoint (x : Torus d L) : (excited G x)ᴴ = excited G x := by
  rw [excited_eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, dbl_adjoint]

theorem excited_sq (x : Torus d L) : excited G x * excited G x = excited G x := by
  rw [excited_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, dbl_sq]
  simp

theorem norm_bwav_le (b : Bond d L) : ‖bwav G b‖ ≤ wavC G := by
  unfold bwav
  rw [norm_smul, norm_bsn, one_mul]
  exact norm_wav_le G _ _

theorem norm_hop_le (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) (b : Bond d L) :
    ‖hop S b.1 b.2 0‖ ≤ kinC C := by
  rw [hop_eq_kin S hL hL4, norm_smul, norm_bsn, one_mul]
  exact norm_kin_le _ _

theorem h₀_mul_bwav (hL : Even L) (hL4 : 4 ≤ L) (b : Bond d L) :
    (cellMap S b.1 G.h₀ + cellMap S (bondEnd b) G.h₀) * bwav G b =
      hop S b.1 b.2 0 * (dbl G b.1 * dbl G (bondEnd b)) := by
  rw [hop_eq_kin S hL hL4]
  unfold bwav
  rw [Matrix.mul_smul, h₀_mul_wav G (bond_ne hL4 b), Matrix.smul_mul]
  rfl

theorem bwav_mul_dbl (hL4 : 4 ≤ L) {b : Bond d L} {x : Torus d L} (hb : b ∈ bondsAt x) :
    bwav G b * dbl G x = bwav G b := by
  unfold bwav
  rw [Matrix.smul_mul]
  rcases mem_bondsAt.1 hb with rfl | rfl
  · rw [wav_mul_dbl_left G (bond_ne hL4 b)]
  · rw [wav_mul_dbl_right G (bond_ne hL4 b)]

theorem dbl_mul_bwav (hL4 : 4 ≤ L) {b : Bond d L} {x : Torus d L} (hb : b ∈ bondsAt x) :
    dbl G x * bwav G b = 0 := by
  unfold bwav
  rw [Matrix.mul_smul]
  rcases mem_bondsAt.1 hb with rfl | rfl
  · rw [dbl_mul_wav_left G (bond_ne hL4 b), smul_zero]
  · rw [dbl_mul_wav_right G (bond_ne hL4 b), smul_zero]

theorem hop_mul_bwav (hL : Even L) (hL4 : 4 ≤ L) (b : Bond d L) :
    dbl G b.1 * dbl G (bondEnd b) * (hop S b.1 b.2 0 * bwav G b) = beff G b := by
  rw [hop_eq_kin S hL hL4]
  unfold bwav beff
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, bsn_sq, one_smul]
  exact kin_mul_wav G (bond_ne hL4 b)

theorem dbl_comm_dbl (hL4 : 4 ≤ L) (b : Bond d L) :
    dbl G b.1 * dbl G (bondEnd b) = dbl G (bondEnd b) * dbl G b.1 :=
  dbl_comm G (bond_ne hL4 b) _

/-- `B† (h_x + h_y) B = Π K B`. -/
theorem bwav_h₀_bwav (hL : Even L) (hL4 : 4 ≤ L) (b : Bond d L) :
    (bwav G b)ᴴ * (cellMap S b.1 G.h₀ + cellMap S (bondEnd b) G.h₀) * bwav G b = beff G b := by
  have h1 : ((cellMap S b.1 G.h₀ + cellMap S (bondEnd b) G.h₀) * bwav G b)ᴴ =
      (bwav G b)ᴴ * (cellMap S b.1 G.h₀ + cellMap S (bondEnd b) G.h₀) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, cellMap_adjoint, cellMap_adjoint,
      (h₀_isHermitian G).eq]
  rw [← h1, h₀_mul_bwav G hL hL4, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, dbl_adjoint,
    dbl_adjoint, (hop_isHermitian S _ _ _).eq, ← dbl_comm_dbl G hL4, Matrix.mul_assoc,
    hop_mul_bwav G hL hL4]

theorem hop_oddAt (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) {b : Bond d L} {x : Torus d L}
    (hb : b ∈ bondsAt x) : OddAt S x (hop S b.1 b.2 0) := by
  rw [hop_eq_kin S hL hL4]
  refine OddAt.smul _ ?_
  rcases mem_bondsAt.1 hb with rfl | rfl
  · exact kin_oddAt_left (bond_ne hL4 b)
  · exact kin_oddAt_right (bond_ne hL4 b)

theorem bwav_oddAt (hL4 : 4 ≤ L) {b : Bond d L} {x : Torus d L} (hb : b ∈ bondsAt x) :
    OddAt S x (bwav G b) := by
  refine OddAt.smul _ ?_
  rcases mem_bondsAt.1 hb with rfl | rfl
  · exact wav_oddAt_left G (bond_ne hL4 b)
  · exact wav_oddAt_right G (bond_ne hL4 b)

theorem evenAt_of_mem {P : Set (Torus d L)} {z : Torus d L} (hz : z ∉ P) {Y : Op (Mode d L C)}
    (hY : Y ∈ modeAlg (cellModes C P)) : EvenAt S z Y := by
  have h : cpar S z * Y = Y * cpar S z := cellMap_commute S parity_even hz hY
  unfold EvenAt
  rw [h, Matrix.mul_assoc, cpar_sq, Matrix.mul_one]

theorem bwav_evenAt {b : Bond d L} {z : Torus d L} (h1 : z ≠ b.1) (h2 : z ≠ bondEnd b) :
    EvenAt S z (bwav G b) :=
  evenAt_of_mem (P := {b.1, bondEnd b}) (by simp [h1, h2])
    (Subalgebra.smul_mem _ (wav_mem G _ _) _)

/-- The product of two different bonds at the cell `x` is odd in some cell. -/
theorem cross_oddAt (hL4 : 4 ≤ L) {x : Torus d L} {b b' : Bond d L} (hb : b ∈ bondsAt x)
    (hb' : b' ∈ bondsAt x) (hne : b ≠ b') (X : CellOp C) :
    ∃ z, OddAt S z ((bwav G b)ᴴ * cellMap S x X * bwav G b') := by
  obtain ⟨z, hz, h1, h2, h3⟩ := exists_other_end hL4 hb hb' hne
  refine ⟨z, OddAt.mul_even (OddAt.mul_even (OddAt.adjoint ?_) (evenAt_cellMap h3 X))
    (bwav_evenAt G h1 h2)⟩
  exact bwav_oddAt G hL4 (mem_bondsAt.2 (hz.imp Eq.symm Eq.symm))

/-- An odd operator vanishes between two projections onto the doublet. -/
theorem dbl_odd_dbl {x : Torus d L} {X : Op (Mode d L C)} (hX : OddAt S x X) :
    dbl G x * X * dbl G x = 0 := by
  have h1 : dbl G x * cpar S x = dbl G x := by
    unfold dbl cpar
    rw [← map_mul, proj_parity]
  have h2 : cpar S x * dbl G x = dbl G x := by
    unfold dbl cpar
    rw [← map_mul, parity_proj]
  have h3 : dbl G x * X * dbl G x = -(dbl G x * X * dbl G x) := by
    calc dbl G x * X * dbl G x = dbl G x * cpar S x * X * (cpar S x * dbl G x) := by rw [h1, h2]
      _ = dbl G x * (cpar S x * X * cpar S x) * dbl G x := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hX]; simp
  have h4 : (2 : ℂ) • (dbl G x * X * dbl G x) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h3]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

/-! ### States with few excited cells -/

/-- A state in which every cell is excited with probability at most `q²`. -/
structure IsCalm (D : Op (Mode d L C)) (q : ℝ) : Prop where
  dens : IsDens D
  nonneg : 0 ≤ q
  exc : ∀ x, (D * excited G x).trace.re ≤ q ^ 2

variable {G} {D : Op (Mode d L C)} {q : ℝ}

theorem IsCalm.norm_exc_mul (hD : IsCalm G D q) (x : Torus d L) (X : Op (Mode d L C)) :
    ‖(D * (excited G x * X)).trace‖ ≤ ‖X‖ * q :=
  hD.dens.norm_proj_mul_le (excited_adjoint G x) (excited_sq G x) hD.nonneg (hD.exc x) X

theorem IsCalm.norm_mul_exc (hD : IsCalm G D q) (x : Torus d L) (X : Op (Mode d L C)) :
    ‖(D * (X * excited G x)).trace‖ ≤ ‖X‖ * q :=
  hD.dens.norm_mul_proj_le (excited_adjoint G x) (excited_sq G x) hD.nonneg (hD.exc x) X

theorem norm_dbl_le (x : Torus d L) : ‖dbl G x‖ ≤ 1 := by
  have h1 : ‖dbl G x‖ * ‖dbl G x‖ = ‖dbl G x‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, dbl_adjoint, dbl_sq]
  nlinarith [norm_nonneg (dbl G x)]

/-- The mean value of an operator that is odd in one cell. -/
theorem IsCalm.norm_odd (hD : IsCalm G D q) {x : Torus d L} {X : Op (Mode d L C)}
    (hX : OddAt S x X) : ‖(D * X).trace‖ ≤ 2 * ‖X‖ * q := by
  have h1 : X = excited G x * X + dbl G x * X * excited G x := by
    have h2 := dbl_odd_dbl G hX
    rw [excited_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h2, sub_zero,
      sub_add_cancel]
  have h3 := hD.norm_exc_mul x X
  have h4 := hD.norm_mul_exc x (dbl G x * X)
  have h5 : ‖dbl G x * X‖ ≤ ‖X‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    have := norm_dbl_le (G := G) x
    nlinarith [norm_nonneg X]
  have h6 : (D * X).trace = (D * (excited G x * X)).trace +
      (D * (dbl G x * X * excited G x)).trace := by
    rw [← Matrix.trace_add, ← Matrix.mul_add, ← h1]
  rw [h6]
  refine (norm_add_le _ _).trans ?_
  nlinarith [hD.nonneg]

/-- The hopping, up to its part that joins the doublets with excited states, is of second order in
the excitations. -/
theorem IsCalm.hop_split (hD : IsCalm G D q) (hL : Even L) (hL4 : 4 ≤ L) (b : Bond d L) :
    |(D * hop S b.1 b.2 0).trace.re -
      2 * (D * (hop S b.1 b.2 0 * (dbl G b.1 * dbl G (bondEnd b)))).trace.re| ≤
        2 * kinC C * q ^ 2 := by
  obtain ⟨K, hK⟩ : ∃ K, K = hop S b.1 b.2 0 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = dbl G b.1 * dbl G (bondEnd b) := ⟨_, rfl⟩
  have hodd : OddAt S b.1 K := hK ▸ hop_oddAt S hL hL4 (mem_bondsAt.2 (Or.inl rfl))
  have hKh : Kᴴ = K := hK ▸ (hop_isHermitian S _ _ _).eq
  have hKn : ‖K‖ ≤ kinC C := hK ▸ norm_hop_le S hL hL4 b
  have hcomm := dbl_comm_dbl G hL4 b
  have hPh : Pᴴ = P := by
    rw [hP, Matrix.conjTranspose_mul, dbl_adjoint, dbl_adjoint, hcomm]
  have hPP : P * P = P := by
    rw [hP]
    calc _ = dbl G b.1 * (dbl G (bondEnd b) * dbl G b.1) * dbl G (bondEnd b) := by
          simp only [Matrix.mul_assoc]
      _ = (dbl G b.1 * dbl G b.1) * (dbl G (bondEnd b) * dbl G (bondEnd b)) := by
          rw [← hcomm]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [dbl_sq, dbl_sq]
  have hPKP : P * K * P = 0 := by
    have h1 := dbl_odd_dbl G hodd
    calc P * K * P = dbl G (bondEnd b) * (dbl G b.1 * K * dbl G b.1) * dbl G (bondEnd b) := by
          conv_lhs => rw [hP]
          nth_rewrite 1 [hcomm]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1]; simp
  have hE : (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hEE : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hPP]
    simp
  have hsplit : K = K * P + (K * P)ᴴ + (1 - P) * K * (1 - P) := by
    have h1 : K * P + P * K + (1 - P) * K * (1 - P) = K + P * K * P := by noncomm_ring
    rw [Matrix.conjTranspose_mul, hKh, hPh, h1, hPKP, add_zero]
  have hsmall : (D * (1 - P)).trace.re ≤ (Real.sqrt 2 * q) ^ 2 := by
    have h1 : (excited G b.1 + excited G (bondEnd b) - (1 - P)).PosSemidef := by
      have h2 : excited G b.1 + excited G (bondEnd b) - (1 - P) =
          (excited G (bondEnd b) * excited G b.1)ᴴ * (excited G (bondEnd b) * excited G b.1) := by
        have h3 : excited G b.1 * excited G (bondEnd b) =
            excited G b.1 + excited G (bondEnd b) - (1 - P) := by
          rw [excited_eq, excited_eq, hP]
          noncomm_ring
        have h4 : excited G b.1 * excited G (bondEnd b) =
            excited G (bondEnd b) * excited G b.1 := by
          rw [h3, excited_eq, excited_eq, hP, hcomm]
          noncomm_ring
        rw [← h3, Matrix.conjTranspose_mul, excited_adjoint, excited_adjoint]
        symm
        calc _ = excited G b.1 * (excited G (bondEnd b) * excited G (bondEnd b)) *
              excited G b.1 := by simp only [Matrix.mul_assoc]
          _ = excited G b.1 * (excited G b.1 * excited G (bondEnd b)) := by
              rw [excited_sq, Matrix.mul_assoc, ← h4]
          _ = _ := by rw [← Matrix.mul_assoc, excited_sq]
      rw [h2]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have h5 := hD.dens.mono h1
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re] at h5
    have h6 := hD.exc b.1
    have h7 := hD.exc (bondEnd b)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have h8 := hD.dens.norm_proj_mul_proj_le hE hEE hE hEE
    (mul_nonneg (Real.sqrt_nonneg 2) hD.nonneg) hsmall hsmall K
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at h8
  have h9 : (D * K).trace.re = 2 * (D * (K * P)).trace.re +
      (D * ((1 - P) * K * (1 - P))).trace.re := by
    have h10 : (D * K).trace.re = (D * (K * P + (K * P)ᴴ + (1 - P) * K * (1 - P))).trace.re := by
      rw [← hsplit]
    rw [h10, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re,
      Complex.add_re, hD.dens.re_adjoint]
    ring
  rw [← hK, ← hP, h9, add_sub_cancel_left]
  refine (Complex.abs_re_le_norm _).trans (h8.trans ?_)
  nlinarith [sq_nonneg q]

theorem card_torus (d L : ℕ) [NeZero L] : (Fintype.card (Torus d L) : ℝ) = (L : ℝ) ^ d := by
  simp [ZMod.card]

/-- The square in the cell `x`. -/
private lemma IsCalm.cell_square (hL4 : 4 ≤ L) (hD : IsCalm G D q) {t' : ℝ} (x : Torus d L) :
    0 ≤ (D * cellMap S x G.h₀).trace.re +
      2 * t' * ∑ b ∈ bondsAt x, (D * (cellMap S x G.h₀ * bwav G b)).trace.re +
      t' ^ 2 * ∑ b ∈ bondsAt x, (D * ((bwav G b)ᴴ * cellMap S x G.h₀ * bwav G b)).trace.re +
      8 * d ^ 2 * wavC G ^ 2 * ‖G.h₀‖ * t' ^ 2 * q := by
  classical
  obtain ⟨h, hh⟩ : ∃ h, h = cellMap S x G.h₀ := ⟨_, rfl⟩
  have hherm : hᴴ = h := by rw [hh, cellMap_adjoint, (h₀_isHermitian G).eq]
  have hnorm : ‖h‖ = ‖G.h₀‖ := by rw [hh, norm_cellMap]
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ b ∈ bondsAt x, bwav G b := ⟨_, rfl⟩
  have hpos : (h : Op (Mode d L C)).PosSemidef := hh ▸ cellMap_posSemidef S x (h₀_posSemidef G)
  have h1 := hD.dens.nonneg (hpos.conjTranspose_mul_mul_same (1 + (t' : ℂ) • B))
  have h2 : (1 + (t' : ℂ) • B)ᴴ * h * (1 + (t' : ℂ) • B) =
      h + (t' : ℂ) • (h * B + (h * B)ᴴ) + ((t' ^ 2 : ℝ) : ℂ) • (Bᴴ * h * B) := by
    have h3 : star (t' : ℂ) = t' := Complex.conj_ofReal t'
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, h3,
      Matrix.conjTranspose_mul, hherm]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, smul_add]
    push_cast
    rw [sq]
    abel
  have h4 : (D * (Bᴴ * h * B)).trace.re =
      ∑ b ∈ bondsAt x, ∑ b' ∈ bondsAt x, (D * ((bwav G b)ᴴ * h * bwav G b')).trace.re := by
    rw [hB, Matrix.conjTranspose_sum]
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rw [Finset.sum_comm]
  have h5 : ∀ b ∈ bondsAt x, ∑ b' ∈ bondsAt x, (D * ((bwav G b)ᴴ * h * bwav G b')).trace.re ≤
      (D * ((bwav G b)ᴴ * h * bwav G b)).trace.re +
        2 * d * (2 * (wavC G ^ 2 * ‖G.h₀‖) * q) := by
    intro b hb
    rw [← Finset.add_sum_erase _ _ hb]
    refine add_le_add_right ?_ _
    have h6 : ∀ b' ∈ (bondsAt x).erase b, (D * ((bwav G b)ᴴ * h * bwav G b')).trace.re ≤
        2 * (wavC G ^ 2 * ‖G.h₀‖) * q := by
      intro b' hb'
      obtain ⟨hne, hb'⟩ := Finset.mem_erase.1 hb'
      obtain ⟨z, hz⟩ := cross_oddAt G hL4 hb hb' hne.symm G.h₀
      rw [← hh] at hz
      refine (Complex.re_le_norm _).trans ((hD.norm_odd hz).trans ?_)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ two_pos.le) hD.nonneg
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
      rw [Matrix.l2_opNorm_conjTranspose, hnorm]
      calc ‖bwav G b‖ * ‖G.h₀‖ * ‖bwav G b'‖ ≤ wavC G * ‖G.h₀‖ * wavC G := by
            have := wavC_nonneg G
            gcongr
            · exact norm_bwav_le G b
            · exact norm_bwav_le G b'
        _ = _ := by ring
    refine (Finset.sum_le_card_nsmul _ _ _ h6).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ ?_
    · have h7 := (Finset.card_le_card (Finset.erase_subset b (bondsAt x))).trans (card_bondsAt x)
      exact_mod_cast h7
    · have := hD.nonneg
      positivity
  have h8 : (D * (Bᴴ * h * B)).trace.re ≤
      ∑ b ∈ bondsAt x, (D * ((bwav G b)ᴴ * h * bwav G b)).trace.re +
        8 * d ^ 2 * wavC G ^ 2 * ‖G.h₀‖ * q := by
    rw [h4]
    refine (Finset.sum_le_sum h5).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    refine add_le_add_right ?_ _
    have h9 : ((bondsAt x).card : ℝ) ≤ 2 * d := by exact_mod_cast card_bondsAt x
    have h10 : 0 ≤ 2 * d * (2 * (wavC G ^ 2 * ‖G.h₀‖) * q) := by
      have := hD.nonneg
      positivity
    calc _ ≤ 2 * (d : ℝ) * (2 * d * (2 * (wavC G ^ 2 * ‖G.h₀‖) * q)) :=
          mul_le_mul_of_nonneg_right h9 h10
      _ = _ := by ring
  have h11 : (D * (h * B)).trace.re = ∑ b ∈ bondsAt x, (D * (h * bwav G b)).trace.re := by
    rw [hB]
    simp only [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  rw [h2, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add,
    smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, Complex.add_re, hD.dens.re_adjoint, h11] at h1
  rw [← hh]
  nlinarith [mul_le_mul_of_nonneg_left h8 (sq_nonneg t')]

/-- **The lower bound for the energy** (the use of Proposition 7.4). -/
theorem IsCalm.lower (hL : Even L) (hL4 : 4 ≤ L) (hD : IsCalm G D q) {t' : ℝ} (ht' : 0 ≤ t') :
    -(t' ^ 2 * ∑ b : Bond d L, (D * beff G b).trace.re) -
        (2 * d * kinC C * t' * q ^ 2 + 8 * d ^ 2 * wavC G ^ 2 * ‖G.h₀‖ * t' ^ 2 * q) *
          (L : ℝ) ^ d ≤
      ∑ x : Torus d L, (D * cellMap S x G.h₀).trace.re +
        t' * ∑ b : Bond d L, (D * hop S b.1 b.2 0).trace.re := by
  have h1 := Finset.sum_nonneg fun (x : Torus d L) (_ : x ∈ Finset.univ) =>
    hD.cell_square (t' := t') hL4 x
  have h7 := sum_bondsAt (d := d) (L := L) (R := ℝ) hL4
    fun x b => (D * (cellMap S x G.h₀ * bwav G b)).trace.re
  have h8 := sum_bondsAt (d := d) (L := L) (R := ℝ) hL4
    fun x b => (D * ((bwav G b)ᴴ * cellMap S x G.h₀ * bwav G b)).trace.re
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  rw [h7, h8, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_torus] at h1
  have h2 : ∀ b : Bond d L, (D * (cellMap S b.1 G.h₀ * bwav G b)).trace.re +
      (D * (cellMap S (bondEnd b) G.h₀ * bwav G b)).trace.re =
        (D * (hop S b.1 b.2 0 * (dbl G b.1 * dbl G (bondEnd b)))).trace.re := by
    intro b
    rw [← h₀_mul_bwav G hL hL4, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have h3 : ∀ b : Bond d L, (D * ((bwav G b)ᴴ * cellMap S b.1 G.h₀ * bwav G b)).trace.re +
      (D * ((bwav G b)ᴴ * cellMap S (bondEnd b) G.h₀ * bwav G b)).trace.re =
        (D * beff G b).trace.re := by
    intro b
    rw [← bwav_h₀_bwav G hL hL4, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
      Complex.add_re]
  simp only [h2, h3] at h1
  have h4 : 2 * ∑ b : Bond d L,
      (D * (hop S b.1 b.2 0 * (dbl G b.1 * dbl G (bondEnd b)))).trace.re ≤
        ∑ b : Bond d L, (D * hop S b.1 b.2 0).trace.re +
          (L : ℝ) ^ d * d * (2 * kinC C * q ^ 2) := by
    have h5 : ∀ b : Bond d L,
        2 * (D * (hop S b.1 b.2 0 * (dbl G b.1 * dbl G (bondEnd b)))).trace.re ≤
          (D * hop S b.1 b.2 0).trace.re + 2 * kinC C * q ^ 2 := by
      intro b
      have := (abs_le.1 (hD.hop_split hL hL4 b)).1
      linarith
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun b _ => h5 b).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_fin]
    push_cast
    rw [card_torus]
  have h6 := mul_le_mul_of_nonneg_left h4 ht'
  nlinarith [h1, h6]

end MeissnerFlux.OneScale
