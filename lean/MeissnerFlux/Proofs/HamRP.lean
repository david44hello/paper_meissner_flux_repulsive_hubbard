-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.HamMirror

/-!
# Reflection positivity of the lattice model

The Hamiltonian with a vector potential on all bonds, its two halves, and the inequality
`Z(A)² ≤ Z(A^L) Z(A^R)`, which is (CS) of the paper without sources.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix

/-! ### Even operators and operators of a set of modes -/

section General

variable {M : Type*} [Fintype M] [LinearOrder M]

theorem parity_conj_mul (X Y : Op M) :
    parity M * (X * Y) * parity M = (parity M * X * parity M) * (parity M * Y * parity M) := by
  calc parity M * (X * Y) * parity M = parity M * X * 1 * Y * parity M := by
        simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by rw [← parity_mul_parity (M := M)]; simp only [Matrix.mul_assoc]

theorem IsEvenOp.add {X Y : Op M} (hX : IsEvenOp X) (hY : IsEvenOp Y) : IsEvenOp (X + Y) := by
  unfold IsEvenOp at *
  rw [Matrix.mul_add, Matrix.add_mul, hX, hY]

theorem IsEvenOp.smul (z : ℂ) {X : Op M} (hX : IsEvenOp X) : IsEvenOp (z • X) := by
  unfold IsEvenOp at *
  rw [Matrix.mul_smul, Matrix.smul_mul, hX]

theorem real_smul_op (r : ℝ) (X : Op M) : r • X = (r : ℂ) • X := by
  ext i k
  simp

theorem IsEvenOp.real_smul (r : ℝ) {X : Op M} (hX : IsEvenOp X) : IsEvenOp (r • X) := by
  rw [real_smul_op]
  exact hX.smul _

theorem isEvenOp_zero : IsEvenOp (0 : Op M) := by simp [IsEvenOp]

theorem IsEvenOp.sum {ι : Type*} (s : Finset ι) (g : ι → Op M) (h : ∀ i ∈ s, IsEvenOp (g i)) :
    IsEvenOp (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isEvenOp_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsOddOp.mul {X Y : Op M} (hX : IsOddOp X) (hY : IsOddOp Y) : IsEvenOp (X * Y) := by
  unfold IsOddOp IsEvenOp at *
  rw [parity_conj_mul, hX, hY, neg_mul_neg]

theorem IsOddOp.smul (z : ℂ) {X : Op M} (hX : IsOddOp X) : IsOddOp (z • X) := by
  unfold IsOddOp at *
  rw [Matrix.mul_smul, Matrix.smul_mul, hX, smul_neg]

theorem parity_conj_list (l : List (Op M)) (h : ∀ X ∈ l, IsOddOp X) :
    parity M * l.prod * parity M = (-1 : ℂ) ^ l.length • l.prod := by
  induction l with
  | nil => simp [parity_mul_parity]
  | cons X l ih =>
    have hX : parity M * X * parity M = -X := h X (by simp)
    rw [List.prod_cons, parity_conj_mul, hX, ih fun Y hY => h Y (by simp [hY]),
      List.length_cons, pow_succ, Matrix.mul_smul, Matrix.neg_mul, smul_neg]
    simp

theorem IsEvenOp.adjoint {X : Op M} (hX : IsEvenOp X) : IsEvenOp Xᴴ := by
  have hP : (parity M)ᴴ = parity M := by
    unfold parity
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    ext s
    simp
  unfold IsEvenOp at *
  have := congrArg Matrix.conjTranspose hX
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP, ← Matrix.mul_assoc] at this

theorem ann_mem_modeAlg {S : Set M} {m : M} (hm : m ∈ S) : ann m ∈ modeAlg S :=
  Algebra.subset_adjoin ⟨m, hm, Or.inl rfl⟩

theorem cre_mem_modeAlg {S : Set M} {m : M} (hm : m ∈ S) : cre m ∈ modeAlg S :=
  Algebra.subset_adjoin ⟨m, hm, Or.inr rfl⟩

theorem number_eq_diagonal (m : M) :
    (1 : Op M) - (2 : ℂ) • (cre m * ann m) =
      Matrix.diagonal fun s => if m ∈ s then (-1 : ℂ) else 1 := by
  have hsq : ∀ t : Finset M, starRingEnd ℂ (jwSign m t) * jwSign m t = 1 := by
    intro t
    unfold jwSign
    rw [map_pow, map_neg, map_one, ← mul_pow]
    simp
  ext s t
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  have hterm : ∀ r, cre m s r * ann m r t =
      if m ∈ s ∧ m ∈ t ∧ r = s.erase m ∧ r = t.erase m then
        starRingEnd ℂ (jwSign m s) * jwSign m t else 0 := by
    intro r
    simp only [cre, ann, Matrix.conjTranspose_apply]
    by_cases h1 : m ∈ s <;> by_cases h2 : m ∈ t <;> by_cases h3 : r = s.erase m <;>
      by_cases h4 : r = t.erase m <;> simp [h1, h2, h3, h4]
  rw [Finset.sum_congr rfl fun r _ => hterm r]
  by_cases hst : s = t
  · subst hst
    by_cases hm : m ∈ s
    · simp only [hm, true_and, and_self, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsq,
        Matrix.one_apply_eq, smul_eq_mul]
      norm_num
    · simp [hm]
  · rw [Matrix.one_apply_ne hst, ite_eq_right hst, Finset.sum_eq_zero]
    · simp
    · intro r _
      rw [ite_eq_right]
      rintro ⟨h1, h2, h3, h4⟩
      exact hst (by rw [← Finset.insert_erase h1, ← h3, h4, Finset.insert_erase h2])

end General

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- Bonds `{x, x + e_j}`, as pairs `(x, j)`. -/
abbrev Bond (d L : ℕ) : Type := Torus d L × Fin d

/-- The second end `x + e_j` of a bond. -/
def bondEnd (b : Bond d L) : Torus d L := b.1 + unitVec b.2

/-- The part `H_x - h Φ_x` of one cell. -/
noncomputable def siteTerm (S : CellData C) (h : ℝ) (x : Torus d L) : Op (Mode d L C) :=
  cellHam S x - (h : ℂ) • pairField S x

/-- The Hamiltonian with a vector potential on all bonds. -/
noncomputable def hamGen (S : CellData C) (t' h : ℝ) (A : Bond d L → ℝ) : Op (Mode d L C) :=
  ∑ x, siteTerm S h x + (t' : ℂ) • ∑ b : Bond d L, hop S b.1 b.2 (A b)

theorem hamiltonian_eq_hamGen (S : CellData C) (t' h : ℝ) (A : Torus d L → ℝ) :
    hamiltonian S t' h A = hamGen S t' h fun b => if b.2 = 0 then A b.1 else 0 := by
  unfold hamiltonian hamGen siteTerm
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Fintype.sum_prod_type_right]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => j = 0)
    (fun j => ∑ x : Torus d L, hop S x j (if j = 0 then A x else 0))]
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin d => j = 0),
      ∑ x : Torus d L, hop S x j (if j = 0 then A x else 0) = ∑ x, hop S x 0 (A x) := by
    rw [Finset.filter_eq' Finset.univ (0 : Fin d)]
    simp
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬j = 0),
      ∑ x : Torus d L, hop S x j (if j = 0 then A x else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d => j ≠ 0), ∑ x : Torus d L, hop S x j 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_filter] at hj
    simp only [hj.2, ite_false]
  simp only [h1, h2, smul_add]
  abel

section Halves

open scoped Classical in
/-- The part of the Hamiltonian in a set of cells. -/
noncomputable def halfHam (S : CellData C) (t' h : ℝ) (P : Set (Torus d L)) (A : Bond d L → ℝ) :
    Op (Mode d L C) :=
  ∑ x ∈ Finset.univ.filter (· ∈ P), siteTerm S h x +
    (t' : ℂ) • ∑ b ∈ Finset.univ.filter (fun b : Bond d L => b.1 ∈ P ∧ bondEnd b ∈ P),
      hop S b.1 b.2 (A b)

/-- The bonds that are cut by the planes. -/
def IsCut (j : Fin d) (a : ZMod L) (b : Bond d L) : Prop :=
  ¬(b.1 ∈ leftHalf j a ∧ bondEnd b ∈ leftHalf j a) ∧
    ¬(b.1 ∉ leftHalf j a ∧ bondEnd b ∉ leftHalf j a)

open scoped Classical in
/-- `A^L`: the potential of the left half together with its mirror image, zero on the cut. -/
noncomputable def foldL (j : Fin d) (a : ZMod L) (A : Bond d L → ℝ) (b : Bond d L) : ℝ :=
  if b.1 ∈ leftHalf j a ∧ bondEnd b ∈ leftHalf j a then A b
  else if b.1 ∉ leftHalf j a ∧ bondEnd b ∉ leftHalf j a then
    bondFlip j b.2 * A (reflBond j a b)
  else 0

open scoped Classical in
/-- `A^R`: the potential of the right half together with its mirror image, zero on the cut. -/
noncomputable def foldR (j : Fin d) (a : ZMod L) (A : Bond d L → ℝ) (b : Bond d L) : ℝ :=
  if b.1 ∉ leftHalf j a ∧ bondEnd b ∉ leftHalf j a then A b
  else if b.1 ∈ leftHalf j a ∧ bondEnd b ∈ leftHalf j a then
    bondFlip j b.2 * A (reflBond j a b)
  else 0

theorem reflBond_reflBond (j : Fin d) (a : ZMod L) (b : Bond d L) :
    reflBond j a (reflBond j a b) = b := by
  obtain ⟨x, l⟩ := b
  by_cases hl : l = j
  · subst hl
    simp only [reflBond, ite_true, reflBond_end, refl_refl]
  · simp only [reflBond, hl, ite_false, refl_refl]

theorem reflBond_mem_iff (hL : Even L) (j : Fin d) (a : ZMod L) (b : Bond d L) :
    ((reflBond j a b).1 ∈ leftHalf j a ∧ bondEnd (reflBond j a b) ∈ leftHalf j a) ↔
      (b.1 ∉ leftHalf j a ∧ bondEnd b ∉ leftHalf j a) := by
  obtain ⟨x, l⟩ := b
  by_cases hl : l = j
  · subst hl
    simp only [reflBond, bondEnd, ite_true, reflBond_end, refl_mem_leftHalf_iff hL]
    exact and_comm
  · simp only [reflBond, bondEnd, hl, ite_false, ← refl_add_unitVec_of_ne hl,
      refl_mem_leftHalf_iff hL]

theorem reflBond_notMem_iff (hL : Even L) (j : Fin d) (a : ZMod L) (b : Bond d L) :
    ((reflBond j a b).1 ∉ leftHalf j a ∧ bondEnd (reflBond j a b) ∉ leftHalf j a) ↔
      (b.1 ∈ leftHalf j a ∧ bondEnd b ∈ leftHalf j a) := by
  rw [← reflBond_mem_iff hL, reflBond_reflBond]

theorem bondFlip_sq (j l : Fin d) (r : ℝ) : bondFlip j l * (bondFlip j l * r) = r := by
  unfold bondFlip
  split_ifs <;> ring

theorem reflBond_snd (j : Fin d) (a : ZMod L) (b : Bond d L) : (reflBond j a b).2 = b.2 := by
  unfold reflBond
  split_ifs with h
  · exact h.symm
  · rfl

variable {S : CellData C} {j : Fin d} {a : ZMod L} {τ : Torus d L → ℤˣ} {W : Op (Mode d L C)}

theorem IsMirrorMap.siteTerm_eq (hW : IsMirrorMap S j a τ W) (hL : Even L) (h : ℝ)
    (x : Torus d L) : mirror W (siteTerm S h x) = siteTerm S h (refl j a x) := by
  unfold siteTerm
  rw [sub_eq_add_neg, ← neg_smul, Mir.add, Mir.smul, hW.cellHam_eq hL, hW.pairField_eq hL,
    map_neg, Complex.conj_ofReal, neg_smul, ← sub_eq_add_neg]

theorem IsMirrorMap.halfHam_eq (hW : IsMirrorMap S j a τ W) (hτ : IsMirrorSigns j a τ)
    (hL : Even L) (hL4 : 4 ≤ L) (t' h : ℝ) (A A' : Bond d L → ℝ)
    (hA : ∀ b : Bond d L, b.1 ∈ leftHalf j a → bondEnd b ∈ leftHalf j a →
      A' (reflBond j a b) = bondFlip j b.2 * A b) :
    mirror W (halfHam S t' h (leftHalf j a) A) = halfHam S t' h (leftHalf j a)ᶜ A' := by
  classical
  unfold halfHam
  rw [Mir.add, Mir.smul, Complex.conj_ofReal, Mir.sum, Mir.sum]
  congr 1
  · refine Finset.sum_nbij' (refl j a) (refl j a) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
        refl_mem_leftHalf_iff hL, not_not] at hx ⊢
      exact hx
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
        refl_mem_leftHalf_iff hL] at hx ⊢
      exact hx
    · intro x _
      exact refl_refl j a x
    · intro x _
      exact refl_refl j a x
    · intro x _
      exact hW.siteTerm_eq hL h x
  · congr 1
    refine Finset.sum_nbij' (reflBond j a) (reflBond j a) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff] at hb ⊢
      exact (reflBond_notMem_iff hL j a b).2 hb
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff] at hb ⊢
      exact (reflBond_mem_iff hL j a b).2 hb
    · intro b _
      exact reflBond_reflBond j a b
    · intro b _
      exact reflBond_reflBond j a b
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rw [hA b hb.1 hb.2]
      exact hW.hop_eq hτ hL4 hb.1 hb.2 (A b)

open scoped Classical in
theorem hamGen_eq_halves (S : CellData C) (t' h : ℝ) (j : Fin d) (a : ZMod L)
    (A : Bond d L → ℝ) :
    hamGen S t' h A = halfHam S t' h (leftHalf j a) A + halfHam S t' h (leftHalf j a)ᶜ A +
      (t' : ℂ) • ∑ b ∈ Finset.univ.filter (IsCut j a), hop S b.1 b.2 (A b) := by
  unfold hamGen halfHam
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ leftHalf j a)
    (siteTerm S h)]
  have hb : ∑ b : Bond d L, hop S b.1 b.2 (A b) =
      ∑ b ∈ Finset.univ.filter (fun b : Bond d L => b.1 ∈ leftHalf j a ∧
          bondEnd b ∈ leftHalf j a), hop S b.1 b.2 (A b) +
      ∑ b ∈ Finset.univ.filter (fun b : Bond d L => b.1 ∈ (leftHalf j a)ᶜ ∧
          bondEnd b ∈ (leftHalf j a)ᶜ), hop S b.1 b.2 (A b) +
      ∑ b ∈ Finset.univ.filter (IsCut j a), hop S b.1 b.2 (A b) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h1 : b.1 ∈ leftHalf j a <;> by_cases h2 : bondEnd b ∈ leftHalf j a <;>
      simp [IsCut, h1, h2]
  rw [hb]
  simp only [Set.mem_compl_iff, smul_add]
  abel

/-! ### The hopping through the planes -/

open scoped Classical in
/-- The end of a cut bond in the left half. -/
noncomputable def leftEnd (j : Fin d) (a : ZMod L) (b : Bond d L) : Torus d L :=
  if b.1 ∈ leftHalf j a then b.1 else bondEnd b

open scoped Classical in
/-- `1` if a cut bond starts in the left half, and `-1` if it ends there. -/
noncomputable def cutOrient (j : Fin d) (a : ZMod L) (b : Bond d L) : ℝ :=
  if b.1 ∈ leftHalf j a then 1 else -1

/-- The labels of the hops through the planes. -/
abbrev CutIndex (C : Type) (j : Fin d) (a : ZMod L) : Type :=
  {b : Bond d L // IsCut j a b} × C × Spin × Bool

/-- The operator of the left half that belongs to a hop through the planes. -/
noncomputable def cutOp (j : Fin d) (a : ZMod L) (r : CutIndex C j a) : Op (Mode d L C) :=
  if r.2.2.2 then cre ⟨leftEnd j a r.1.1, r.2.1, r.2.2.1⟩
  else ann ⟨leftEnd j a r.1.1, r.2.1, r.2.2.1⟩

/-- The phase of a hop through the planes. -/
noncomputable def cutPhase (j : Fin d) (a : ZMod L) (A : Bond d L → ℝ) (r : CutIndex C j a) : ℝ :=
  (if r.2.2.2 then 1 else -1) * (cutOrient j a r.1.1 * A r.1.1)

theorem isCut_cases (hL : Even L) (hL4 : 4 ≤ L) {b : Bond d L} (hb : IsCut j a b) :
    b.2 = j ∧ ((b.1 ∈ leftHalf j a ∧ b.1 j = a) ∨
      (b.1 ∉ leftHalf j a ∧ b.1 j = a + (L / 2 : ℕ))) := by
  obtain ⟨h1, h2⟩ := hb
  have hc := leftHalf_bond_cases hL hL4 j b.2 a b.1
  by_cases h : b.1 ∈ leftHalf j a
  · have := hc.1.1 ⟨h, fun h' => h1 ⟨h, h'⟩⟩
    exact ⟨this.1, Or.inl ⟨h, this.2⟩⟩
  · have := hc.2.1 ⟨h, by by_contra h'; exact h2 ⟨h, h'⟩⟩
    exact ⟨this.1, Or.inr ⟨h, this.2⟩⟩

theorem leftEnd_mem (hL : Even L) (hL4 : 4 ≤ L) {b : Bond d L} (hb : IsCut j a b) :
    leftEnd j a b ∈ leftHalf j a := by
  unfold leftEnd
  split_ifs with h
  · exact h
  · by_contra h'
    exact hb.2 ⟨h, h'⟩

theorem spin_sum {R : Type*} [AddCommMonoid R] (g : Spin → R) :
    ∑ σ, g σ = g Spin.up + g Spin.down := by
  have : (Finset.univ : Finset Spin) = {Spin.up, Spin.down} := rfl
  rw [this, Finset.sum_pair (by decide)]

/-- One hop through the planes, equation (Kcut) of the paper. -/
theorem IsMirrorMap.hop_cut (hW : IsMirrorMap S j a τ W) (hτ : IsMirrorSigns j a τ)
    (hL : Even L) (hL4 : 4 ≤ L) (A : Bond d L → ℝ) (b : {b : Bond d L // IsCut j a b}) :
    hop S b.1.1 b.1.2 (A b.1) = Complex.I • ∑ r : C × Spin × Bool,
      Complex.exp (Complex.I * cutPhase j a A (b, r)) •
        (cutOp j a (b, r) * mirror W (cutOp j a (b, r))) := by
  obtain ⟨⟨x, l⟩, hb⟩ := b
  obtain ⟨hl, hcase⟩ := isCut_cases hL hL4 hb
  simp only at hl hcase
  subst hl
  have hxy := ne_add_unitVec hL4 x l
  have hreflx : refl l a x = x + unitVec l :=
    refl_eq_add_unitVec hL l a x (hcase.imp And.right And.right)
  have hrefly : refl l a (x + unitVec l) = x := by rw [← hreflx, refl_refl]
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  unfold hop
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.sum_bool]
  have hk := unit_sq (S.kappa i)
  have hsb := unit_sq (bondSign x l)
  rcases hcase with ⟨hx, hxa⟩ | ⟨hx, hxa⟩
  · have hs := hτ.cut_first x hxa
    have hne : (⟨x + unitVec l, i, σ⟩ : Mode d L C) ≠ ⟨x, i, σ⟩ := fun e =>
      hxy (congrArg Mode.cell e).symm
    simp only [cutOp, cutPhase, leftEnd, cutOrient, hx, ite_true, Bool.false_eq_true, ite_false,
      hW.ann_eq, hW.cre_eq, reflMode, hreflx, mirrorCoeff, hs, c, cd, one_mul]
    have hswap : cre ⟨x + unitVec l, i, σ⟩ * ann ⟨x, i, σ⟩ =
        -(ann ⟨x, i, σ⟩ * cre (⟨x + unitVec l, i, σ⟩ : Mode d L C)) := by
      rw [ann_mul_cre_of_ne hne.symm, neg_neg]
    rw [hswap]
    simp only [Matrix.mul_smul, smul_add, smul_smul, smul_neg, ← neg_smul]
    congr 2
    · linear_combination (((bondSign x l : ℤ) : ℂ) * ((S.kappa i : ℤ) : ℂ) *
        Complex.exp (Complex.I * A (x, l))) * Complex.I_sq
    · push_cast
      rw [show Complex.I * (-1 * (A (x, l) : ℂ)) = -(Complex.I * A (x, l)) by ring]
      linear_combination (-((bondSign x l : ℤ) : ℂ) * ((S.kappa i : ℤ) : ℂ) *
        Complex.exp (-(Complex.I * A (x, l)))) * Complex.I_sq
  · have hs := hτ.cut_last x hxa
    have hne : (⟨x + unitVec l, i, σ⟩ : Mode d L C) ≠ ⟨x, i, σ⟩ := fun e =>
      hxy (congrArg Mode.cell e).symm
    simp only [cutOp, cutPhase, leftEnd, cutOrient, bondEnd, hx, ite_true, Bool.false_eq_true,
      ite_false, hW.ann_eq, hW.cre_eq, reflMode, hrefly, mirrorCoeff, hs, c, cd, one_mul]
    have hswap : cre ⟨x, i, σ⟩ * ann ⟨x + unitVec l, i, σ⟩ =
        -(ann ⟨x + unitVec l, i, σ⟩ * cre (⟨x, i, σ⟩ : Mode d L C)) := by
      rw [ann_mul_cre_of_ne hne, neg_neg]
    rw [hswap, add_comm]
    simp only [Matrix.mul_smul, smul_add, smul_smul, smul_neg, ← neg_smul]
    congr 2
    · push_cast
      rw [show Complex.I * (-1 * (A (x, l) : ℂ)) = -(Complex.I * A (x, l)) by ring]
      linear_combination (((bondSign x l : ℤ) : ℂ) * ((S.kappa i : ℤ) : ℂ) *
        Complex.exp (-(Complex.I * A (x, l)))) * Complex.I_sq
    · push_cast
      rw [show Complex.I * (-1 * (-1 * (A (x, l) : ℂ))) = Complex.I * A (x, l) by ring]
      linear_combination (-((bondSign x l : ℤ) : ℂ) * ((S.kappa i : ℤ) : ℂ) *
        Complex.exp (Complex.I * A (x, l))) * Complex.I_sq

open scoped Classical in
theorem IsMirrorMap.cut_sum (hW : IsMirrorMap S j a τ W) (hτ : IsMirrorSigns j a τ)
    (hL : Even L) (hL4 : 4 ≤ L) (β t' : ℝ) (A : Bond d L → ℝ) :
    (-β : ℂ) • ((t' : ℂ) • ∑ b ∈ Finset.univ.filter (IsCut j a), hop S b.1 b.2 (A b)) =
      cutTerm W (β * t') (cutOp (C := C) j a) (cutPhase j a A) := by
  unfold cutTerm
  rw [Fintype.sum_prod_type, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hW.hop_cut hτ hL hL4 A b, smul_smul, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_smul]
  congr 1
  push_cast
  ring

end Halves

end MeissnerFlux
