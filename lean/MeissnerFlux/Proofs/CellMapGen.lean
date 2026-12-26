-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.HamRP

/-!
# The creation and annihilation operators generate all operators

Every operator on the Fock space is a polynomial in the creation and annihilation operators. So two
homomorphisms on the operators of one cell are equal if they agree on the letters.
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix

section Generation

variable {M : Type*} [Fintype M] [LinearOrder M]

omit [Fintype M] in
private lemma jwSign_mul_jwSign (m : M) (s : Finset M) : jwSign m s * jwSign m s = 1 := by
  rw [jwSign, ← mul_pow]
  norm_num

omit [Fintype M] in
private lemma star_jwSign_eq (m : M) (s : Finset M) : star (jwSign m s) = jwSign m s := by
  simp [jwSign]

private lemma one_sub_number (m : M) :
    (1 : Op M) - cre m * ann m = Matrix.diagonal fun s => if m ∈ s then (0 : ℂ) else 1 := by
  have key := number_eq_diagonal m
  have htwo : (1 : Op M) - cre m * ann m =
      (1 / 2 : ℂ) • (1 + ((1 : Op M) - (2 : ℂ) • (cre m * ann m))) := by
    module
  rw [htwo, key, ← Matrix.diagonal_one, Matrix.diagonal_add, ← Matrix.diagonal_smul]
  congr 1
  funext s
  by_cases hm : m ∈ s <;> simp [hm]
  norm_num

/-- The projection onto the states without particles in the modes of `F`. -/
private lemma emptyProj_mem (F : Finset M) :
    Matrix.diagonal (fun s : Finset M => if Disjoint F s then (1 : ℂ) else 0) ∈
      modeAlg (Set.univ : Set M) := by
  induction F using Finset.induction_on with
  | empty =>
    have hone : Matrix.diagonal (fun s : Finset M => if Disjoint ∅ s then (1 : ℂ) else 0) = 1 := by
      simp
    rw [hone]
    exact one_mem _
  | insert m F _ ih =>
    have hprod : Matrix.diagonal (fun s : Finset M => if Disjoint (insert m F) s then (1 : ℂ)
        else 0) = (1 - cre m * ann m) *
          Matrix.diagonal (fun s : Finset M => if Disjoint F s then (1 : ℂ) else 0) := by
      rw [one_sub_number, Matrix.diagonal_mul_diagonal]
      congr 1
      funext s
      by_cases hm : m ∈ s <;> by_cases hF : Disjoint F s <;>
        simp [Finset.disjoint_insert_left, hm, hF]
    rw [hprod]
    exact mul_mem (sub_mem (one_mem _) (mul_mem (cre_mem_modeAlg (Set.mem_univ m))
      (ann_mem_modeAlg (Set.mem_univ m)))) ih

private lemma single_empty_mem :
    Matrix.single (∅ : Finset M) (∅ : Finset M) (1 : ℂ) ∈ modeAlg (Set.univ : Set M) := by
  have heq : Matrix.single (∅ : Finset M) (∅ : Finset M) (1 : ℂ) =
      Matrix.diagonal (fun s : Finset M => if Disjoint Finset.univ s then (1 : ℂ) else 0) := by
    have hdisj : ∀ s : Finset M, Disjoint Finset.univ s ↔ s = ∅ := fun s =>
      ⟨fun h => Finset.disjoint_self_iff_empty s |>.1 (h.mono_left (Finset.subset_univ s)),
        fun h => h ▸ Finset.disjoint_empty_right _⟩
    ext s t
    rw [Matrix.single_apply, Matrix.diagonal_apply]
    simp only [hdisj]
    by_cases hs : s = ∅
    · subst hs
      simp
    · simp [hs, Ne.symm hs]
  rw [heq]
  exact emptyProj_mem _

private lemma single_insert_left {m : M} {s : Finset M} (hm : m ∉ s) (u : Finset M) :
    Matrix.single (insert m s) u (1 : ℂ) =
      jwSign m (insert m s) • (cre m * Matrix.single s u (1 : ℂ)) := by
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hb : u = b
  · subst hb
    rw [Matrix.mul_single_apply_same, mul_one, cre, Matrix.conjTranspose_apply, ann,
      Matrix.single_apply]
    by_cases ha : insert m s = a
    · subst ha
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨Finset.mem_insert_self m s,
        (Finset.erase_insert hm).symm⟩, star_jwSign_eq, jwSign_mul_jwSign]
    · rw [ite_eq_right fun h => ha h.1, ite_eq_right, star_zero, mul_zero]
      rintro ⟨hma, rfl⟩
      exact ha (Finset.insert_erase hma)
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm hb), mul_zero, Matrix.single_apply,
      ite_eq_right fun h => hb h.2]

private lemma single_insert_right {m : M} {s : Finset M} (hm : m ∉ s) (u : Finset M) :
    Matrix.single u (insert m s) (1 : ℂ) =
      jwSign m (insert m s) • (Matrix.single u s (1 : ℂ) * ann m) := by
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases ha : u = a
  · subst ha
    rw [Matrix.single_mul_apply_same, one_mul, ann, Matrix.single_apply]
    by_cases hb : insert m s = b
    · subst hb
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨Finset.mem_insert_self m s,
        (Finset.erase_insert hm).symm⟩, jwSign_mul_jwSign]
    · rw [ite_eq_right fun h => hb h.2, ite_eq_right, mul_zero]
      rintro ⟨hmb, rfl⟩
      exact hb (Finset.insert_erase hmb)
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm ha), mul_zero, Matrix.single_apply,
      ite_eq_right fun h => ha h.1]

private lemma single_mem (s t : Finset M) :
    Matrix.single s t (1 : ℂ) ∈ modeAlg (Set.univ : Set M) := by
  have hleft : Matrix.single s ∅ (1 : ℂ) ∈ modeAlg (Set.univ : Set M) := by
    induction s using Finset.induction_on with
    | empty => exact single_empty_mem
    | insert m s hm ih =>
      rw [single_insert_left hm]
      exact Subalgebra.smul_mem _ (mul_mem (cre_mem_modeAlg (Set.mem_univ m)) ih) _
  have hright : Matrix.single ∅ t (1 : ℂ) ∈ modeAlg (Set.univ : Set M) := by
    induction t using Finset.induction_on with
    | empty => exact single_empty_mem
    | insert m t hm ih =>
      rw [single_insert_right hm]
      exact Subalgebra.smul_mem _ (mul_mem ih (ann_mem_modeAlg (Set.mem_univ m))) _
  have hprod := mul_mem hleft hright
  rwa [Matrix.single_mul_single_same, one_mul] at hprod

/-- The creation and annihilation operators of all modes generate all operators. -/
theorem modeAlg_univ : modeAlg (Set.univ : Set M) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun X => ?_
  rw [Matrix.matrix_eq_sum_single X]
  refine sum_mem fun s _ => sum_mem fun t _ => ?_
  have hsmul : Matrix.single s t (X s t) = X s t • Matrix.single s t (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hsmul]
  exact Subalgebra.smul_mem _ (single_mem s t) _

theorem modeAlg_mono {S T : Set M} (hST : S ⊆ T) : modeAlg S ≤ modeAlg T :=
  Algebra.adjoin_mono fun _ ⟨m, hm, hY⟩ => ⟨m, hST hm, hY⟩

end Generation

section OneCell

variable {C : Type} [Fintype C]

/-- The letters generate the operators of one cell. -/
theorem adjoin_singleCell :
    Algebra.adjoin ℂ (Set.range (singleCell : Letter C → Op (Mode 0 1 C))) = ⊤ := by
  rw [eq_top_iff, ← modeAlg_univ]
  refine Algebra.adjoin_mono ?_
  rintro Y ⟨⟨y, i, σ⟩, _, hY⟩
  obtain rfl : y = 0 := Subsingleton.elim _ _
  rcases hY with rfl | rfl
  · exact ⟨(i, σ, false), rfl⟩
  · exact ⟨(i, σ, true), rfl⟩

/-- Two homomorphisms on the operators of one cell are equal if they agree on the letters. -/
theorem singleCell_hom_ext {A : Type*} [Semiring A] [Algebra ℂ A] {φ ψ : Op (Mode 0 1 C) →ₐ[ℂ] A}
    (h : ∀ l : Letter C, φ (singleCell l) = ψ (singleCell l)) : φ = ψ :=
  AlgHom.ext_of_adjoin_eq_top adjoin_singleCell (by rintro _ ⟨l, rfl⟩; exact h l)

/-- Induction over the operators of one cell. -/
theorem singleCell_induction {p : Op (Mode 0 1 C) → Prop} (letter : ∀ l, p (singleCell l))
    (scalar : ∀ r : ℂ, p (algebraMap ℂ _ r)) (add : ∀ X Y, p X → p Y → p (X + Y))
    (mul : ∀ X Y, p X → p Y → p (X * Y)) (X : Op (Mode 0 1 C)) : p X := by
  have hX : X ∈ Algebra.adjoin ℂ (Set.range (singleCell : Letter C → Op (Mode 0 1 C))) := by
    rw [adjoin_singleCell]
    exact Algebra.mem_top
  induction hX using Algebra.adjoin_induction with
  | mem Y hY =>
    obtain ⟨l, rfl⟩ := hY
    exact letter l
  | algebraMap r => exact scalar r
  | add Y Z _ _ hY hZ => exact add Y Z hY hZ
  | mul Y Z _ _ hY hZ => exact mul Y Z hY hZ

end OneCell

end MeissnerFlux
