-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.MirrorMap

/-!
# The mirror image of the Hamiltonian (Lemma 2.2) and the hopping through the planes
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- What the signs `τ` have to satisfy, for the planes at `x_j = a`. -/
structure IsMirrorSigns (j : Fin d) (a : ZMod L) (τ : Torus d L → ℤˣ) : Prop where
  inside : ∀ x l, x ∈ leftHalf j a → x + unitVec l ∈ leftHalf j a →
    τ x * τ (x + unitVec l) =
      -(bondSign x l * bondSign (reflBond j a (x, l)).1 (reflBond j a (x, l)).2)
  cut_first : ∀ x : Torus d L, x j = a → τ x = bondSign x j
  cut_last : ∀ x : Torus d L, x j = a + (L / 2 : ℕ) → τ (x + unitVec j) = bondSign x j

/-- `W` realizes the map `Θ` with the signs `τ`. -/
structure IsMirrorMap (S : CellData C) (j : Fin d) (a : ZMod L) (τ : Torus d L → ℤˣ)
    (W : Op (Mode d L C)) : Prop where
  unitary : Wᴴ * W = 1
  ann_eq : ∀ m, mirror W (ann m) = mirrorCoeff S τ m • cre (reflMode j a m)

variable {S : CellData C} {j : Fin d} {a : ZMod L} {τ : Torus d L → ℤˣ} {W : Op (Mode d L C)}

theorem conj_mirrorCoeff (m : Mode d L C) :
    starRingEnd ℂ (mirrorCoeff S τ m) = -mirrorCoeff S τ m := by
  unfold mirrorCoeff
  rw [map_mul, map_mul, conj_unit, conj_unit, Complex.conj_I]
  ring

theorem mirrorCoeff_sq (m : Mode d L C) : mirrorCoeff S τ m * mirrorCoeff S τ m = -1 := by
  have h := mirrorCoeff_mul_conj S τ m
  rw [conj_mirrorCoeff] at h
  linear_combination -h

theorem IsMirrorMap.cre_eq (h : IsMirrorMap S j a τ W) (m : Mode d L C) :
    mirror W (cre m) = -mirrorCoeff S τ m • ann (reflMode j a m) := by
  unfold cre
  rw [Mir.adjoint, h.ann_eq, Matrix.conjTranspose_smul]
  have : star (mirrorCoeff S τ m) = -mirrorCoeff S τ m := conj_mirrorCoeff m
  rw [this]
  congr 1
  exact Matrix.conjTranspose_conjTranspose _

/-! ### The cells -/

theorem eps_eq_or (x : Torus d L) : eps x = 1 ∨ eps x = -1 := Int.units_eq_one_or _

theorem IsMirrorMap.cellLetter_eq (h : IsMirrorMap S j a τ W) (hL : Even L) (x : Torus d L)
    (l : Letter C) :
    mirror W (cellLetter S x l) =
      ((if l.2.2 then -1 else 1) * (Complex.I * (((τ x : ℤˣ) : ℤ) : ℂ) * ((eps x : ℤ) : ℂ))) •
        cellLetter S (refl j a x) l := by
  obtain ⟨i, σ, b⟩ := l
  have hk := unit_sq (S.kappa i)
  have hne : ((-1 : ℤˣ) = 1) = False := by simp
  rcases eps_eq_or x with hx | hx <;> cases b <;>
    simp only [cellLetter, eps_refl hL, hx, neg_neg, hne, if_true, if_false, c, cd,
      Bool.false_eq_true, Mir.smul, h.ann_eq, h.cre_eq, conj_unit, smul_smul, reflMode,
      mirrorCoeff] <;>
    congr 1 <;> push_cast <;> first | ring | skip
  · linear_combination (-Complex.I * (((τ x : ℤˣ) : ℤ) : ℂ)) * hk
  · linear_combination (Complex.I * (((τ x : ℤˣ) : ℤ) : ℂ)) * hk

theorem list_smul_prod {R : Type*} [Ring R] [Algebra ℂ R] {α : Type*} (z : α → ℂ) (g : α → R)
    (w : List α) : (w.map fun l => z l • g l).prod = (w.map z).prod • (w.map g).prod := by
  induction w with
  | nil => simp
  | cons b w ih => simp [ih, smul_smul, mul_comm]

theorem prod_sign_word (u : ℂ) (w : List (Letter C)) :
    (w.map fun l => (if l.2.2 then (-1 : ℂ) else 1) * u).prod =
      (-1) ^ (w.countP fun l => l.2.2) * u ^ w.length := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.countP_cons, List.length_cons]
    cases b.2.2 <;> simp <;> ring

theorem IsMirrorMap.cellHam_eq (h : IsMirrorMap S j a τ W) (hL : Even L) (x : Torus d L) :
    mirror W (cellHam S x) = cellHam S (refl j a x) := by
  unfold cellHam CellPoly.eval
  rw [Finsupp.sum, Finsupp.sum, Mir.sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Mir.real_smul, Mir.list_prod h.unitary, List.map_map]
  congr 1
  have e : (mirror W ∘ cellLetter S x) = fun l => ((if l.2.2 then (-1 : ℂ) else 1) *
      (Complex.I * (((τ x : ℤˣ) : ℤ) : ℂ) * ((eps x : ℤ) : ℂ))) •
        cellLetter S (refl j a x) l := funext fun l => h.cellLetter_eq hL x l
  rw [e, list_smul_prod, prod_sign_word]
  have hb := S.ham_balanced w hw
  have hlen : w.length = 2 * w.countP fun l => l.2.2 := by
    have := List.length_eq_countP_add_countP (fun l : Letter C => l.2.2) (l := w)
    simp only [Bool.not_eq_true, Bool.decide_eq_false] at this
    omega
  have hu : (Complex.I * (((τ x : ℤˣ) : ℤ) : ℂ) * ((eps x : ℤ) : ℂ)) ^ 2 = -1 := by
    linear_combination Complex.I_sq * (((τ x : ℤˣ) : ℤ) : ℂ) ^ 2 * ((eps x : ℤ) : ℂ) ^ 2 -
      unit_sq (τ x) * ((eps x : ℤ) : ℂ) ^ 2 - unit_sq (eps x)
  rw [hlen, pow_mul, hu, ← mul_pow]
  simp

theorem kappa_mul_of_ne {i k : C} (h : S.kappa i ≠ S.kappa k) :
    ((S.kappa i : ℤ) : ℂ) * ((S.kappa k : ℤ) : ℂ) = -1 := by
  rcases Int.units_eq_one_or (S.kappa i) with h1 | h1 <;>
    rcases Int.units_eq_one_or (S.kappa k) with h2 | h2 <;> simp_all

theorem cre_mul_cre_eq (m n : Mode d L C) : cre m * cre n = -(ann m * ann n)ᴴ := by
  have h1 := congrArg Matrix.conjTranspose ((isCar_ann (M := Mode d L C)).anti m n)
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_zero] at h1
  rw [show cre m * cre n = (ann n * ann m)ᴴ from (Matrix.conjTranspose_mul _ _).symm]
  exact eq_neg_of_add_eq_zero_right h1

theorem IsMirrorMap.pairField_eq (h : IsMirrorMap S j a τ W) (hL : Even L) (x : Torus d L) :
    mirror W (pairField S x) = pairField S (refl j a x) := by
  unfold pairField
  rw [Mir.smul, conj_unit, eps_refl hL, Mir.sum]
  rw [Units.val_neg, Int.cast_neg, neg_smul, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Mir.sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hik : S.kappa i = S.kappa k
  · rw [S.f_eq_zero i k hik]
    simp [Mir.zero]
  have hc : mirror W (c x i Spin.up * c x k Spin.down) =
      -(c (refl j a x) i Spin.up * c (refl j a x) k Spin.down)ᴴ := by
    rw [Mir.mul h.unitary, h.ann_eq, h.ann_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have : mirrorCoeff S τ ⟨x, i, Spin.up⟩ * mirrorCoeff S τ ⟨x, k, Spin.down⟩ = 1 := by
      unfold mirrorCoeff
      linear_combination (Complex.I ^ 2 * (((τ x : ℤˣ) : ℤ) : ℂ) * (((τ x : ℤˣ) : ℤ) : ℂ)) *
        kappa_mul_of_ne hik - (((τ x : ℤˣ) : ℤ) : ℂ) * (((τ x : ℤˣ) : ℤ) : ℂ) * Complex.I_sq +
        unit_sq (τ x)
    rw [this, one_smul, cre_mul_cre_eq]
    rfl
  rw [Mir.smul, Complex.conj_ofReal, Mir.add, Mir.adjoint, hc, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_conjTranspose, ← smul_neg]
  congr 1
  abel

/-! ### The bonds -/

theorem ne_add_unitVec (hL4 : 4 ≤ L) (x : Torus d L) (l : Fin d) : x ≠ x + unitVec l := by
  intro h
  have h1 := congrFun h l
  haveI : Fact (1 < L) := ⟨by omega⟩
  simp [unitVec] at h1

theorem ann_mul_cre_of_ne {m n : Mode d L C} (h : m ≠ n) : ann m * cre n = -(cre n * ann m) := by
  have := (isCar_ann (M := Mode d L C)).mixed m n
  rw [ite_eq_right h] at this
  exact eq_neg_of_add_eq_zero_left this

theorem conj_exp_I (A : ℝ) : starRingEnd ℂ (Complex.exp (Complex.I * A)) =
    Complex.exp (-(Complex.I * A)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

theorem conj_exp_neg_I (A : ℝ) : starRingEnd ℂ (Complex.exp (-(Complex.I * A))) =
    Complex.exp (Complex.I * A) := by
  rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]

/-- The sign of the potential on the mirror image of a bond in the direction `e_l`. -/
def bondFlip (j l : Fin d) : ℝ := if l = j then -1 else 1

theorem reflBond_end (j : Fin d) (a : ZMod L) (x : Torus d L) :
    refl j a (x + unitVec j) + unitVec j = refl j a x := by
  funext l
  by_cases hl : l = j
  · subst hl
    simp [refl, unitVec]
    ring
  · simp [refl, unitVec, hl]

theorem refl_add_unitVec_of_ne {j l : Fin d} (hl : l ≠ j) (a : ZMod L) (x : Torus d L) :
    refl j a (x + unitVec l) = refl j a x + unitVec l := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp [refl, unitVec, Ne.symm hl]
  · simp [refl, unitVec, hk]

theorem IsMirrorMap.hop_eq (h : IsMirrorMap S j a τ W) (hτ : IsMirrorSigns j a τ) (hL4 : 4 ≤ L)
    {x : Torus d L} {l : Fin d} (hx : x ∈ leftHalf j a) (hy : x + unitVec l ∈ leftHalf j a)
    (A : ℝ) :
    mirror W (hop S x l A) =
      hop S (reflBond j a (x, l)).1 (reflBond j a (x, l)).2 (bondFlip j l * A) := by
  have hs := congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) (hτ.inside x l hx hy)
  simp only [Units.val_mul, Units.val_neg, Int.cast_mul, Int.cast_neg] at hs
  have hsb := unit_sq (bondSign x l)
  have hne : ∀ i σ, (⟨refl j a x, i, σ⟩ : Mode d L C) ≠ ⟨refl j a (x + unitVec l), i, σ⟩ := by
    intro i σ e
    have e1 : refl j a x = refl j a (x + unitVec l) := congrArg Mode.cell e
    have := congrArg (refl j a) e1
    rw [refl_refl, refl_refl] at this
    exact ne_add_unitVec hL4 x l this
  have hterm : ∀ i σ, mirror W (Complex.exp (Complex.I * A) • (cd x i σ * c (x + unitVec l) i σ) +
      Complex.exp (-(Complex.I * A)) • (cd (x + unitVec l) i σ * c x i σ)) =
      (-((((τ x : ℤˣ) : ℤ) : ℂ) * (((τ (x + unitVec l) : ℤˣ) : ℤ) : ℂ))) •
        (Complex.exp (-(Complex.I * A)) •
            (cd (refl j a (x + unitVec l)) i σ * c (refl j a x) i σ) +
          Complex.exp (Complex.I * A) •
            (cd (refl j a x) i σ * c (refl j a (x + unitVec l)) i σ)) := by
    intro i σ
    have hk := unit_sq (S.kappa i)
    have c1 : -mirrorCoeff S τ ⟨x, i, σ⟩ * mirrorCoeff S τ ⟨x + unitVec l, i, σ⟩ =
        (((τ x : ℤˣ) : ℤ) : ℂ) * (((τ (x + unitVec l) : ℤˣ) : ℤ) : ℂ) := by
      unfold mirrorCoeff
      linear_combination (-(((τ x : ℤˣ) : ℤ) : ℂ) * (((τ (x + unitVec l) : ℤˣ) : ℤ) : ℂ)) *
        ((((S.kappa i : ℤ) : ℂ)) ^ 2 * Complex.I_sq - hk)
    rw [Mir.add, Mir.smul, Mir.smul, conj_exp_I, conj_exp_neg_I, Mir.mul h.unitary,
      Mir.mul h.unitary, h.cre_eq, h.ann_eq, h.cre_eq, h.ann_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, reflMode]
    rw [ann_mul_cre_of_ne (hne i σ), ann_mul_cre_of_ne (hne i σ).symm, smul_neg, smul_neg,
      ← neg_smul, ← neg_smul, smul_add, smul_smul, smul_smul]
    congr 2
    · linear_combination (-Complex.exp (-(Complex.I * A))) * c1
    · linear_combination (-Complex.exp (Complex.I * A)) * c1
  unfold hop
  rw [Mir.smul, conj_unit, Mir.sum]
  have hfirst : ∀ i, mirror W (((S.kappa i : ℤ) : ℂ) • ∑ σ : Spin,
      (Complex.exp (Complex.I * A) • (cd x i σ * c (x + unitVec l) i σ) +
      Complex.exp (-(Complex.I * A)) • (cd (x + unitVec l) i σ * c x i σ))) =
      (-((((τ x : ℤˣ) : ℤ) : ℂ) * (((τ (x + unitVec l) : ℤˣ) : ℤ) : ℂ))) •
      (((S.kappa i : ℤ) : ℂ) • ∑ σ : Spin, (Complex.exp (-(Complex.I * A)) •
            (cd (refl j a (x + unitVec l)) i σ * c (refl j a x) i σ) +
          Complex.exp (Complex.I * A) •
            (cd (refl j a x) i σ * c (refl j a (x + unitVec l)) i σ))) := by
    intro i
    rw [Mir.smul, conj_unit, Mir.sum, Finset.sum_congr rfl fun σ _ => hterm i σ,
      ← Finset.smul_sum, smul_comm]
  rw [Finset.sum_congr rfl fun i _ => hfirst i, ← Finset.smul_sum, smul_smul]
  have hcoef : ((bondSign x l : ℤ) : ℂ) *
      (-((((τ x : ℤˣ) : ℤ) : ℂ) * (((τ (x + unitVec l) : ℤˣ) : ℤ) : ℂ))) =
      ((bondSign (reflBond j a (x, l)).1 (reflBond j a (x, l)).2 : ℤ) : ℂ) := by
    rw [hs]
    linear_combination
      ((bondSign (reflBond j a (x, l)).1 (reflBond j a (x, l)).2 : ℤ) : ℂ) * hsb
  rw [hcoef]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hl : l = j
  · subst hl
    simp only [reflBond, bondFlip, if_true, reflBond_end]
    push_cast
    congr 3 <;> ring_nf
  · simp only [reflBond, bondFlip, hl, if_false, refl_add_unitVec_of_ne hl]
    rw [add_comm]
    push_cast
    congr 3 <;> ring_nf

end MeissnerFlux
