-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Defs
public import MeissnerFlux.Proofs.HamRP

/-!
# What the later sections use about one cell

A cell is good if it has exactly two ground states `o` and `p`, with `|C|` and `|C| - 2` electrons,
if the pair operator joins them, and if the effective interaction of two neighboring cells is
close to the one of the XY model.
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {C : Type} [Fintype C]

namespace GoodCell

variable {S : CellData C} (G : GoodCell S)

/-- The projection onto the doublet. -/
noncomputable def proj : CellOp C := ketBra G.o G.o + ketBra G.p G.p

/-- The operator `|p⟩⟨o| + |o⟩⟨p|` on the doublet. -/
noncomputable def flip : CellOp C := ketBra G.p G.o + ketBra G.o G.p

/-- The amplitude `α = ⟨p, Δ o⟩`. -/
noncomputable def α : ℝ := (matElt G.p (cellPair S) G.o).re

end GoodCell

/-! ### The energies of the sites -/

/-- The polynomial `-μ ∑_i (n_i - 1)`. -/
noncomputable def shiftPoly (C : Type) [Fintype C] (μ : ℝ) : CellPoly C := ∑ i : C, densityPoly (-μ) i

private lemma word_mem_balanced {C : Type} (r : ℝ) {w : List (Letter C)}
    (hw : w.countP (fun l => l.2.2) = w.countP (fun l => !l.2.2)) :
    word r w ∈ Finsupp.supported ℝ ℝ
      {w : List (Letter C) | w.countP (fun l => l.2.2) = w.countP (fun l => !l.2.2)} :=
  Finsupp.single_mem_supported ℝ r hw

private lemma densityPoly_add {C : Type} (r s : ℝ) (i : C) :
    densityPoly (r + s) i = densityPoly r i + densityPoly s i := by
  simp only [densityPoly, word, Finsupp.single_add]
  abel

theorem shiftPoly_balanced (S : CellData C) (μ : ℝ) : ∀ w ∈ (S.ham + shiftPoly C μ).support,
    w.countP (fun l => l.2.2) = w.countP (fun l => !l.2.2) := by
  have hham : S.ham ∈ Finsupp.supported ℝ ℝ
      {w : List (Letter C) | w.countP (fun l => l.2.2) = w.countP (fun l => !l.2.2)} :=
    (Finsupp.mem_supported ℝ _).2 fun w hw => S.ham_balanced w hw
  have hshift : shiftPoly C μ ∈ Finsupp.supported ℝ ℝ
      {w : List (Letter C) | w.countP (fun l => l.2.2) = w.countP (fun l => !l.2.2)} :=
    Submodule.sum_mem _ fun _ _ => Submodule.sub_mem _ (Submodule.add_mem _
      (word_mem_balanced _ (by simp)) (word_mem_balanced _ (by simp)))
      (word_mem_balanced _ (by simp))
  intro w hw
  exact (Finsupp.mem_supported ℝ _).1 (Submodule.add_mem _ hham hshift) hw

theorem cellPoly_eval_add {R : Type*} [Ring R] [Algebra ℝ R] (P Q : CellPoly C) (g : Letter C → R) :
    (P + Q).eval g = P.eval g + Q.eval g :=
  Finsupp.sum_add_index' (fun _ => zero_smul ℝ _) fun _ _ _ => add_smul _ _ _

private lemma eval_word {C : Type} {R : Type*} [Ring R] [Algebra ℝ R] (g : Letter C → R) (r : ℝ)
    (w : List (Letter C)) : (word r w).eval g = r • (w.map g).prod :=
  Finsupp.sum_single_index (zero_smul ℝ _)

private lemma eval_densityPoly (r : ℝ) (i : C) :
    (densityPoly r i).eval singleCell = (r : ℂ) •
      (∑ σ : Spin, cre (⟨0, i, σ⟩ : Mode 0 1 C) * ann ⟨0, i, σ⟩ - 1) := by
  have hsub : (densityPoly r i).eval (singleCell (C := C)) =
      (word r [(i, Spin.up, true), (i, Spin.up, false)]).eval singleCell +
        (word r [(i, Spin.down, true), (i, Spin.down, false)]).eval singleCell -
        (word r []).eval singleCell := by
    rw [← cellPoly_eval_add]
    exact Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _
  rw [hsub, eval_word, eval_word, eval_word, spin_sum, smul_sub, smul_add]
  simp only [real_smul_op]
  simp [singleCell]

/-- The sum over the modes of one cell. -/
theorem sum_singleCell_mode {R : Type*} [AddCommMonoid R] (g : Mode 0 1 C → R) :
    ∑ m, g m = ∑ i : C, ∑ σ : Spin, g ⟨0, i, σ⟩ := by
  rw [Fintype.sum_equiv (Mode.equivProd 0 1 C) g (fun p => g ⟨p.1, p.2.1, p.2.2⟩) fun _ => rfl,
    Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
  exact congrArg g (congrArg (fun y => (⟨y, i, σ⟩ : Mode 0 1 C)) (Subsingleton.elim _ _))

theorem shiftPoly_eval (μ : ℝ) : (shiftPoly C μ).eval singleCell =
    (-μ : ℂ) • (cellNum C - (Fintype.card C : ℂ) • 1) := by
  have hsum : (shiftPoly C μ).eval (singleCell (C := C)) =
      ∑ i : C, (densityPoly (-μ) i).eval singleCell :=
    map_sum (AddMonoidHom.mk' (fun q : CellPoly C => q.eval (singleCell (C := C)))
      fun P Q => cellPoly_eval_add P Q singleCell) _ _
  rw [hsum, Finset.sum_congr rfl fun i _ => eval_densityPoly (-μ) i, ← Finset.smul_sum,
    Finset.sum_sub_distrib, cellNum, sum_singleCell_mode,Complex.ofReal_neg, Finset.sum_const,
    Finset.card_univ, Nat.cast_smul_eq_nsmul]

theorem shiftPoly_selfAdjoint (S : CellData C) (μ : ℝ) :
    ((S.ham + shiftPoly C μ).eval singleCell).IsHermitian := by
  have hnum : (cellNum C).IsHermitian := by
    rw [Matrix.IsHermitian, cellNum, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun m _ => (Matrix.isHermitian_conjTranspose_mul_self (ann m)).eq
  rw [cellPoly_eval_add, shiftPoly_eval]
  refine S.ham_selfAdjoint.add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hnum.eq,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp

/-- The system with the energy `-μ ∑_i (n_i - 1)` added in the even cells, and with its mirror
image `+μ ∑_i (n_i - 1)` in the odd cells. -/
noncomputable def CellData.shift (S : CellData C) (μ : ℝ) : CellData C where
  kappa := S.kappa
  ham := S.ham + shiftPoly C μ
  ham_balanced := shiftPoly_balanced S μ
  ham_selfAdjoint := shiftPoly_selfAdjoint S μ
  f := S.f
  f_ne_zero := S.f_ne_zero
  f_eq_zero := S.f_eq_zero

theorem hubbard_shift (m : ℕ) [NeZero m] (t₂ U ν μ : ℝ) :
    hubbard m t₂ U (ν + μ) = (hubbard m t₂ U ν).shift μ := by
  have hham : hubbardPoly m t₂ U (ν + μ) = hubbardPoly m t₂ U ν + shiftPoly (HSite m) μ := by
    rw [hubbardPoly, hubbardPoly, shiftPoly, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_add, densityPoly_add, ← add_assoc]
  unfold hubbard CellData.shift
  congr 1

end MeissnerFlux
