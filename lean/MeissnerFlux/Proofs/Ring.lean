-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.GoodCell
public import MeissnerFlux.Proofs.RingAssembly

/-!
# The ring of four sites at `U = 2` (Lemmas 5.1 and 5.2)

One ring is the cell `hubbard 1 0 2 ν` with one ring and without the hopping between rings.
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

/-- `-D_{rs}` of equation (couplings): the gain of energy in second order for two rings in the
states `r` and `s`. -/
noncomputable def coupD {C : Type} [Fintype C] (h : CellOp C)
    (r s : Finset (Mode 0 1 C) → ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), ∑ a : Mode 0 1 C, ∑ a' : Mode 0 1 C,
    ((matElt r (ann a' * heat h τ * cre a) r).re * (matElt s (cre a' * heat h τ * ann a) s).re +
      (matElt r (cre a' * heat h τ * ann a) r).re * (matElt s (ann a' * heat h τ * cre a) s).re)

/-- The facts about one ring. The state `o` is `φ_4`, the state `p` is `φ_2`, and the energy `ν` of
the sites is such that both have the same energy. -/
structure RingData (ν : ℝ) where
  o : Finset (Mode 0 1 (HSite 1)) → ℝ
  p : Finset (Mode 0 1 (HSite 1)) → ℝ
  E₀ : ℝ
  g₀ : ℝ
  g₀_pos : 0 < g₀
  o_unit : ∑ s, o s ^ 2 = 1
  p_unit : ∑ s, p s ^ 2 = 1
  o_num : cellNum (HSite 1) *ᵥ cvec o = (4 : ℂ) • cvec o
  p_num : cellNum (HSite 1) *ᵥ cvec p = (2 : ℂ) • cvec p
  o_eigen : cellMatrix (hubbard 1 0 2 ν) *ᵥ cvec o = (E₀ : ℂ) • cvec o
  p_eigen : cellMatrix (hubbard 1 0 2 ν) *ᵥ cvec p = (E₀ : ℂ) • cvec p
  gap : (cellMatrix (hubbard 1 0 2 ν) - (E₀ : ℂ) • 1 -
    (g₀ : ℂ) • (1 - ketBra o o - ketBra p p)).PosSemidef
  /-- the matrix elements of pairs are of the type `d` and do not vanish -/
  pair_ne_zero : matElt p (cellPair (hubbard 1 0 2 ν)) o ≠ 0
  /-- `φ_2` and `φ_4` are singlets, and the amplitudes are symmetric in the two sites -/
  anti : ∀ (τ : ℝ) (a a' : Mode 0 1 (HSite 1)),
    matElt p (ann a' * heat (cellMatrix (hubbard 1 0 2 ν) - (E₀ : ℂ) • 1) τ * ann a) o =
      -matElt p (ann a * heat (cellMatrix (hubbard 1 0 2 ν) - (E₀ : ℂ) • 1) τ * ann a') o
  /-- Lemma 5.2: pairs on neighboring rings repel each other -/
  repel : coupD (cellMatrix (hubbard 1 0 2 ν) - (E₀ : ℂ) • 1) o o +
    coupD (cellMatrix (hubbard 1 0 2 ν) - (E₀ : ℂ) • 1) p p <
      2 * coupD (cellMatrix (hubbard 1 0 2 ν) - (E₀ : ℂ) • 1) o p

open RingModel in
/-- The coupling of two rings as an integral in the computable model. -/
private lemma coupD_back {V : Matrix Conf (Finset RMode) ℝ} (hV : V * Vᵀ = 1) (hV' : Vᵀ * V = 1)
    (hann : ∀ m, cpx V * ann m = cpx (annM (code m)) * cpx V) (x y : Conf → ℝ) :
    coupD (cellMatrix (hubbard 1 0 2 (mu - 1)) - (ringEnergy : ℂ) • 1) (back V x) (back V y) =
      ∫ τ in Set.Ioi (0 : ℝ), pairing x y τ := by
  unfold coupD
  simp only [pairing_cell hV hV' hann]

open RingModel in
/-- **Lemmas 5.1 and 5.2.** -/
theorem exists_ringData : ∃ ν : ℝ, Nonempty (RingData ν) := by
  obtain ⟨V, hV', hV, hann⟩ := exists_transfer
  refine ⟨mu - 1, ⟨{
    o := back V phi₄
    p := back V phi₂
    E₀ := ringEnergy
    g₀ := 1 / 200
    g₀_pos := by norm_num
    o_unit := back_unit hV phi₄_sq
    p_unit := back_unit hV phi₂_sq
    o_num := cellNum_back hV hV' hann phi₄_supp
    p_num := cellNum_back hV hV' hann phi₂_supp
    o_eigen := cellMatrix_back hV hV' hann hamK_phi₄
    p_eigen := cellMatrix_back hV hV' hann hamK_phi₂
    gap := gap_cell hV hV' hann
    pair_ne_zero := pair_cell hV hV' hann
    anti := fun τ a a' => ?_
    repel := ?_ }⟩⟩
  · rw [elt_ann_ann hV hV' hann, elt_ann_ann hV hV' hann, elt_antisymm, Complex.ofReal_neg]
  · rw [coupD_back hV hV' hann, coupD_back hV hV' hann, coupD_back hV hV' hann]
    exact repel_model

end MeissnerFlux
