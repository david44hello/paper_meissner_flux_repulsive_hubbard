-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.WindowDefs
public import MeissnerFlux.Proofs.WindowLimit

/-!
# Sources of pairs in windows of imaginary time (Section 3.1)

The definitions are in `WindowDefs.lean`. This file has the bounds, the case without sources, and
the reflection inequality (CS) of the paper.
-/

@[expose] public section

namespace MeissnerFlux

open Win
open scoped Matrix Matrix.Norms.L2Operator

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- All fields are bounded uniformly in the number of slices. -/
theorem Zsrc_bounded (S : CellData C) (t' h s γ : ℝ) (n : ℕ) (A : Bond d L → ℝ)
    (φ : Fin n → Bond d L → ℝ) : ∃ K : ℝ, ∀ M : ℕ, ‖Zsrc S t' h s γ n M A φ‖ ≤ K := by
  obtain ⟨K, -, hK⟩ := exists_Zsrc_bound S t' h s γ n A φ
  exact ⟨K, hK⟩

theorem Zlim_nonneg (S : CellData C) (t' h s γ : ℝ) (n : ℕ) (A : Bond d L → ℝ)
    (φ : Fin n → Bond d L → ℝ) : 0 ≤ Zlim S t' h s γ n A φ := by
  obtain ⟨K, hK⟩ := Zsrc_bounded S t' h s γ n A φ
  exact Filter.le_limsup_of_frequently_le
    (Filter.Eventually.of_forall fun M => norm_nonneg _).frequently (Filter.isBoundedUnder_of ⟨K, hK⟩)

/-- Without sources `Z[A, 0] = Tr e^{-β H(A)}`. -/
theorem Zlim_zero (S : CellData C) (t' h γ : ℝ) {s : ℝ} (n : ℕ) (A : Bond d L → ℝ) :
    Zlim S t' h s γ n A 0 = partitionGen S (n * s) t' h A := by
  unfold Zlim
  rw [Filter.limsup_congr ((Filter.eventually_gt_atTop 0).mono fun M hM =>
    Zsrc_zero S t' h s γ n A hM), Filter.limsup_const]

/-- **Steps 1 to 3 of the proof of Theorem 3.1**, equation (CS): reflection at the two planes
perpendicular to `e_j` next to the layer `x_j = a`, with a potential and sources on all bonds. -/
theorem Zlim_sq_le (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) {t' s : ℝ} (ht' : 0 < t')
    (hs : 0 < s) (h γ : ℝ) (n : ℕ) (j : Fin d) (a : ZMod L) (A : Bond d L → ℝ)
    (φ : Fin n → Bond d L → ℝ) :
    Zlim S t' h s γ n A φ ^ 2 ≤
      Zlim S t' h s γ n (foldL j a A) (fun w => foldL j a (φ w)) *
        Zlim S t' h s γ n (foldR j a A) (fun w => foldR j a (φ w)) :=
  limsup_Zsrc_sq_le S hL hL4 ht' hs h γ n j a A φ

end MeissnerFlux
