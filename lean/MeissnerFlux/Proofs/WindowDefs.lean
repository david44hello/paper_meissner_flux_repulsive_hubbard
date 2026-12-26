-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.CellMap
public import MeissnerFlux.Proofs.Chess

/-!
# Sources of pairs in windows of imaginary time (Section 3.1)

Imaginary time `[0, β]`, `β = N_w s`, is cut into `N_w` windows of length `s`, and each window into
`M` slices. A source inserts electron operators into slices, at most one into each slice. The
list of the insertions is a set of events `(τ, l)` with a slice `τ` and a letter `l`, and
the sign of the time ordering is the one of the annihilation operators on the Fock space over the
events. For `M → ∞` the sums over the slices become the integrals over the times of the paper.
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator

section General

variable {N : Type*} [Fintype N] [LinearOrder N] {Λ : Type*} [Fintype Λ] [LinearOrder Λ]

/-- The events in a window with `M` slices. -/
abbrev Event (M : ℕ) (Λ : Type*) : Type _ := Fin M ×ₗ Λ

/-- The operator of the slice `τ`: `E c_l E` if the event `(τ, l)` is the only one of the slice,
`E I E` if the slice has no event, and zero if it has two or more. -/
noncomputable def sliceOp (E I : Op N) (c : Λ → Op N) {M : ℕ} (ω : Finset (Event M Λ))
    (τ : Fin M) : Op N :=
  if (Finset.univ.filter fun l => toLex (τ, l) ∈ ω).card = 0 then E * I * E
  else if (Finset.univ.filter fun l => toLex (τ, l) ∈ ω).card = 1 then
    E * (∑ l ∈ Finset.univ.filter fun l => toLex (τ, l) ∈ ω, c l) * E
  else 0

/-- The product of the slices of one window with the events `ω`. -/
noncomputable def windowVec (E I : Op N) (c : Λ → Op N) (M : ℕ) (ω : Finset (Event M Λ)) : Op N :=
  (List.ofFn fun τ : Fin M => sliceOp E I c ω τ).prod

/-- The operator of a window with the insertion `D`, a polynomial in the annihilation operators of
the events. The product `ann m₁ * ann m₂` inserts the time-ordered product `c_{m₂} c_{m₁}`. -/
noncomputable def windowOp (E I : Op N) (c : Λ → Op N) (M : ℕ) (D : Op (Event M Λ)) : Op N :=
  ∑ ω, D ∅ ω • windowVec E I c M ω

end General

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- The letters: annihilation operators (`false`) and creation operators (`true`) of the modes. -/
abbrev PLetter (d L : ℕ) (C : Type) : Type := Mode d L C ×ₗ Bool

/-- The operator of a letter. -/
noncomputable def letterOp (l : PLetter d L C) : Op (Mode d L C) :=
  if (ofLex l).2 then cre (ofLex l).1 else ann (ofLex l).1

/-- The pair of events for the letters at the sites `i` (spin up) and `j` (spin down) of the cell
`x` in the slices `τ₁` and `τ₂`. -/
noncomputable def pairEvent {M : ℕ} (x : Torus d L) (i j : C) (b : Bool) (τ₁ τ₂ : Fin M) :
    Op (Event M (PLetter d L C)) :=
  ann (toLex (τ₂, toLex ((⟨x, j, Spin.down⟩ : Mode d L C), b))) *
    ann (toLex (τ₁, toLex ((⟨x, i, Spin.up⟩ : Mode d L C), b)))

/-- The field `p^-_{x,w}` (for `b = false`) and `p^+_{x,w}` (for `b = true`) of a window of the
length `s`, equation (p) of the paper. -/
noncomputable def pairSource (S : CellData C) (s : ℝ) (M : ℕ) (x : Torus d L) (b : Bool) :
    Op (Event M (PLetter d L C)) :=
  ((((s / M) ^ 2 * (eps x : ℤ) * (if b then -1 else 1) : ℝ)) : ℂ) •
    ∑ τ₁ : Fin M, ∑ τ₂ : Fin M, ∑ i : C, ∑ j : C, (S.f i j : ℂ) • pairEvent x i j b τ₁ τ₂

/-- The field `p^γ_{x,w} = e^{iγ} p^- + e^{-iγ} p^+`. -/
noncomputable def pairSourceAt (S : CellData C) (s : ℝ) (M : ℕ) (γ : ℝ) (x : Torus d L) :
    Op (Event M (PLetter d L C)) :=
  Complex.exp (Complex.I * γ) • pairSource S s M x false +
    Complex.exp (-(Complex.I * γ)) • pairSource S s M x true

/-- The sum of the numbers `|f_ij|`. -/
noncomputable def fSum (S : CellData C) : ℝ := ∑ i : C, ∑ j : C, |S.f i j|

/-- The norm bound `B` of the paper, here with the sum of the `|f_ij|` in place of the trace norm
and an additional factor `2`. -/
noncomputable def srcB (S : CellData C) (t' s : ℝ) : ℝ := 4 * s * fSum S / t'

/-- The factor `cos φ + B⁻¹ sin φ S_{bw}` of the bond `b`, with
`S_{bw} = p^{γ - A_b}_x - p^{γ + A_b}_y`. -/
noncomputable def srcFactor (S : CellData C) (t' s γ : ℝ) (M : ℕ) (A φ : Bond d L → ℝ)
    (b : Bond d L) : Op (Event M (PLetter d L C)) :=
  (Real.cos (φ b) : ℂ) • 1 + ((Real.sin (φ b) / srcB S t' s : ℝ) : ℂ) •
    (pairSourceAt S s M (γ - A b) b.1 - pairSourceAt S s M (γ + A b) (bondEnd b))

/-- The product of the factors of all bonds in one window. They commute. -/
noncomputable def srcProd (S : CellData C) (t' s γ : ℝ) (M : ℕ) (A φ : Bond d L → ℝ) :
    Op (Event M (PLetter d L C)) :=
  ((Finset.univ : Finset (Bond d L)).toList.map (srcFactor S t' s γ M A φ)).prod

/-- `e^{-(s / 2M) H}`, half of a slice. -/
noncomputable def halfSlice (H : Op (Mode d L C)) (s : ℝ) (M : ℕ) : Op (Mode d L C) :=
  NormedSpace.exp (((-(s / (2 * M)) : ℝ) : ℂ) • H)

/-- The partition function `Z[A, φ]` with sources, equation (Zphi) of the paper, with `M` slices in
each of the `n` windows. -/
noncomputable def Zsrc (S : CellData C) (t' h s γ : ℝ) (n M : ℕ) (A : Bond d L → ℝ)
    (φ : Fin n → Bond d L → ℝ) : ℂ :=
  (List.ofFn fun w : Fin n => windowOp (halfSlice (hamGen S t' h A) s M) 1 letterOp M
    (srcProd S t' s γ M A (φ w))).prod.trace

/-- The upper limit of `|Z[A, φ]|` for fine slices. -/
noncomputable def Zlim (S : CellData C) (t' h s γ : ℝ) (n : ℕ) (A : Bond d L → ℝ)
    (φ : Fin n → Bond d L → ℝ) : ℝ :=
  Filter.limsup (fun M : ℕ => ‖Zsrc S t' h s γ n M A φ‖) Filter.atTop

end MeissnerFlux
