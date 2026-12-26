-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Defs

/-!
# The effective spin model (Section 8)

One spin 1/2 in each cell. The value `true` is the state `o` (no pair), `false` is the state `p`.
The operator `spinHam` is the effective Hamiltonian of the paper, divided by `2u`, with
`ζ = ξ / u`.
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix ComplexOrder

/-- Operators on the product of the doublets of all cells. -/
abbrev SpinOp (d L : ℕ) : Type := Matrix (Torus d L → Bool) (Torus d L → Bool) ℂ

/-- The matrix `a` on the doublet of the cell `x`. -/
def siteOp {d L : ℕ} [NeZero L] (x : Torus d L) (a : Matrix Bool Bool ℂ) : SpinOp d L :=
  open scoped Classical in
  fun s t => if ∀ y, y ≠ x → s y = t y then a (s x) (t x) else 0

/-- The matrix `S^x`. -/
noncomputable def pauliX : Matrix Bool Bool ℂ := fun a b => if a = b then 0 else 1 / 2

/-- The matrix `S^z`. -/
noncomputable def pauliZ : Matrix Bool Bool ℂ :=
  fun a b => if a = b then (if a then 1 / 2 else -(1 / 2)) else 0

/-- The matrix `S^y = -i [S^z, S^x]`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  fun a b => if a = b then 0 else if a then -(Complex.I / 2) else Complex.I / 2

section

variable {d L : ℕ} [NeZero d] [NeZero L]

/-- The spin operators of the cell `x`. -/
noncomputable def spinX (x : Torus d L) : SpinOp d L := siteOp x pauliX
/-- The operator `S^y` of the cell `x`. -/
noncomputable def spinY (x : Torus d L) : SpinOp d L := siteOp x pauliY
/-- The operator `S^z` of the cell `x`. -/
noncomputable def spinZ (x : Torus d L) : SpinOp d L := siteOp x pauliZ

variable (d L) in
/-- The effective Hamiltonian divided by `2u`:
`-∑ (S^x S^x - S^y S^y + Δ S^z S^z) - ζ ∑ S^z`, the first sum over all bonds. -/
noncomputable def spinHam (Δ ζ : ℝ) : SpinOp d L :=
  -(∑ x : Torus d L, ∑ j : Fin d, (spinX x * spinX (x + unitVec j) - spinY x * spinY (x + unitVec j) +
    (Δ : ℂ) • (spinZ x * spinZ (x + unitVec j)))) - (ζ : ℂ) • ∑ x : Torus d L, spinZ x

variable (d L) in
/-- The generator of the staggered rotations. -/
noncomputable def stagZ : SpinOp d L := ∑ x : Torus d L, ((eps x : ℤ) : ℂ) • spinZ x

/-- `k · x` for the wave vector `2π k / L`. -/
noncomputable def dotK (k x : Torus d L) : ℝ :=
  2 * Real.pi / L * ∑ l, ((k l).val : ℝ) * (x l).val

/-- `γ(k)`, the mean of the cosines of the coordinates of the wave vector. -/
noncomputable def gam (k : Torus d L) : ℝ := (d : ℝ)⁻¹ * ∑ j, Real.cos (2 * Real.pi / L * (k j).val)

/-- The operator `T_k = N^{-1/2} ∑ e^{ik·x} 2 S^x_x`. -/
noncomputable def spinT (k : Torus d L) : SpinOp d L :=
  (((L : ℝ) ^ d)⁻¹.sqrt : ℂ) • ∑ x, Complex.exp (Complex.I * dotK k x) • ((2 : ℂ) • spinX x)

end

end MeissnerFlux
