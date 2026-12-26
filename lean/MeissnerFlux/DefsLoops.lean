-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Defs

/-!
# Cells with an energy gap for odd numbers of electrons (Section 11.1)

The definitions for Theorem 11.1.
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

/-- A mode of a lattice of cells with the same finite set `ι` of modes in each cell. -/
structure LMode (d L : ℕ) (ι : Type) where
  cell : Torus d L
  mode : ι

/-- Modes as pairs. -/
def LMode.equivProd (d L : ℕ) (ι : Type) : LMode d L ι ≃ Torus d L × ι where
  toFun m := (m.cell, m.mode)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (d L : ℕ) [NeZero L] (ι : Type) [Fintype ι] : Fintype (LMode d L ι) :=
  Fintype.ofEquiv _ (LMode.equivProd d L ι).symm

noncomputable instance (d L : ℕ) [NeZero L] (ι : Type) [Fintype ι] : LinearOrder (LMode d L ι) :=
  LinearOrder.lift' (Fintype.equivFin (LMode d L ι)) (Fintype.equivFin _).injective

/-- The algebra of the cell `x`. -/
noncomputable def cellAlg {d L : ℕ} [NeZero L] {ι : Type} [Fintype ι] (x : Torus d L) :
    Subalgebra ℂ (Op (LMode d L ι)) :=
  Algebra.adjoin ℂ {Y | ∃ i, Y = ann ⟨x, i⟩ ∨ Y = cre ⟨x, i⟩}

/-- The number of electrons in the cell `x`. -/
noncomputable def cellNumber {d L : ℕ} [NeZero L] {ι : Type} [Fintype ι] (x : Torus d L) :
    Op (LMode d L ι) := ∑ i, cre ⟨x, i⟩ * ann ⟨x, i⟩

/-- The projection onto the states with an odd number of electrons in the cell `x`. -/
noncomputable def oddProj {d L : ℕ} [NeZero L] {ι : Type} [Fintype ι] (x : Torus d L) :
    Op (LMode d L ι) :=
  open scoped Classical in
  Matrix.diagonal fun s => if Odd (s.filter fun m => m.cell = x).card then 1 else 0

/-- The setting of Section 11: cells with an energy gap for odd numbers of electrons, and hops of
single electrons between neighboring cells. -/
structure LoopSystem (d L : ℕ) [NeZero d] [NeZero L] (ι : Type) [Fintype ι] where
  /-- the Hamiltonian of a cell -/
  h : Torus d L → Op (LMode d L ι)
  h_mem : ∀ x, h x ∈ cellAlg x
  h_isHermitian : ∀ x, (h x).IsHermitian
  h_number : ∀ x, h x * cellNumber x = cellNumber x * h x
  /-- the amplitudes of the hops from `x + e_j` to `x`: `T_b = ∑ a_{ik} c†_{x,i} c_{x+e_j,k}` -/
  amp : Torus d L → Fin d → ι → ι → ℂ
  /-- the energy of an odd cell -/
  g : ℝ
  g_pos : 0 < g
  gap : ∀ x, (oddProj x * h x * oddProj x -
    ((sInf (spectrum ℝ (h x)) + g : ℝ) : ℂ) • oddProj x).PosSemidef

namespace LoopSystem

variable {d L : ℕ} [NeZero d] [NeZero L] {ι : Type} [Fintype ι] (S : LoopSystem d L ι)

/-- The part `T_b` of the hopping on the bond `b = {x, x + e_j}`. -/
noncomputable def hopPart (x : Torus d L) (j : Fin d) : Op (LMode d L ι) :=
  ∑ i, ∑ k, S.amp x j i k • (cre ⟨x, i⟩ * ann ⟨x + unitVec j, k⟩)

/-- The hopping `K_b(θ)` with the flux `θ`. -/
noncomputable def hopFlux (θ : ℝ) (x : Torus d L) (j : Fin d) : Op (LMode d L ι) :=
  if j = 0 then Complex.exp (Complex.I * (θ / L : ℝ)) • S.hopPart x j +
    Complex.exp (-(Complex.I * (θ / L : ℝ))) • (S.hopPart x j)ᴴ
  else S.hopPart x j + (S.hopPart x j)ᴴ

/-- The Hamiltonian `H(θ)`. -/
noncomputable def ham (t' θ : ℝ) : Op (LMode d L ι) :=
  ∑ x, S.h x + (t' : ℂ) • ∑ x, ∑ j, S.hopFlux θ x j

end LoopSystem

end MeissnerFlux
