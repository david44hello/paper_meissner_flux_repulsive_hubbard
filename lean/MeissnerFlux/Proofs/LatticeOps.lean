-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.WindowChess
public import MeissnerFlux.Proofs.Spin
public import MeissnerFlux.Proofs.ThermalLimit

/-!
# Notation for the states and operators on the lattice
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- `O_k = N^{-1/2} ∑_x e^{ik·x} O_x`. -/
noncomputable def fourierOp (O : Torus d L → Op (Mode d L C)) (k : Torus d L) : Op (Mode d L C) :=
  (((L : ℝ) ^ d)⁻¹.sqrt : ℂ) • ∑ x, Complex.exp (Complex.I * dotK k x) • O x

/-- `𝓔(k) = ∑_e |1 - e^{ik_e}|² = ∑_j (2 - 2 cos k_j)`. -/
noncomputable def bigE (k : Torus d L) : ℝ :=
  ∑ j, (2 - 2 * Real.cos (2 * Real.pi / L * (k j).val))

/-- The part of `𝓔(k)` with the directions perpendicular to `e_1`. -/
noncomputable def bigEperp (k : Torus d L) : ℝ :=
  ∑ j ∈ Finset.univ.filter fun j : Fin d => j ≠ 0, (2 - 2 * Real.cos (2 * Real.pi / L * (k j).val))

/-- The quantity `𝔮(O)` of equation (m): the sum over the distances `m = 1, ..., n - 1` of two
windows of `Tr(e^{-(β - m s) H} O† e^{-m s H} O) / Tr e^{-β H}`, `β = n s`. -/
noncomputable def qForm (H : Op (Mode d L C)) (s : ℝ) (n : ℕ) (O : Op (Mode d L C)) : ℝ :=
  (∑ m ∈ Finset.Ico 1 n, (NormedSpace.exp ((-((n - m : ℝ) * s) : ℂ) • H) * Oᴴ *
    NormedSpace.exp ((-(m * s : ℝ) : ℂ) • H) * O).trace.re) /
      (NormedSpace.exp ((-(n * s : ℝ) : ℂ) • H)).trace.re

/-- The Hamiltonian without a field and with the uniform twist `α`. For `α = θ / L` this is the
Hamiltonian `H(θ)` with the flux `θ`. -/
noncomputable def hamTwist (S : CellData C) (d L : ℕ) [NeZero d] [NeZero L] (t' α : ℝ) :
    Op (Mode d L C) := hamGen S t' 0 (twist d L α)

theorem hamTwist_eq (S : CellData C) (t' α : ℝ) :
    hamiltonian S t' 0 (fun _ : Torus d L => α) = hamTwist S d L t' α := by
  rw [hamTwist, hamiltonian_eq_hamGen]
  rfl

/-- The projection `Q_x` onto the excited states of the cell `x`. -/
noncomputable def excited {S : CellData C} (G : GoodCell S) (x : Torus d L) : Op (Mode d L C) :=
  cellMap S x (1 - G.proj)

/-- The pair field `P_x` on the doublet of the cell `x`. The sign is chosen such that
`(1 - Q_x) Φ_x (1 - Q_x) = α P_x` for all `x`. -/
noncomputable def pairP {S : CellData C} (G : GoodCell S) (x : Torus d L) : Op (Mode d L C) :=
  ((eps x : ℤ) : ℂ) • cellMap S x G.flip

/-- `⟨T_k† T_k⟩` for the operator `T_k` of the pair field in the state of `hamTwist` at the
temperature `T`. -/
noncomputable def pairWeight {S : CellData C} (G : GoodCell S) (T t' μ α : ℝ) (k : Torus d L) : ℝ :=
  (thermal T (hamTwist (S.shift μ) d L t' α)
    ((fourierOp (pairP G) k)ᴴ * fourierOp (pairP G) k)).re

end MeissnerFlux
