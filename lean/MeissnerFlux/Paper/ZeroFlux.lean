-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Excited

/-!
# Symmetries of the free energy as a function of the flux, and its minimum at the flux zero

This is the part of Lemma 10.1 that holds for every system of the class. The paper uses it in the
text after Theorem 1.5.
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator

/-- In a system of the class, on every torus with an even size `L ≥ 4` and at every temperature
`T ≥ 0`, the free energy `F(θ)` with the flux `θ` is even, has the exact period `2π`, and is not
smaller than `F(0)`. -/
theorem fluxEnergy_symmetries {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]
    (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) {T : ℝ} (hT : 0 ≤ T) (t' θ : ℝ) :
    fluxEnergy S d L T t' (-θ) = fluxEnergy S d L T t' θ ∧
      fluxEnergy S d L T t' (θ + 2 * Real.pi) = fluxEnergy S d L T t' θ ∧
      fluxEnergy S d L T t' 0 ≤ fluxEnergy S d L T t' θ := by
  have e : ∀ θ : ℝ, fluxEnergy S d L T t' θ = freeEnergyAt T (hamTwist S d L t' (θ / L)) := by
    intro θ
    rw [fluxEnergy, hamTwist_eq]
  have h := flux_symmetries S d L hL hL4 t' hT θ
  rw [e, e, e, e, zero_div]
  exact h

end MeissnerFlux
