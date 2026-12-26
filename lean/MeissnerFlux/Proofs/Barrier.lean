-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Infrared
public import MeissnerFlux.Proofs.OneScale
public import MeissnerFlux.Proofs.TrialState
public import MeissnerFlux.Proofs.Law
public import MeissnerFlux.Proofs.BarrierMain

/-!
# The barrier between two minima (Section 12)
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator

/-- **Proposition 12.1.** A flux `θ` with `|θ| ≤ π/2` costs a free energy of the order
`t'² θ² L`, for `d = 3`. Here `ϑ = T / t'²`. -/
theorem barrier {C : Type} [Fintype C] {S : CellData C} (G : GoodCell S) :
    ∃ c > 0, ∃ ϑ₀ > 0, ∃ t₁ > 0, ∃ K > 0, ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₁ ≤ L → 4 ≤ L →
      ∀ t' μ ϑ θ : ℝ, 0 < t' → t' ≤ t₁ → |μ + 3 / 2 * G.K1 * t' ^ 2| ≤ G.ξ₀ 3 * t' ^ 2 → 0 ≤ ϑ →
        ϑ ≤ ϑ₀ → |θ| ≤ Real.pi / 2 →
        (K * (ϑ / L + 1 / (L : ℝ) ^ 4) ≤ θ ^ 2 → c * t' ^ 2 * θ ^ 2 * L ≤
          freeEnergyAt (ϑ * t' ^ 2) (hamTwist (S.shift μ) 3 L t' (θ / L)) -
            freeEnergyAt (ϑ * t' ^ 2) (hamTwist (S.shift μ) 3 L t' 0)) ∧
        c * t' ^ 2 * θ ^ 2 * L * (ϑ / (ϑ + ((L : ℝ) ^ 3)⁻¹)) ≤
          freeEnergyAt (ϑ * t' ^ 2) (hamTwist (S.shift μ) 3 L t' (θ / L)) -
            freeEnergyAt (ϑ * t' ^ 2) (hamTwist (S.shift μ) 3 L t' 0) :=
  Barrier.barrier_main G

end MeissnerFlux
