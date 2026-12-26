-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Loops

/-!
# Theorem 11.1: single electrons do not wind
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator

/-- **Theorem 11.1.** Let `κ` be a bound for the norms of all `K_b(θ)`, let `D = 2^|ι| ≥ 2` be the
dimension of a cell, and let `r = 8 d κ t'/g ≤ 1/2`. Then for all `θ` and all temperatures
`0 ≤ T ≤ g/(2 log D)` the free energy has the period `π` up to `(g/d) L^(d-1) r^L`. -/
theorem theorem_11_1 {d L : ℕ} [NeZero d] [NeZero L] (hL : 3 ≤ L) {ι : Type} [Fintype ι]
    [Nonempty ι] (S : LoopSystem d L ι) {t' κ : ℝ} (ht' : 0 < t')
    (hκ : ∀ θ x j, ‖S.hopFlux θ x j‖ ≤ κ) (hr : 8 * d * κ * t' / S.g ≤ 1 / 2) (θ T : ℝ)
    (hT : 0 ≤ T) (hT' : T * (2 / S.g * Real.log (2 ^ Fintype.card ι)) ≤ 1) :
    |freeEnergyAt T (S.ham t' (θ + Real.pi)) - freeEnergyAt T (S.ham t' θ)| ≤
      S.g / d * (L : ℝ) ^ (d - 1) * (8 * d * κ * t' / S.g) ^ L := by
  exact period_pi hL S ht' hκ hr θ T hT hT'

end MeissnerFlux
