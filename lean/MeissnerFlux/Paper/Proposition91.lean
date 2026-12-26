-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.FieldOrder

/-!
# Proposition 9.1: from long-range order to the order parameter in a small field
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator Topology

/-- **Proposition 9.1.** For every temperature `T ≥ 0` and every field `h > 0` the lower limit of
the order parameter `M_{L,h}` for `L → ∞` is at least the one of `σ_L = ⟨O²⟩^{1/2}`, the long-range
order without a field. -/
theorem proposition_9_1 {C : Type} [Fintype C] (S : CellData C) (d : ℕ) [NeZero d] (t' : ℝ)
    {T h : ℝ} (hT : 0 ≤ T) (hh : 0 < h) :
    Filter.liminf (fun n : ℕ => ((pairOrder S d (evenSize n) T t' : ℝ) : EReal)) Filter.atTop ≤
      Filter.liminf (fun n : ℕ => (((thermal T
        (hamiltonian S t' h (0 : Torus d (evenSize n) → ℝ)) (meanField S d (evenSize n))).re : ℝ) :
          EReal)) Filter.atTop :=
  order_in_field S d t' hT hh

end MeissnerFlux
