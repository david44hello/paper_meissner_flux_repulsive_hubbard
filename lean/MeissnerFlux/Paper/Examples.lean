-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Paper.Statements

/-!
# The Hubbard cells as examples of the general settings

`CellData` describes the systems of Theorems 1.1 and 1.2, and `LoopSystem` the ones of Theorem 11.1.
The conclusion of Theorems 1.3 to 1.5 contains a `GoodCell`. Here are a good Hubbard cell, and the
Hubbard models with this cell as systems of Section 11.
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix.Norms.L2Operator

/-- There is a Hubbard cell with the properties of `GoodCell`: two ground states, a gap, and an
effective interaction close to the one of the XY model. -/
theorem example_goodCell : ∃ (m : ℕ) (_ : NeZero m) (t₂ ν₀ : ℝ), Even m ∧ 4 ≤ m ∧ 0 < t₂ ∧
    Nonempty (GoodCell (hubbard m t₂ 2 ν₀)) := exists_goodCell

/-- **Remark 11.2, first part.** There is a good Hubbard cell such that for all `ν` in a neighborhood
of `ν₀` and on every torus `(ℤ/Lℤ)^d` the Hubbard model is a system of Section 11: there is one with
the gap `g₀ / 2` for odd numbers of electrons in a cell, with hops on all bonds, and with the free
energy of the Hubbard model for every `t'`, every flux and every temperature `T ≥ 0`. -/
theorem example_loopSystem : ∃ (m : ℕ) (_ : NeZero m) (t₂ ν₀ : ℝ) (G : GoodCell (hubbard m t₂ 2 ν₀)),
    Even m ∧ 4 ≤ m ∧ 0 < t₂ ∧ ∃ δ > 0, ∀ ν : ℝ, |ν - ν₀| ≤ δ →
      ∀ (d L : ℕ) [NeZero d] [NeZero L], ∃ S : LoopSystem d L (HSite m × Spin),
        S.g = G.g₀ / 2 ∧ (∀ x j a, S.amp x j a a ≠ 0) ∧ ∀ t' θ T : ℝ, 0 ≤ T →
          freeEnergyAt T (S.ham t' θ) = fluxEnergy (hubbard m t₂ 2 ν) d L T t' θ := by
  obtain ⟨m, hm, t₂, ν₀, hme, hm4, ht₂, ⟨G⟩⟩ := exists_goodCell
  have hn : 0 ≤ ‖Exc.numDev (HSite m)‖ := norm_nonneg _
  refine ⟨m, hm, t₂, ν₀, G, hme, hm4, ht₂, G.g₀ / (4 * (‖Exc.numDev (HSite m)‖ + 1)),
    div_pos G.g₀_pos (by positivity),
    fun ν hν d L _ _ => ?_⟩
  obtain ⟨W, h1, h2, hW⟩ := FluxCells.exists_conj d L (HSite m)
  have hμ : 4 * (|ν - ν₀| * ‖Exc.numDev (HSite m)‖) ≤ G.g₀ := by
    rw [le_div_iff₀ (by positivity)] at hν
    nlinarith [abs_nonneg (ν - ν₀)]
  refine ⟨FluxCells.loopSystem G hμ hW, rfl, fun x j a => ?_, fun t' θ T hT => ?_⟩
  · change FluxCells.amps _ x j a a ≠ 0
    unfold FluxCells.amps
    rw [ite_eq_left rfl]
    exact mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) (Int.cast_ne_zero.2 (Units.ne_zero _))
  · have e : (hubbard m t₂ 2 ν₀).shift (ν - ν₀) = hubbard m t₂ 2 ν := by
      rw [← hubbard_shift, add_sub_cancel]
    have hH : (hamTwist ((hubbard m t₂ 2 ν₀).shift (ν - ν₀)) d L t' (θ / L)).IsHermitian :=
      hamGen_isHermitian _ _ _ _
    rw [FluxCells.loopSystem_ham, FluxCells.freeEnergyAt_conjHom h1 h2 hH hT, e, fluxEnergy,
      hamTwist_eq]

end MeissnerFlux
