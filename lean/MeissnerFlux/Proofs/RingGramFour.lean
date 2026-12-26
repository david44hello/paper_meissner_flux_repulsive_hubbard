-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.RingGram

/-!
# Scalar products of `c_a φ_4`, with and without the Hamiltonian, checked by evaluation
-/

@[expose] public section

namespace MeissnerFlux.RingModel

theorem gramFourAA : ∀ a b : Fin 8, ip confFour fourA (up a (lo b fourA)) =
    circ [32, 0, 0, 0] a b := by decide +kernel

theorem gramFourAB : ∀ a b : Fin 8, ip confFour fourA (up a (lo b fourB)) =
    circ [-8, 4, 0, 4] a b := by decide +kernel

theorem gramFourBA : ∀ a b : Fin 8, ip confFour fourB (up a (lo b fourA)) =
    circ [-8, 4, 0, 4] a b := by decide +kernel

theorem gramFourBB : ∀ a b : Fin 8, ip confFour fourB (up a (lo b fourB)) =
    circ [16, 4, 0, 4] a b := by decide +kernel

theorem hamFourAA : ∀ a b : Fin 8, ip confFour fourA (up a (ham (lo b fourA))) =
    circ [16, 16, 0, 16] a b := by decide +kernel

theorem hamFourAB : ∀ a b : Fin 8, ip confFour fourA (up a (ham (lo b fourB))) =
    circ [-40, -20, 8, -20] a b := by decide +kernel

theorem hamFourBA : ∀ a b : Fin 8, ip confFour fourB (up a (ham (lo b fourA))) =
    circ [-40, -20, 8, -20] a b := by decide +kernel

theorem hamFourBB : ∀ a b : Fin 8, ip confFour fourB (up a (ham (lo b fourB))) =
    circ [0, 4, 4, 4] a b := by decide +kernel

end MeissnerFlux.RingModel
