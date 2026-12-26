-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.RingGram

/-!
# Scalar products of `c†_a φ_2`, with and without the Hamiltonian, checked by evaluation
-/

@[expose] public section

namespace MeissnerFlux.RingModel

theorem gramTwoAA : ∀ a b : Fin 8, ip confTwo twoA (lo a (up b twoA)) =
    circ [384, 0, 128, 0] a b := by decide +kernel

theorem gramTwoAB : ∀ a b : Fin 8, ip confTwo twoA (lo a (up b twoB)) =
    circ [0, 0, 0, 0] a b := by decide +kernel

theorem gramTwoAC : ∀ a b : Fin 8, ip confTwo twoA (lo a (up b twoC)) =
    circ [-24, 0, -8, 0] a b := by decide +kernel

theorem gramTwoBA : ∀ a b : Fin 8, ip confTwo twoB (lo a (up b twoA)) =
    circ [0, 0, 0, 0] a b := by decide +kernel

theorem gramTwoBB : ∀ a b : Fin 8, ip confTwo twoB (lo a (up b twoB)) =
    circ [24, 0, -8, 0] a b := by decide +kernel

theorem gramTwoBC : ∀ a b : Fin 8, ip confTwo twoB (lo a (up b twoC)) =
    circ [0, 2, 0, 2] a b := by decide +kernel

theorem gramTwoCA : ∀ a b : Fin 8, ip confTwo twoC (lo a (up b twoA)) =
    circ [-24, 0, -8, 0] a b := by decide +kernel

theorem gramTwoCB : ∀ a b : Fin 8, ip confTwo twoC (lo a (up b twoB)) =
    circ [0, 2, 0, 2] a b := by decide +kernel

theorem gramTwoCC : ∀ a b : Fin 8, ip confTwo twoC (lo a (up b twoC)) =
    circ [3, 0, 0, 0] a b := by decide +kernel

theorem hamTwoAA : ∀ a b : Fin 8, ip confTwo twoA (lo a (ham (up b twoA))) =
    circ [512, -512, 256, -512] a b := by decide +kernel

theorem hamTwoAB : ∀ a b : Fin 8, ip confTwo twoA (lo a (ham (up b twoB))) =
    circ [0, -32, 0, -32] a b := by decide +kernel

theorem hamTwoAC : ∀ a b : Fin 8, ip confTwo twoA (lo a (ham (up b twoC))) =
    circ [-48, 32, -16, 32] a b := by decide +kernel

theorem hamTwoBA : ∀ a b : Fin 8, ip confTwo twoB (lo a (ham (up b twoA))) =
    circ [0, -32, 0, -32] a b := by decide +kernel

theorem hamTwoBB : ∀ a b : Fin 8, ip confTwo twoB (lo a (ham (up b twoB))) =
    circ [16, 16, 0, 16] a b := by decide +kernel

theorem hamTwoBC : ∀ a b : Fin 8, ip confTwo twoB (lo a (ham (up b twoC))) =
    circ [20, 4, -12, 4] a b := by decide +kernel

theorem hamTwoCA : ∀ a b : Fin 8, ip confTwo twoC (lo a (ham (up b twoA))) =
    circ [-48, 32, -16, 32] a b := by decide +kernel

theorem hamTwoCB : ∀ a b : Fin 8, ip confTwo twoC (lo a (ham (up b twoB))) =
    circ [20, 4, -12, 4] a b := by decide +kernel

theorem hamTwoCC : ∀ a b : Fin 8, ip confTwo twoC (lo a (ham (up b twoC))) =
    circ [6, -1, 0, -1] a b := by decide +kernel

end MeissnerFlux.RingModel
