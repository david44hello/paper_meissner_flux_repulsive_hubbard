-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.RingTables

/-!
# Scalar products of the ground states, checked by evaluation
-/

@[expose] public section

namespace MeissnerFlux.RingModel

/-- The scalar product of two integer vectors, as a sum over a list of basis vectors. Zeros of the
first vector are skipped. -/
def ip (l : List Conf) (x y : Conf → ℤ) : ℤ :=
  (l.map fun s => if x s = 0 then 0 else x s * y s).sum

/-- The basis vectors with two electrons with each spin. -/
def confFour : List Conf := (sectorTable.getD 12 []).map (Fin.ofNat 256)

/-- The basis vectors with one electron with each spin. -/
def confTwo : List Conf := (sectorTable.getD 6 []).map (Fin.ofNat 256)

/-- A matrix with the symmetries of the ring, given by its values for the distances
`0, 1, 2, 3`. -/
def circ {R : Type*} [Zero R] (c : List R) (a b : Fin 8) : R :=
  if a.val / 4 = b.val / 4 then c.getD ((a.val + 4 - b.val % 4) % 4) 0 else 0

theorem confFour_nodup : confFour.Nodup := by decide +kernel

theorem confTwo_nodup : confTwo.Nodup := by decide +kernel

theorem four_zero : ∀ s, s ∉ confFour → fourA s = 0 ∧ fourB s = 0 := by decide +kernel

theorem two_zero : ∀ s, s ∉ confTwo → twoA s = 0 ∧ twoB s = 0 ∧ twoC s = 0 := by decide +kernel

theorem ip_four : ip confFour fourA fourA = 64 ∧ ip confFour fourA fourB = -16 ∧
    ip confFour fourB fourA = -16 ∧ ip confFour fourB fourB = 32 := by decide +kernel

theorem ip_two :
    (ip confTwo twoA twoA = 512 ∧ ip confTwo twoA twoB = 0 ∧ ip confTwo twoA twoC = -32) ∧
    (ip confTwo twoB twoA = 0 ∧ ip confTwo twoB twoB = 32 ∧ ip confTwo twoB twoC = 0) ∧
    (ip confTwo twoC twoA = -32 ∧ ip confTwo twoC twoB = 0 ∧ ip confTwo twoC twoC = 4) := by
  decide +kernel

/-! ### The pair operator -/

/-- The pairs of the type `d`: the mode with spin up, the mode with spin down, the sign. -/
def pairs : List (Fin 8 × Fin 8 × ℤ) :=
  [(0, 5, 1), (0, 7, -1), (1, 6, -1), (1, 4, 1), (2, 7, 1), (2, 5, -1), (3, 4, -1), (3, 6, 1)]

/-- Twice the pair operator on functions. -/
def pair {R : Type*} [Ring R] (x : Conf → R) (s : Conf) : R :=
  (pairs.map fun p => (p.2.2 : R) * lo p.1 (lo p.2.1 x) s).sum

end MeissnerFlux.RingModel
