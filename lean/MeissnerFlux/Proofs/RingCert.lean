-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.RingTables

/-!
# The certificate for the lower bounds of the energies, checked by evaluation
-/

@[expose] public section

namespace MeissnerFlux.RingModel

/-- The matrix element of the Hamiltonian between two basis vectors. -/
def entry (s t : Conf) : ℤ :=
  (if t = s then ((2 * docc s : ℕ) : ℤ) else 0) - (hops.map fun p =>
    if occ p.1 s && !occ p.2 (tog p.1 s) then
      (if t = tog p.2 (tog p.1 s) then sg p.1 s * sg p.2 (tog p.1 s) else 0) else 0).sum

/-- The scalar product of two lists. -/
def dot : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + dot l m
  | [], _ => 0
  | _ :: _, [] => 0

/-- The row of a basis vector in the certificate. -/
def lower (s : Conf) : List ℤ := lowerTable.getD s.val []

/-- 32 times the lower bound for the energy. -/
def bound (s : Conf) : ℤ := boundTable.getD (num s) 0

/-- The basis vectors of a sector. -/
def states (k : ℕ) : List Conf := (sectorTable.getD k []).map (Fin.ofNat 256)

/-- What remains of the Hamiltonian after the squares are subtracted, times `2 ^ 26`. -/
def rest (s t : Conf) : ℤ :=
  2 ^ 26 * entry s t - (if t = s then 2 ^ 21 * bound s else 0) + ell s * ell t -
    dot (lower s) (lower t)

/-- The remainder is diagonally dominant in the row `s`. -/
def rowCheck (s : Conf) : Prop :=
  (((states (sector s)).map fun t => (rest s t).natAbs).sum : ℤ) ≤ 2 * rest s s

instance (s : Conf) : Decidable (rowCheck s) := by unfold rowCheck; infer_instance

theorem mem_states : ∀ s : Conf, s ∈ states (sector s) := by decide +kernel

theorem sector_of_mem : ∀ k < 25, ∀ t ∈ states k, sector t = k := by decide +kernel

theorem states_nodup : ∀ k < 25, (states k).Nodup := by decide +kernel

theorem sector_lt : ∀ s, sector s < 25 := by decide +kernel

theorem rowCheck_all : ∀ s, rowCheck s := by decide +kernel

/-- The hops do not change the sector. -/
theorem sector_hop : ∀ p ∈ hops, ∀ s, (occ p.1 s && !occ p.2 (tog p.1 s)) = true →
    sector (tog p.2 (tog p.1 s)) = sector s := by decide +kernel

/-- The approximate ground states have one and two electrons with each spin. -/
theorem ell_eq_zero : ∀ s, sector s ≠ 6 → sector s ≠ 12 → ell s = 0 := by decide +kernel

end MeissnerFlux.RingModel
