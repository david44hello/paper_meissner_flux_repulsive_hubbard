-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# A computable Fock space for one ring of four sites

The basis vectors are the numbers `s < 256`. The bit `r < 4` of `s` says whether there is an
electron with spin up at the site `r`, the bit `4 + r` is for spin down. The operators act on
functions `Fin 256 → R` for every ring `R`, so all identities with integer coefficients can be
checked by evaluation.
-/

@[expose] public section

namespace MeissnerFlux.RingModel

open scoped Matrix

/-- The basis of the Fock space of one ring. -/
abbrev Conf : Type := Fin 256

/-- Is the mode `m` occupied? -/
def occ (m : Fin 8) (s : Conf) : Bool := Nat.testBit s.val m.val

/-- Change the occupation of the mode `m`. -/
def tog (m : Fin 8) (s : Conf) : Conf := Fin.ofNat 256 (s.val ^^^ 2 ^ m.val)

/-- `-1` to the number of the occupied modes below `k`. -/
def sgAux (s : ℕ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => if Nat.testBit s k then -sgAux s k else sgAux s k

/-- The Jordan-Wigner sign. -/
def sg (m : Fin 8) (s : Conf) : ℤ := sgAux s.val m.val

/-- The number of electrons in the modes below `k`. -/
def cnt (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if Nat.testBit s k then cnt s k + 1 else cnt s k

/-- The number of electrons. -/
def num (s : Conf) : ℕ := cnt s.val 8

/-- The sector of a basis vector: the number of electrons with spin up plus five times the number
of electrons with spin down. -/
def sector (s : Conf) : ℕ := cnt (s.val % 16) 4 + 5 * cnt (s.val / 16) 4

/-- The number of doubly occupied sites. -/
def docc (s : Conf) : ℕ := cnt ((s.val % 16) &&& (s.val / 16)) 4

theorem tog_tog : ∀ m s, tog m (tog m s) = s := by decide +kernel

theorem tog_comm : ∀ i j s, tog i (tog j s) = tog j (tog i s) := by decide +kernel

theorem occ_tog : ∀ i j s, occ i (tog j s) = (occ i s ^^ decide (i = j)) := by decide +kernel

theorem sg_tog : ∀ i j s, sg i (tog j s) = if j < i then -sg i s else sg i s := by decide +kernel

theorem sg_mul_self : ∀ i s, sg i s * sg i s = 1 := by decide +kernel

section Act

variable {R : Type*} [Ring R]

/-- The annihilation operator of the mode `m` on functions. -/
def lo (m : Fin 8) (x : Conf → R) (s : Conf) : R :=
  if occ m s then 0 else (sg m s : R) * x (tog m s)

/-- The creation operator of the mode `m` on functions. -/
def up (m : Fin 8) (x : Conf → R) (s : Conf) : R :=
  if occ m s then (sg m s : R) * x (tog m s) else 0

/-- The hops of the ring: the electron goes from the second mode to the first one. -/
def hops : List (Fin 8 × Fin 8) :=
  [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 0), (0, 3),
    (4, 5), (5, 4), (5, 6), (6, 5), (6, 7), (7, 6), (7, 4), (4, 7)]

/-- The Hamiltonian of the ring with `U = 2` on functions. -/
def ham (x : Conf → R) (s : Conf) : R :=
  (2 * docc s : ℕ) * x s - (hops.map fun p => up p.1 (lo p.2 x) s).sum

end Act

end MeissnerFlux.RingModel
