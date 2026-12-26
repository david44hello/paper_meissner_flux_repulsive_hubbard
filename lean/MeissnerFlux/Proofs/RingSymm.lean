-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.RingTables

/-!
# The symmetries of the ring, checked by evaluation
-/

@[expose] public section

namespace MeissnerFlux.RingModel

/-! ### The symmetries -/

/-- The image of a mode under one of four symmetries of the ring, which exchange the two spins
and move the sites by `r ↦ r`, `r ↦ r + 2`, `r ↦ 1 - r` or `r ↦ 3 - r`. -/
def perm (g : Fin 4) (m : Fin 8) : Fin 8 :=
  (([[4, 5, 6, 7, 0, 1, 2, 3], [6, 7, 4, 5, 2, 3, 0, 1], [5, 4, 7, 6, 1, 0, 3, 2],
    [7, 6, 5, 4, 3, 2, 1, 0]] : List (List (Fin 8))).getD g.val []).getD m.val 0

/-- The images of the 16 configurations of one spin direction. -/
def nibble (g : Fin 4) (x : ℕ) : ℕ :=
  (([[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15],
    [0, 2, 1, 3, 8, 10, 9, 11, 4, 6, 5, 7, 12, 14, 13, 15],
    [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]] :
    List (List ℕ)).getD g.val []).getD x 0

/-- The signs that belong to `nibble`. -/
def nibbleSign (g : Fin 4) (x : ℕ) : ℤ :=
  (([[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1],
    [1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1],
    [1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1]] : List (List ℤ)).getD g.val []).getD x 0

/-- The parity of the number of electrons with one spin direction. -/
def nibbleOdd (x : ℕ) : Bool :=
  ([false, true, true, false, true, false, false, true,
    true, false, false, true, false, true, true, false] : List Bool).getD x false

/-- The image of a basis vector. -/
def move (g : Fin 4) (s : Conf) : Conf :=
  Fin.ofNat 256 (nibble g (s.val / 16) + 16 * nibble g (s.val % 16))

/-- The sign that belongs to the image of a basis vector. -/
def moveSign (g : Fin 4) (s : Conf) : ℤ :=
  nibbleSign g (s.val % 16) * nibbleSign g (s.val / 16) *
    if nibbleOdd (s.val % 16) && nibbleOdd (s.val / 16) then -1 else 1

theorem perm_perm : ∀ g m, perm g (perm g m) = m := by decide +kernel

theorem move_move : ∀ g s, move g (move g s) = s := by decide +kernel

theorem moveSign_mul : ∀ g s, moveSign g s * moveSign g (move g s) = 1 := by decide +kernel

theorem occ_move : ∀ g m s, occ m (move g s) = occ (perm g m) s := by decide +kernel

theorem tog_move : ∀ g m s, tog m (move g s) = move g (tog (perm g m) s) := by decide +kernel

theorem sg_move : ∀ g m s,
    moveSign g s * sg m (move g s) = sg (perm g m) s * moveSign g (tog (perm g m) s) := by
  decide +kernel

theorem docc_move : ∀ g s, docc (move g s) = docc s := by decide +kernel

theorem hops_perm : ∀ g, (hops.map fun p => (perm g p.1, perm g p.2)).Perm hops := by
  decide +kernel

/-- Each two modes with different spins are exchanged by one of the symmetries. -/
theorem exists_perm : ∀ a b : Fin 8, a.val / 4 ≠ b.val / 4 → ∃ g, perm g a = b ∧ perm g b = a := by
  decide +kernel

theorem four_move : ∀ g s, moveSign g s * fourA (move g s) = fourA s ∧
    moveSign g s * fourB (move g s) = fourB s := by decide +kernel

theorem two_move : ∀ g s, moveSign g s * twoA (move g s) = -twoA s ∧
    moveSign g s * twoB (move g s) = -twoB s ∧
    moveSign g s * twoC (move g s) = -twoC s := by decide +kernel

/-- `-1` to the number of electrons with spin up. -/
def par (s : Conf) : ℤ := sgAux s.val 4

theorem par_mul_self : ∀ s, par s * par s = 1 := by decide +kernel

theorem par_tog : ∀ m s, par (tog m s) = if m.val < 4 then -par s else par s := by decide +kernel

theorem hops_spin : ∀ p ∈ hops, (p.1.val < 4 ↔ p.2.val < 4) := by decide +kernel

theorem four_par : ∀ s, par s * fourA s = fourA s ∧ par s * fourB s = fourB s := by
  decide +kernel

theorem two_par : ∀ s, par s * twoA s = -twoA s ∧ par s * twoB s = -twoB s ∧
    par s * twoC s = -twoC s := by decide +kernel

end MeissnerFlux.RingModel
