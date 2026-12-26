-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.RingTables

/-!
# The two ground states of the ring and the symmetries, checked by evaluation

All statements of this file are about integers.
-/

@[expose] public section

namespace MeissnerFlux.RingModel

/-! ### The eigenvalue equations -/

theorem ham_fourA : ∀ s, ham fourA s = -4 * fourB s := by decide +kernel

theorem ham_fourB : ∀ s, ham fourB s = -2 * fourA s := by decide +kernel

theorem ham_twoA : ∀ s, ham twoA s = -16 * twoC s := by decide +kernel

theorem ham_twoB : ∀ s, ham twoB s = twoA s + 16 * twoC s := by decide +kernel

theorem ham_twoC : ∀ s, ham twoC s = twoB s + 2 * twoC s := by decide +kernel

/-! ### The numbers of electrons -/

theorem four_num : ∀ s, num s ≠ 4 → fourA s = 0 ∧ fourB s = 0 := by decide +kernel

theorem two_num : ∀ s, num s ≠ 2 → twoA s = 0 ∧ twoB s = 0 ∧ twoC s = 0 := by decide +kernel

theorem num_tog : ∀ m s, occ m s = false → num (tog m s) = num s + 1 := by decide +kernel

end MeissnerFlux.RingModel
