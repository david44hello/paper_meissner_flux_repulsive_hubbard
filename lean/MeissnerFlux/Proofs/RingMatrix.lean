-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.RingCert

/-!
# The operators of the ring as real matrices
-/

@[expose] public section

namespace MeissnerFlux.RingModel

open scoped Matrix

/-- The annihilation operator of the mode `m` as a matrix. -/
def annM (m : Fin 8) : Matrix Conf Conf ℝ := fun s t =>
  if occ m s = false ∧ t = tog m s then (sg m s : ℝ) else 0

theorem annM_mulVec (m : Fin 8) (x : Conf → ℝ) : annM m *ᵥ x = lo m x := by
  funext s
  rw [Matrix.mulVec, dotProduct, lo]
  cases hs : occ m s
  · rw [Finset.sum_eq_single (tog m s)]
    · simp [annM, hs]
    · intro t _ ht
      simp [annM, ht]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp [annM, hs]

theorem sg_tog_self (m : Fin 8) (s : Conf) : sg m (tog m s) = sg m s := by
  rw [sg_tog, ite_eq_right (lt_irrefl m)]

theorem occ_tog_self (m : Fin 8) (s : Conf) : occ m (tog m s) = !occ m s := by
  rw [occ_tog]
  simp

theorem annM_transpose_apply (m : Fin 8) (s t : Conf) :
    (annM m)ᵀ s t = if occ m s = true ∧ t = tog m s then (sg m s : ℝ) else 0 := by
  rw [Matrix.transpose_apply, annM]
  by_cases ht : t = tog m s
  · subst ht
    rw [occ_tog_self, tog_tog, sg_tog_self]
    simp
  · have ht' : ¬s = tog m t := fun h => ht (by rw [h, tog_tog])
    simp [ht, ht']

theorem annM_transpose_mulVec (m : Fin 8) (x : Conf → ℝ) : (annM m)ᵀ *ᵥ x = up m x := by
  funext s
  rw [Matrix.mulVec, dotProduct, up]
  simp only [annM_transpose_apply]
  cases hs : occ m s
  · simp
  · rw [Finset.sum_eq_single (tog m s)]
    · simp
    · intro t _ ht
      simp [ht]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Two matrices are equal if they act in the same way on vectors. -/
theorem ext_mulVec {A B : Matrix Conf Conf ℝ} (h : ∀ x s, (A *ᵥ x) s = (B *ᵥ x) s) : A = B :=
  Matrix.ext_of_mulVec_single fun _ => funext fun s => h _ s

/-! ### The canonical anticommutation relations -/

theorem annM_anti (i j : Fin 8) : annM i * annM j + annM j * annM i = 0 := by
  refine ext_mulVec fun x s => ?_
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  simp only [annM_mulVec, Pi.add_apply, Pi.zero_apply]
  unfold lo
  rw [occ_tog, occ_tog, sg_tog, sg_tog, tog_comm j i]
  rcases lt_trichotomy i j with hij | rfl | hij
  · cases occ i s <;> cases occ j s <;> simp [hij, hij.not_gt, hij.ne, hij.ne']
    ring
  · cases occ i s <;> simp
  · cases occ i s <;> cases occ j s <;> simp [hij, hij.not_gt, hij.ne, hij.ne']
    ring

theorem annM_mixed (i j : Fin 8) :
    annM i * (annM j)ᵀ + (annM j)ᵀ * annM i = if i = j then 1 else 0 := by
  refine ext_mulVec fun x s => ?_
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [annM_mulVec, annM_transpose_mulVec, Pi.add_apply]
  unfold lo up
  dsimp only
  rw [occ_tog, occ_tog, sg_tog, sg_tog, tog_comm j i]
  have hsq : ((sg i s : ℤ) : ℝ) * ((sg i s : ℤ) : ℝ) = 1 := mod_cast sg_mul_self i s
  rcases lt_trichotomy i j with hij | rfl | hij
  · cases occ i s <;> cases occ j s <;> simp [hij, hij.not_gt, hij.ne, hij.ne']
    ring
  · cases occ i s <;> simp [← mul_assoc, hsq, tog_tog]
  · cases occ i s <;> cases occ j s <;> simp [hij, hij.not_gt, hij.ne, hij.ne']
    ring

/-! ### The Hamiltonian and the number of electrons -/

/-- The Hamiltonian of the ring as a matrix. -/
noncomputable def hamM : Matrix Conf Conf ℝ :=
  Matrix.diagonal (fun s => ((2 * docc s : ℕ) : ℝ)) -
    (hops.map fun p => (annM p.1)ᵀ * annM p.2).sum

/-- The number of electrons as a matrix. -/
noncomputable def numM : Matrix Conf Conf ℝ := Matrix.diagonal fun s => (num s : ℝ)

theorem list_sum_mulVec {α : Type*} (l : List α) (A : α → Matrix Conf Conf ℝ) (x : Conf → ℝ)
    (s : Conf) : ((l.map A).sum *ᵥ x) s = (l.map fun a => (A a *ᵥ x) s).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Matrix.add_mulVec, ih]

theorem hamM_mulVec (x : Conf → ℝ) : hamM *ᵥ x = ham x := by
  funext s
  rw [hamM, Matrix.sub_mulVec, Pi.sub_apply, list_sum_mulVec, Matrix.mulVec_diagonal, ham]
  simp only [← Matrix.mulVec_mulVec, annM_mulVec, annM_transpose_mulVec]

theorem numM_mulVec (x : Conf → ℝ) (s : Conf) : (numM *ᵥ x) s = num s * x s := by
  rw [numM, Matrix.mulVec_diagonal]

theorem hamM_transpose : hamMᵀ = hamM := by
  rw [hamM]
  simp only [hops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Matrix.transpose_sub,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero,
    Matrix.diagonal_transpose]
  abel

theorem hamM_apply (s t : Conf) : hamM s t = (entry s t : ℝ) := by
  have hcol : hamM s t = ham (Pi.single t (1 : ℝ)) s := by
    rw [← hamM_mulVec, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hcol, ham, entry, Int.cast_sub]
  congr 1
  · by_cases hts : t = s
    · subst hts
      simp
    · simp [hts, Ne.symm hts]
  · rw [Int.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [up, lo, Function.comp_apply, Pi.single_apply]
    cases occ p.1 s <;> cases occ p.2 (tog p.1 s) <;>
      by_cases ht : t = tog p.2 (tog p.1 s) <;> simp [ht, eq_comm]

theorem entry_eq_zero {s t : Conf} (h : sector t ≠ sector s) : entry s t = 0 := by
  have hts : t ≠ s := fun h' => h (by rw [h'])
  rw [entry, ite_eq_right hts, zero_sub, neg_eq_zero]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
  by_cases hocc : (occ p.1 s && !occ p.2 (tog p.1 s)) = true
  · rw [ite_eq_left hocc, ite_eq_right]
    rintro rfl
    exact h (sector_hop p hp s hocc)
  · rw [ite_eq_right hocc]

end MeissnerFlux.RingModel
