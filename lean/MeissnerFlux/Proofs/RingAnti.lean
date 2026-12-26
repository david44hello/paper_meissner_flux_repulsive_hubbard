-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.RingGap
public import MeissnerFlux.Proofs.RingSymm

/-!
# The amplitudes for the exchange of a pair are antisymmetric

`⟨φ_2, c_{a'} e^{-τK} c_a φ_4⟩` changes its sign if `a` and `a'` are exchanged. This follows from
the symmetries of the ring.
-/

@[expose] public section

namespace MeissnerFlux.RingModel

open scoped Matrix

/-- A symmetry `U` of the Hamiltonian maps matrix elements to matrix elements. -/
theorem elt_of_symm {U A A' B B' H : Matrix Conf Conf ℝ} (hU : Uᵀ = U) (h4 : U *ᵥ phi₄ = phi₄)
    (h2 : U *ᵥ phi₂ = -phi₂) (hA : U * A = A' * U) (hH : U * H = H * U) (hB : U * B = B' * U) :
    phi₂ ⬝ᵥ (A * H * B) *ᵥ phi₄ = -(phi₂ ⬝ᵥ (A' * H * B') *ᵥ phi₄) := by
  have hcomm : U * (A * H * B) = A' * H * B' * U := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.mul_assoc A', hH, ← Matrix.mul_assoc A',
      Matrix.mul_assoc _ U B, hB, ← Matrix.mul_assoc]
  have hleft : phi₂ ⬝ᵥ (A * H * B) *ᵥ phi₄ = -((U *ᵥ phi₂) ⬝ᵥ (A * H * B) *ᵥ phi₄) := by
    rw [h2, neg_dotProduct, neg_neg]
  rw [hleft, ← hU, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    hcomm, ← Matrix.mulVec_mulVec, h4]

theorem commute_rheat {U K : Matrix Conf Conf ℝ} (h : U * K = K * U) (τ : ℝ) :
    U * rheat K τ = rheat K τ * U :=
  Commute.exp_right (Commute.smul_right (show Commute U K from h) (-τ))

/-- A matrix that commutes with the Hamiltonian and with the number of electrons. -/
theorem commute_hamK {U : Matrix Conf Conf ℝ} (hham : U * hamM = hamM * U)
    (hnum : U * numM = numM * U) : U * hamK = hamK * U := by
  rw [hamK, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hham, hnum, Matrix.mul_one, Matrix.one_mul]

/-! ### The symmetries that exchange the spins -/

/-- The unitary matrix of a symmetry. -/
def symM (g : Fin 4) : Matrix Conf Conf ℝ := fun s t =>
  if t = move g s then (moveSign g s : ℝ) else 0

theorem symM_mulVec (g : Fin 4) (x : Conf → ℝ) (s : Conf) :
    (symM g *ᵥ x) s = moveSign g s * x (move g s) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (move g s)]
  · simp [symM]
  · intro t _ ht
    simp [symM, ht]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem symM_transpose (g : Fin 4) : (symM g)ᵀ = symM g := by
  ext s t
  rw [Matrix.transpose_apply, symM, symM]
  by_cases ht : t = move g s
  · subst ht
    rw [move_move, ite_eq_left rfl, ite_eq_left rfl, Int.eq_of_mul_eq_one (moveSign_mul g s)]
  · rw [ite_eq_right ht, ite_eq_right]
    rintro rfl
    exact ht (move_move g t).symm

theorem symM_lo (g : Fin 4) (m : Fin 8) (x : Conf → ℝ) (s : Conf) :
    (moveSign g s : ℝ) * lo m x (move g s) = lo (perm g m) (symM g *ᵥ x) s := by
  have hsign : (moveSign g s : ℝ) * sg m (move g s) =
      sg (perm g m) s * moveSign g (tog (perm g m) s) := mod_cast sg_move g m s
  rw [lo, lo, occ_move, symM_mulVec, tog_move]
  split_ifs
  · rw [mul_zero]
  · rw [← mul_assoc, hsign, mul_assoc]

theorem symM_up (g : Fin 4) (m : Fin 8) (x : Conf → ℝ) (s : Conf) :
    (moveSign g s : ℝ) * up m x (move g s) = up (perm g m) (symM g *ᵥ x) s := by
  have hsign : (moveSign g s : ℝ) * sg m (move g s) =
      sg (perm g m) s * moveSign g (tog (perm g m) s) := mod_cast sg_move g m s
  rw [up, up, occ_move, symM_mulVec, tog_move]
  split_ifs
  · rw [← mul_assoc, hsign, mul_assoc]
  · rw [mul_zero]

theorem symM_annM (g : Fin 4) (m : Fin 8) : symM g * annM m = annM (perm g m) * symM g := by
  refine ext_mulVec fun x s => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, annM_mulVec, annM_mulVec, symM_mulVec,
    symM_lo]

theorem symM_hamM (g : Fin 4) : symM g * hamM = hamM * symM g := by
  refine ext_mulVec fun x s => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hamM_mulVec, hamM_mulVec, symM_mulVec, ham,
    ham, symM_mulVec, docc_move, mul_sub, ← List.sum_map_mul_left]
  congr 1
  · ring
  · have hterm : ∀ p : Fin 8 × Fin 8, (moveSign g s : ℝ) * up p.1 (lo p.2 x) (move g s) =
        up (perm g p.1) (lo (perm g p.2) (symM g *ᵥ x)) s := by
      intro p
      rw [symM_up]
      congr 1
      funext t
      rw [symM_mulVec, symM_lo]
    have hperm := ((hops_perm g).map fun p : Fin 8 × Fin 8 =>
      up p.1 (lo p.2 (symM g *ᵥ x)) s).sum_eq
    rw [List.map_map] at hperm
    rw [← hperm]
    exact congrArg List.sum (List.map_congr_left fun p _ => hterm p)

theorem num_move : ∀ g s, num (move g s) = num s := by decide +kernel

theorem symM_numM (g : Fin 4) : symM g * numM = numM * symM g := by
  refine ext_mulVec fun x s => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, numM_mulVec, symM_mulVec, numM_mulVec,
    symM_mulVec, num_move]
  ring

theorem symM_phi₄ (g : Fin 4) : symM g *ᵥ phi₄ = phi₄ := by
  funext s
  have hA : (moveSign g s : ℝ) * fourA (move g s) = fourA s := mod_cast (four_move g s).1
  have hB : (moveSign g s : ℝ) * fourB (move g s) = fourB s := mod_cast (four_move g s).2
  rw [symM_mulVec]
  simp only [phi₄, four, cst, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [← hA, ← hB]
  ring

theorem symM_phi₂ (g : Fin 4) : symM g *ᵥ phi₂ = -phi₂ := by
  funext s
  have hA : (moveSign g s : ℝ) * twoA (move g s) = -twoA s := mod_cast (two_move g s).1
  have hB : (moveSign g s : ℝ) * twoB (move g s) = -twoB s := mod_cast (two_move g s).2.1
  have hC : (moveSign g s : ℝ) * twoC (move g s) = -twoC s := mod_cast (two_move g s).2.2
  rw [symM_mulVec, phi₂]
  generalize (√(two ⬝ᵥ two))⁻¹ = r
  simp only [two, cst, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  linear_combination r * hA + r * E₂ * hB + r * E₂ ^ 2 * hC

/-! ### The parity of the number of electrons with spin up -/

/-- `-1` to the number of electrons with spin up, as a matrix. -/
def parM : Matrix Conf Conf ℝ := Matrix.diagonal fun s => (par s : ℝ)

theorem parM_mulVec (x : Conf → ℝ) (s : Conf) : (parM *ᵥ x) s = par s * x s := by
  rw [parM, Matrix.mulVec_diagonal]

/-- The sign with which `parM` commutes with the operators of a mode. -/
def parSign (m : Fin 8) : ℝ := if m.val < 4 then -1 else 1

theorem par_lo (m : Fin 8) (x : Conf → ℝ) (s : Conf) :
    (par s : ℝ) * lo m x s = parSign m * lo m (parM *ᵥ x) s := by
  rw [lo, lo, parM_mulVec, par_tog, parSign]
  split_ifs <;> push_cast <;> ring

theorem par_up (m : Fin 8) (x : Conf → ℝ) (s : Conf) :
    (par s : ℝ) * up m x s = parSign m * up m (parM *ᵥ x) s := by
  rw [up, up, parM_mulVec, par_tog, parSign]
  split_ifs <;> push_cast <;> ring

theorem parM_annM (m : Fin 8) : parM * annM m = (parSign m • annM m) * parM := by
  refine ext_mulVec fun x s => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Pi.smul_apply,
    annM_mulVec, annM_mulVec, parM_mulVec, par_lo, smul_eq_mul]

theorem up_smul (m : Fin 8) (r : ℝ) (x : Conf → ℝ) (s : Conf) :
    up m (fun t => r * x t) s = r * up m x s := by
  rw [up, up]
  split_ifs
  · ring
  · ring

theorem parM_hamM : parM * hamM = hamM * parM := by
  refine ext_mulVec fun x s => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hamM_mulVec, hamM_mulVec, parM_mulVec, ham,
    ham, parM_mulVec, mul_sub, ← List.sum_map_mul_left]
  congr 1
  · ring
  · refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have hinner : parM *ᵥ lo p.2 x = fun t => parSign p.2 * lo p.2 (parM *ᵥ x) t := by
      funext t
      rw [parM_mulVec, par_lo]
    have hsign : parSign p.1 * parSign p.2 = 1 := by
      have hspin := hops_spin p hp
      unfold parSign
      by_cases h : p.1.val < 4
      · rw [ite_eq_left h, ite_eq_left (hspin.1 h)]
        norm_num
      · rw [ite_eq_right h, ite_eq_right fun h' => h (hspin.2 h')]
        norm_num
    rw [par_up, hinner, up_smul, ← mul_assoc, hsign, one_mul]

theorem parM_numM : parM * numM = numM * parM := by
  rw [parM, numM, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  ring

theorem parM_phi₄ : parM *ᵥ phi₄ = phi₄ := by
  funext s
  have hA : (par s : ℝ) * fourA s = fourA s := mod_cast (four_par s).1
  have hB : (par s : ℝ) * fourB s = fourB s := mod_cast (four_par s).2
  rw [parM_mulVec, phi₄]
  generalize (√(four ⬝ᵥ four))⁻¹ = r
  simp only [four, cst, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  linear_combination r * hA + r * √2 * hB

theorem parM_phi₂ : parM *ᵥ phi₂ = -phi₂ := by
  funext s
  have hA : (par s : ℝ) * twoA s = -twoA s := mod_cast (two_par s).1
  have hB : (par s : ℝ) * twoB s = -twoB s := mod_cast (two_par s).2.1
  have hC : (par s : ℝ) * twoC s = -twoC s := mod_cast (two_par s).2.2
  rw [parM_mulVec, phi₂]
  generalize (√(two ⬝ᵥ two))⁻¹ = r
  simp only [two, cst, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  linear_combination r * hA + r * E₂ * hB + r * E₂ ^ 2 * hC

/-! ### The result -/

theorem elt_same_spin (τ : ℝ) {a b : Fin 8} (hab : a.val / 4 = b.val / 4) :
    phi₂ ⬝ᵥ (annM a * rheat hamK τ * annM b) *ᵥ phi₄ = 0 := by
  have hsign : parSign a * parSign b = 1 := by
    unfold parSign
    by_cases h : a.val < 4
    · rw [ite_eq_left h, ite_eq_left (by omega)]
      norm_num
    · rw [ite_eq_right h, ite_eq_right (by omega)]
      norm_num
  have key := elt_of_symm (H := rheat hamK τ) (Matrix.diagonal_transpose _) parM_phi₄ parM_phi₂
    (parM_annM a) (commute_rheat (commute_hamK parM_hamM parM_numM) τ) (parM_annM b)
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsign, one_smul] at key
  linarith

/-- **The amplitudes are antisymmetric.** -/
theorem elt_antisymm (τ : ℝ) (a b : Fin 8) :
    phi₂ ⬝ᵥ (annM a * rheat hamK τ * annM b) *ᵥ phi₄ =
      -(phi₂ ⬝ᵥ (annM b * rheat hamK τ * annM a) *ᵥ phi₄) := by
  by_cases hab : a.val / 4 = b.val / 4
  · rw [elt_same_spin τ hab, elt_same_spin τ hab.symm, neg_zero]
  · obtain ⟨g, hg, hg'⟩ := exists_perm a b hab
    have hA := symM_annM g a
    have hB := symM_annM g b
    rw [hg] at hA
    rw [hg'] at hB
    exact elt_of_symm (symM_transpose g) (symM_phi₄ g) (symM_phi₂ g) hA
      (commute_rheat (commute_hamK (symM_hamM g) (symM_numM g)) τ) hB

end MeissnerFlux.RingModel
