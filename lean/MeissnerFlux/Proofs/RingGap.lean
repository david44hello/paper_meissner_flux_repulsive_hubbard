-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.RingStates
public import MeissnerFlux.Proofs.RingHeat

/-!
# The gap of the ring

The Hamiltonian `hamK` of the ring at the energy of the sites for which the states with two and
with four electrons have the energy zero.
-/

@[expose] public section

namespace MeissnerFlux.RingModel

open scoped Matrix

/-- The energy `μ₀ = (E₄ - E₂) / 2`. -/
noncomputable def mu : ℝ := (-2 * √2 - E₂) / 2

theorem lt_mu : 0.39938 < mu := by
  have h1 := sqrt_two_lt
  have h2 := E₂_lt
  unfold mu
  linarith

theorem mu_lt : mu < 0.39941 := by
  have h1 := lt_sqrt_two
  have h2 := lt_E₂
  unfold mu
  linarith

/-- The Hamiltonian minus `μ₀` times the number of electrons minus the lowest eigenvalue. -/
noncomputable def hamK : Matrix Conf Conf ℝ := hamM - mu • numM - (E₂ - 2 * mu) • 1

theorem hamK_mulVec (x : Conf → ℝ) (s : Conf) :
    (hamK *ᵥ x) s = (hamM *ᵥ x) s - mu * (num s * x s) - (E₂ - 2 * mu) * x s := by
  rw [hamK, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, numM_mulVec,
    smul_eq_mul, smul_eq_mul]

theorem hamK_transpose : hamKᵀ = hamK := by
  rw [hamK, Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_one, hamM_transpose, numM, Matrix.diagonal_transpose]

/-- On vectors with `k` electrons `hamK` is the Hamiltonian minus a number. -/
theorem hamK_mulVec_supp {k : ℕ} {x : Conf → ℝ} (hx : Supp num k x) :
    hamK *ᵥ x = hamM *ᵥ x - (mu * k + (E₂ - 2 * mu)) • x := by
  funext s
  rw [hamK_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hs : num s = k
  · rw [hs]
    ring
  · rw [hx s hs]
    ring

theorem hamK_four : hamK *ᵥ four = 0 := by
  rw [hamK_mulVec_supp four_supp, hamM_four, ← sub_smul]
  rw [show -2 * √2 - (mu * (4 : ℕ) + (E₂ - 2 * mu)) = 0 by unfold mu; push_cast; ring, zero_smul]

theorem hamK_two : hamK *ᵥ two = 0 := by
  rw [hamK_mulVec_supp two_supp, hamM_two, ← sub_smul]
  rw [show E₂ - (mu * (2 : ℕ) + (E₂ - 2 * mu)) = 0 by push_cast; ring, zero_smul]

theorem hamK_block : ∀ s t, num s ≠ num t → hamK s t = 0 := by
  intro s t hst
  have hts : s ≠ t := fun h => hst (by rw [h])
  have hsec : ∀ s t, sector t = sector s → num t = num s := by
    have hall : ∀ s, num s = sector s % 5 + sector s / 5 := by decide +kernel
    intro s t h
    rw [hall, hall, h]
  rw [hamK, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, numM,
    Matrix.diagonal_apply_ne _ hts, Matrix.one_apply_ne hts, hamM_apply,
    entry_eq_zero fun h => hst (hsec s t h).symm]
  simp

/-! ### The approximate ground states -/

/-- The overlap with the approximate ground state in the sector `k`. -/
noncomputable def overlap (k : ℕ) (x : Conf → ℝ) : ℝ :=
  ∑ s, if sector s = k then (ell s : ℝ) * x s else 0

theorem overlap_add (k : ℕ) (x y : Conf → ℝ) : overlap k (x + y) = overlap k x + overlap k y := by
  rw [overlap, overlap, overlap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rw [Pi.add_apply, mul_add]
  · rw [add_zero]

theorem overlap_smul (k : ℕ) (r : ℝ) (x : Conf → ℝ) : overlap k (r • x) = r * overlap k x := by
  rw [overlap, overlap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rw [Pi.smul_apply, smul_eq_mul]
    ring
  · rw [mul_zero]

theorem num_sector : ∀ s, (sector s = 6 → num s = 2) ∧ (sector s = 12 → num s = 4) := by
  decide +kernel

theorem overlap_six {k : ℕ} (hk : k ≠ 2) {x : Conf → ℝ} (hx : Supp num k x) : overlap 6 x = 0 := by
  refine Finset.sum_eq_zero fun s _ => ?_
  split_ifs with hs
  · rw [hx s fun h => hk (h.symm.trans ((num_sector s).1 hs)), mul_zero]
  · rfl

theorem overlap_twelve {k : ℕ} (hk : k ≠ 4) {x : Conf → ℝ} (hx : Supp num k x) :
    overlap 12 x = 0 := by
  refine Finset.sum_eq_zero fun s _ => ?_
  split_ifs with hs
  · rw [hx s fun h => hk (h.symm.trans ((num_sector s).2 hs)), mul_zero]
  · rfl

/-! ### The lower bounds -/

theorem hamK_form_ge {x : Conf → ℝ} (h6 : overlap 6 x = 0) (h12 : overlap 12 x = 0) :
    ∑ s, ((bound s : ℝ) / 32 - (mu * num s + (E₂ - 2 * mu))) * x s ^ 2 ≤ x ⬝ᵥ hamK *ᵥ x := by
  have key := form_ge h6 h12
  have hsplit : x ⬝ᵥ hamK *ᵥ x = x ⬝ᵥ hamM *ᵥ x -
      ∑ s, (mu * num s + (E₂ - 2 * mu)) * x s ^ 2 := by
    rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hamK_mulVec]
    ring
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hsplit]
  linarith

theorem bound_ge : ∀ s, (1 / 200 : ℝ) ≤ (bound s : ℝ) / 32 - (mu * num s + (E₂ - 2 * mu)) := by
  intro s
  have hcases : (num s = 0 ∧ bound s = -32) ∨ (num s = 1 ∧ bound s = -66) ∨
      (num s = 2 ∧ bound s = -80) ∨ (num s = 3 ∧ bound s = -103) ∨ (num s = 4 ∧ bound s = -88) ∨
      (num s = 5 ∧ bound s = -40) ∨ (num s = 6 ∧ bound s = 0) ∨ (num s = 7 ∧ bound s = 32) ∨
      (num s = 8 ∧ bound s = 64) := by
    revert s
    decide +kernel
  have h1 := lt_mu
  have h2 := mu_lt
  have h3 := lt_E₂
  have h4 := E₂_lt
  rcases hcases with h | h | h | h | h | h | h | h | h <;> rw [h.1, h.2] <;> push_cast <;> linarith

theorem hamK_ge {x : Conf → ℝ} (h6 : overlap 6 x = 0) (h12 : overlap 12 x = 0) :
    1 / 200 * (x ⬝ᵥ x) ≤ x ⬝ᵥ hamK *ᵥ x := by
  refine le_trans ?_ (hamK_form_ge h6 h12)
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← pow_two]
  exact mul_le_mul_of_nonneg_right (bound_ge s) (sq_nonneg _)

/-- The lower bound in a sector without a ground state. -/
theorem hamK_ge_sector {k : ℕ} (hk2 : k ≠ 2) (hk4 : k ≠ 4) {c : ℝ}
    (hc : ∀ s, num s = k → c ≤ (bound s : ℝ) / 32 - (mu * k + (E₂ - 2 * mu))) {x : Conf → ℝ}
    (hx : Supp num k x) : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ hamK *ᵥ x := by
  refine le_trans ?_ (hamK_form_ge (overlap_six hk2 hx) (overlap_twelve hk4 hx))
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hs : num s = k
  · rw [← pow_two, hs]
    exact mul_le_mul_of_nonneg_right (hc s hs) (sq_nonneg _)
  · rw [hx s hs]
    simp

theorem hamK_ge_one {x : Conf → ℝ} (hx : Supp num 1 x) :
    1.96 * (x ⬝ᵥ x) ≤ x ⬝ᵥ hamK *ᵥ x := by
  refine hamK_ge_sector (by norm_num) (by norm_num) (fun s hs => ?_) hx
  have hb : ∀ s, num s = 1 → bound s = -66 := by decide +kernel
  rw [hb s hs]
  have h1 := lt_mu
  have h3 := E₂_lt
  push_cast
  linarith

theorem hamK_ge_three {x : Conf → ℝ} (hx : Supp num 3 x) :
    0.008 * (x ⬝ᵥ x) ≤ x ⬝ᵥ hamK *ᵥ x := by
  refine hamK_ge_sector (by norm_num) (by norm_num) (fun s hs => ?_) hx
  have hb : ∀ s, num s = 3 → bound s = -103 := by decide +kernel
  rw [hb s hs]
  have h1 := mu_lt
  have h3 := E₂_lt
  push_cast
  linarith

theorem hamK_ge_five {x : Conf → ℝ} (hx : Supp num 5 x) :
    1.17 * (x ⬝ᵥ x) ≤ x ⬝ᵥ hamK *ᵥ x := by
  refine hamK_ge_sector (by norm_num) (by norm_num) (fun s hs => ?_) hx
  have hb : ∀ s, num s = 5 → bound s = -40 := by decide +kernel
  rw [hb s hs]
  have h1 := mu_lt
  have h3 := E₂_lt
  push_cast
  linarith

/-! ### The normalized ground states -/

theorem four_sq_pos : 0 < four ⬝ᵥ four := by
  rw [four_sq]
  have := sqrt_two_lt
  linarith

theorem two_sq_pos : 0 < two ⬝ᵥ two := by
  rw [two_sq]
  nlinarith [sq_nonneg (E₂ ^ 2 - 4)]

/-- The normalized ground state with four electrons. -/
noncomputable def phi₄ : Conf → ℝ := (√(four ⬝ᵥ four))⁻¹ • four

/-- The normalized ground state with two electrons. -/
noncomputable def phi₂ : Conf → ℝ := (√(two ⬝ᵥ two))⁻¹ • two

theorem inv_sqrt_sq {r : ℝ} (hr : 0 < r) : (√r)⁻¹ * (√r)⁻¹ = r⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt hr.le]

theorem phi₄_sq : phi₄ ⬝ᵥ phi₄ = 1 := by
  rw [phi₄, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_sqrt_sq four_sq_pos, inv_mul_cancel₀ four_sq_pos.ne']

theorem phi₂_sq : phi₂ ⬝ᵥ phi₂ = 1 := by
  rw [phi₂, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_sqrt_sq two_sq_pos, inv_mul_cancel₀ two_sq_pos.ne']

theorem phi₄_supp : Supp num 4 phi₄ := fun s hs => by
  rw [phi₄, Pi.smul_apply, four_supp s hs, smul_zero]

theorem phi₂_supp : Supp num 2 phi₂ := fun s hs => by
  rw [phi₂, Pi.smul_apply, two_supp s hs, smul_zero]

theorem phi₄_phi₂ : phi₄ ⬝ᵥ phi₂ = 0 := by
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : num s = 4
  · rw [phi₂_supp s (by rw [hs]; norm_num), mul_zero]
  · rw [phi₄_supp s hs, zero_mul]

theorem hamK_phi₄ : hamK *ᵥ phi₄ = 0 := by
  rw [phi₄, Matrix.mulVec_smul, hamK_four, smul_zero]

theorem hamK_phi₂ : hamK *ᵥ phi₂ = 0 := by
  rw [phi₂, Matrix.mulVec_smul, hamK_two, smul_zero]

theorem hamK_symm (x y : Conf → ℝ) : x ⬝ᵥ hamK *ᵥ y = y ⬝ᵥ hamK *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hamK_transpose, dotProduct_comm]

theorem overlap_phi₄ : overlap 12 phi₄ ≠ 0 := by
  intro h
  have key := hamK_ge (overlap_six (by norm_num) phi₄_supp) h
  rw [hamK_phi₄, dotProduct_zero, phi₄_sq] at key
  norm_num at key

theorem overlap_phi₂ : overlap 6 phi₂ ≠ 0 := by
  intro h
  have key := hamK_ge h (overlap_twelve (by norm_num) phi₂_supp)
  rw [hamK_phi₂, dotProduct_zero, phi₂_sq] at key
  norm_num at key

/-- **The gap** on the vectors that are orthogonal to the two ground states. -/
theorem gap_orthogonal {y : Conf → ℝ} (h4 : y ⬝ᵥ phi₄ = 0) (h2 : y ⬝ᵥ phi₂ = 0) :
    1 / 200 * (y ⬝ᵥ y) ≤ y ⬝ᵥ hamK *ᵥ y := by
  obtain ⟨a, ha⟩ : ∃ a, a = -(overlap 12 y / overlap 12 phi₄) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = -(overlap 6 y / overlap 6 phi₂) := ⟨_, rfl⟩
  have h6z : overlap 6 (y + (a • phi₄ + b • phi₂)) = 0 := by
    rw [overlap_add, overlap_add, overlap_smul, overlap_smul,
      overlap_six (by norm_num) phi₄_supp, hb]
    field_simp [overlap_phi₂]
    ring
  have h12z : overlap 12 (y + (a • phi₄ + b • phi₂)) = 0 := by
    rw [overlap_add, overlap_add, overlap_smul, overlap_smul,
      overlap_twelve (by norm_num) phi₂_supp, ha]
    field_simp [overlap_phi₄]
    ring
  have key := hamK_ge h6z h12z
  have hK : hamK *ᵥ (y + (a • phi₄ + b • phi₂)) = hamK *ᵥ y := by
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hamK_phi₄,
      hamK_phi₂, smul_zero, smul_zero, add_zero, add_zero]
  have h42 : phi₂ ⬝ᵥ phi₄ = 0 := by rw [dotProduct_comm, phi₄_phi₂]
  have h4' : phi₄ ⬝ᵥ y = 0 := by rw [dotProduct_comm, h4]
  have h2' : phi₂ ⬝ᵥ y = 0 := by rw [dotProduct_comm, h2]
  have h4K : phi₄ ⬝ᵥ hamK *ᵥ y = 0 := by rw [hamK_symm, hamK_phi₄, dotProduct_zero]
  have h2K : phi₂ ⬝ᵥ hamK *ᵥ y = 0 := by rw [hamK_symm, hamK_phi₂, dotProduct_zero]
  rw [hK] at key
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, h4, h2,
    h4', h2', h42, phi₄_phi₂, phi₄_sq, phi₂_sq, h4K, h2K] at key
  nlinarith [sq_nonneg a, sq_nonneg b]

/-- **The gap** as an inequality between quadratic forms. -/
theorem gap_form (x : Conf → ℝ) :
    1 / 200 * (x ⬝ᵥ x - (x ⬝ᵥ phi₄) ^ 2 - (x ⬝ᵥ phi₂) ^ 2) ≤ x ⬝ᵥ hamK *ᵥ x := by
  obtain ⟨a, ha⟩ : ∃ a, a = x ⬝ᵥ phi₄ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = x ⬝ᵥ phi₂ := ⟨_, rfl⟩
  have h42 : phi₂ ⬝ᵥ phi₄ = 0 := by rw [dotProduct_comm, phi₄_phi₂]
  have h4' : phi₄ ⬝ᵥ x = a := by rw [dotProduct_comm, ha]
  have h2' : phi₂ ⬝ᵥ x = b := by rw [dotProduct_comm, hb]
  have h4K : phi₄ ⬝ᵥ hamK *ᵥ x = 0 := by rw [hamK_symm, hamK_phi₄, dotProduct_zero]
  have h2K : phi₂ ⬝ᵥ hamK *ᵥ x = 0 := by rw [hamK_symm, hamK_phi₂, dotProduct_zero]
  have key := gap_orthogonal (y := x - a • phi₄ - b • phi₂)
    (by simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, phi₄_sq, h42, ← ha]; ring)
    (by simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, phi₂_sq, phi₄_phi₂, ← hb]; ring)
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hamK_phi₄,
    hamK_phi₂, smul_zero, smul_zero, sub_zero, sub_zero] at key
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← ha,
    ← hb, h4', h2', h42, phi₄_phi₂, phi₄_sq, phi₂_sq, h4K, h2K] at key
  rw [← ha, ← hb]
  nlinarith

end MeissnerFlux.RingModel
