-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.RingBound
public import MeissnerFlux.Proofs.RingVecs
public import MeissnerFlux.Proofs.RingGramFour
public import MeissnerFlux.Proofs.RingGramTwo

/-!
# The two ground states of the ring as real vectors
-/

@[expose] public section

namespace MeissnerFlux.RingModel

open scoped Matrix

/-! ### Integer vectors as real vectors -/

/-- An integer vector as a real vector. -/
def cst (u : Conf → ℤ) : Conf → ℝ := fun s => (u s : ℝ)

theorem lo_cst (m : Fin 8) (u : Conf → ℤ) : lo m (cst u) = cst (lo m u) := by
  funext s
  simp only [lo, cst]
  split_ifs <;> simp

theorem up_cst (m : Fin 8) (u : Conf → ℤ) : up m (cst u) = cst (up m u) := by
  funext s
  simp only [up, cst]
  split_ifs <;> simp

theorem ham_cst (u : Conf → ℤ) : ham (cst u) = cst (ham u) := by
  funext s
  simp only [ham, cst, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_list_sum,
    List.map_map]
  congr 2
  refine List.map_congr_left fun p _ => ?_
  exact congrFun ((congrArg (up p.1) (lo_cst p.2 u)).trans (up_cst p.1 _)) s

theorem cst_dot {l : List Conf} (hl : l.Nodup) {x : Conf → ℤ} (hx : ∀ s, s ∉ l → x s = 0)
    (y : Conf → ℤ) : cst x ⬝ᵥ cst y = (ip l x y : ℝ) := by
  rw [ip, ← List.sum_toFinset _ hl, Int.cast_sum, dotProduct]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun s hs => ?_) fun s _ => ?_
  · rw [cst, hx s fun h => (Finset.mem_sdiff.1 hs).2 (List.mem_toFinset.2 h), Int.cast_zero,
      zero_mul]
  · simp only [cst]
    split_ifs with h
    · rw [h]
      simp
    · push_cast
      rfl

/-! ### The energy of two electrons -/

theorem exists_energy : ∃ E : ℝ, E ^ 3 - 2 * E ^ 2 - 16 * E + 16 = 0 ∧ -3.62722 < E ∧ E < -3.62721 := by
  have hcont : ContinuousOn (fun E : ℝ => E ^ 3 - 2 * E ^ 2 - 16 * E + 16)
      (Set.Icc (-3.62722) (-3.62721)) := by fun_prop
  have hmem := intermediate_value_Ioo (by norm_num : (-3.62722 : ℝ) ≤ -3.62721) hcont
  obtain ⟨E, hE, hzero⟩ := hmem (show (0 : ℝ) ∈ _ from by constructor <;> norm_num)
  exact ⟨E, hzero, hE.1, hE.2⟩

/-- The lowest energy of two electrons. -/
noncomputable def E₂ : ℝ := exists_energy.choose

theorem E₂_root : E₂ ^ 3 - 2 * E₂ ^ 2 - 16 * E₂ + 16 = 0 := exists_energy.choose_spec.1

theorem lt_E₂ : -3.62722 < E₂ := exists_energy.choose_spec.2.1

theorem E₂_lt : E₂ < -3.62721 := exists_energy.choose_spec.2.2

theorem lt_sqrt_two : 1.41421 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)

theorem sqrt_two_lt : √2 < 1.41422 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

theorem sq_sqrt_two : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-! ### The vectors -/

/-- The ground state with four electrons, not normalized. -/
noncomputable def four : Conf → ℝ := cst fourA + √2 • cst fourB

/-- The ground state with two electrons, not normalized. -/
noncomputable def two : Conf → ℝ := cst twoA + E₂ • cst twoB + E₂ ^ 2 • cst twoC

theorem hamM_four : hamM *ᵥ four = (-2 * √2) • four := by
  funext s
  rw [four, Matrix.mulVec_add, Matrix.mulVec_smul, hamM_mulVec, hamM_mulVec, ham_cst, ham_cst]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cst, ham_fourA, ham_fourB]
  push_cast
  linear_combination (-2 * (fourB s : ℝ)) * sq_sqrt_two * (-1 : ℝ)

theorem hamM_two : hamM *ᵥ two = E₂ • two := by
  funext s
  rw [two, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    hamM_mulVec, hamM_mulVec, hamM_mulVec, ham_cst, ham_cst, ham_cst]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cst, ham_twoA, ham_twoB, ham_twoC]
  push_cast
  linear_combination (-(twoC s : ℝ)) * E₂_root

theorem four_supp : ∀ s, num s ≠ 4 → four s = 0 := by
  intro s hs
  simp [four, cst, four_num s hs]

theorem two_supp : ∀ s, num s ≠ 2 → two s = 0 := by
  intro s hs
  simp [two, cst, two_num s hs]

/-- Products of the vector `four` with an operator between. -/
theorem four_form {A : Matrix Conf Conf ℝ} {B : (Conf → ℤ) → Conf → ℤ}
    (hAB : ∀ u, A *ᵥ cst u = cst (B u)) : four ⬝ᵥ A *ᵥ four =
      ip confFour fourA (B fourA) + √2 * (ip confFour fourA (B fourB) + ip confFour fourB (B fourA)) +
        2 * ip confFour fourB (B fourB) := by
  have hA := cst_dot confFour_nodup fun s hs => (four_zero s hs).1
  have hB := cst_dot confFour_nodup fun s hs => (four_zero s hs).2
  rw [four, Matrix.mulVec_add, Matrix.mulVec_smul, hAB, hAB]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hA, hB]
  linear_combination (ip confFour fourB (B fourB) : ℝ) * sq_sqrt_two

/-- Products of the vector `two` with an operator between. -/
theorem two_form {A : Matrix Conf Conf ℝ} {B : (Conf → ℤ) → Conf → ℤ}
    (hAB : ∀ u, A *ᵥ cst u = cst (B u)) : two ⬝ᵥ A *ᵥ two =
      ip confTwo twoA (B twoA) + E₂ * (ip confTwo twoA (B twoB) + ip confTwo twoB (B twoA)) +
        E₂ ^ 2 * (ip confTwo twoA (B twoC) + ip confTwo twoB (B twoB) + ip confTwo twoC (B twoA)) +
        E₂ ^ 3 * (ip confTwo twoB (B twoC) + ip confTwo twoC (B twoB)) +
        E₂ ^ 4 * ip confTwo twoC (B twoC) := by
  have hA := cst_dot confTwo_nodup fun s hs => (two_zero s hs).1
  have hB := cst_dot confTwo_nodup fun s hs => (two_zero s hs).2.1
  have hC := cst_dot confTwo_nodup fun s hs => (two_zero s hs).2.2
  rw [two, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hAB, hAB,
    hAB]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hA, hB,
    hC]
  ring

theorem four_sq : four ⬝ᵥ four = 128 - 32 * √2 := by
  have key := four_form (A := 1) (B := id) fun u => Matrix.one_mulVec _
  rw [Matrix.one_mulVec] at key
  obtain ⟨h1, h2, h3, h4⟩ := ip_four
  simp only [id, h1, h2, h3, h4] at key
  rw [key]
  push_cast
  ring

theorem two_sq : two ⬝ᵥ two = 512 - 32 * E₂ ^ 2 + 4 * E₂ ^ 4 := by
  have key := two_form (A := 1) (B := id) fun u => Matrix.one_mulVec _
  rw [Matrix.one_mulVec] at key
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩⟩ := ip_two
  simp only [id, h1, h2, h3, h4, h5, h6, h7, h8, h9] at key
  rw [key]
  push_cast
  ring

/-! ### Gram matrices -/

/-- `circ` for four real numbers. -/
theorem circ_cast (c₀ c₁ c₂ c₃ : ℤ) (a b : Fin 8) :
    ((circ [c₀, c₁, c₂, c₃] a b : ℤ) : ℝ) = circ [(c₀ : ℝ), c₁, c₂, c₃] a b := by
  unfold circ
  split_ifs
  · generalize (a.val + 4 - b.val % 4) % 4 = k
    rcases k with _ | _ | _ | _ | k <;> simp
  · simp

theorem circ_add (c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ : ℝ) (a b : Fin 8) :
    circ [c₀, c₁, c₂, c₃] a b + circ [d₀, d₁, d₂, d₃] a b =
      circ [c₀ + d₀, c₁ + d₁, c₂ + d₂, c₃ + d₃] a b := by
  unfold circ
  split_ifs
  · generalize (a.val + 4 - b.val % 4) % 4 = k
    rcases k with _ | _ | _ | _ | k <;> simp
  · simp

theorem mul_circ (r c₀ c₁ c₂ c₃ : ℝ) (a b : Fin 8) :
    r * circ [c₀, c₁, c₂, c₃] a b = circ [r * c₀, r * c₁, r * c₂, r * c₃] a b := by
  unfold circ
  split_ifs
  · generalize (a.val + 4 - b.val % 4) % 4 = k
    rcases k with _ | _ | _ | _ | k <;> simp
  · simp

theorem sum_circ (c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ : ℝ) :
    ∑ a, ∑ b, circ [c₀, c₁, c₂, c₃] b a * circ [d₀, d₁, d₂, d₃] b a =
      8 * (c₀ * d₀ + c₁ * d₁ + c₂ * d₂ + c₃ * d₃) := by
  simp [Fin.sum_univ_eight, circ]
  ring

end MeissnerFlux.RingModel
