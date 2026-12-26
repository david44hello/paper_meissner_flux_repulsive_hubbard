-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.RingRepel

/-!
# The coupling of a ring with four and a ring with two electrons

The states with three electrons on both rings have a small energy, so this coupling is large. The
bound uses only the mean value of the energy, which is computed exactly.
-/

@[expose] public section

namespace MeissnerFlux.RingModel

open scoped Matrix
open MeasureTheory

/-! ### Gram matrices of the vectors with three electrons -/

theorem lows_four (a b : Fin 8) : lows four a ⬝ᵥ (1 : Matrix Conf Conf ℝ) *ᵥ lows four b =
    circ [64 - 16 * √2, 8 + 8 * √2, 0, 8 + 8 * √2] a b := by
  rw [lows_dot, four_form (B := fun u => up a (lo b u)) fun u => by
    rw [Matrix.mul_one, ← Matrix.mulVec_mulVec, annM_mulVec, annM_transpose_mulVec, lo_cst, up_cst]]
  rw [gramFourAA, gramFourAB, gramFourBA, gramFourBB]
  simp only [circ_cast, circ_add, mul_circ]
  congr 2 <;> push_cast <;> ring_nf

theorem ham_lows_four (a b : Fin 8) : lows four a ⬝ᵥ hamM *ᵥ lows four b =
    circ [16 - 80 * √2, 24 - 40 * √2, 8 + 16 * √2, 24 - 40 * √2] a b := by
  rw [lows_dot, four_form (B := fun u => up a (ham (lo b u))) fun u => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, annM_mulVec, hamM_mulVec,
      annM_transpose_mulVec, lo_cst, ham_cst, up_cst]]
  rw [hamFourAA, hamFourAB, hamFourBA, hamFourBB]
  simp only [circ_cast, circ_add, mul_circ]
  congr 2 <;> push_cast <;> ring_nf

theorem ups_two (a b : Fin 8) : ups two a ⬝ᵥ (1 : Matrix Conf Conf ℝ) *ᵥ ups two b =
    circ [384 - 24 * E₂ ^ 2 + 3 * E₂ ^ 4, 4 * E₂ ^ 3, 128 - 24 * E₂ ^ 2, 4 * E₂ ^ 3] a b := by
  rw [ups_dot, two_form (B := fun u => lo a (up b u)) fun u => by
    rw [Matrix.mul_one, ← Matrix.mulVec_mulVec, annM_mulVec, annM_transpose_mulVec, up_cst, lo_cst]]
  rw [gramTwoAA, gramTwoAB, gramTwoAC, gramTwoBA, gramTwoBB, gramTwoBC, gramTwoCA, gramTwoCB,
    gramTwoCC]
  simp only [circ_cast, circ_add, mul_circ]
  congr 2 <;> push_cast <;> ring_nf

theorem ham_ups_two (a b : Fin 8) : ups two a ⬝ᵥ hamM *ᵥ ups two b =
    circ [512 - 80 * E₂ ^ 2 + 40 * E₂ ^ 3 + 6 * E₂ ^ 4,
      -512 - 64 * E₂ + 80 * E₂ ^ 2 + 8 * E₂ ^ 3 - E₂ ^ 4, 256 - 32 * E₂ ^ 2 - 24 * E₂ ^ 3,
      -512 - 64 * E₂ + 80 * E₂ ^ 2 + 8 * E₂ ^ 3 - E₂ ^ 4] a b := by
  rw [ups_dot, two_form (B := fun u => lo a (ham (up b u))) fun u => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, annM_mulVec, hamM_mulVec,
      annM_transpose_mulVec, up_cst, ham_cst, lo_cst]]
  rw [hamTwoAA, hamTwoAB, hamTwoAC, hamTwoBA, hamTwoBB, hamTwoBC, hamTwoCA, hamTwoCB, hamTwoCC]
  simp only [circ_cast, circ_add, mul_circ]
  congr 2 <;> push_cast <;> ring_nf

/-! ### The sums over the modes -/

theorem gramSum_one : gramSum 1 1 (lows four) (ups two) =
    8 * ((64 - 16 * √2) * (384 - 24 * E₂ ^ 2 + 3 * E₂ ^ 4) + 2 * ((8 + 8 * √2) * (4 * E₂ ^ 3))) := by
  unfold gramSum
  simp only [lows_four, ups_two]
  rw [sum_circ]
  ring

theorem gramSum_ham : gramSum hamM 1 (lows four) (ups two) + gramSum 1 hamM (lows four) (ups two) =
    8 * ((16 - 80 * √2) * (384 - 24 * E₂ ^ 2 + 3 * E₂ ^ 4) +
      2 * ((24 - 40 * √2) * (4 * E₂ ^ 3)) + (8 + 16 * √2) * (128 - 24 * E₂ ^ 2) +
      (64 - 16 * √2) * (512 - 80 * E₂ ^ 2 + 40 * E₂ ^ 3 + 6 * E₂ ^ 4) +
      2 * ((8 + 8 * √2) * (-512 - 64 * E₂ + 80 * E₂ ^ 2 + 8 * E₂ ^ 3 - E₂ ^ 4))) := by
  unfold gramSum
  simp only [lows_four, ups_two, ham_lows_four, ham_ups_two]
  rw [sum_circ, sum_circ]
  ring

/-- On vectors with three electrons the energies are shifted by a number. -/
theorem gramSum_hamK {X Y : Fin 8 → Conf → ℝ} (hX : ∀ a, Supp num 3 (X a))
    (hY : ∀ a, Supp num 3 (Y a)) : gramSum hamK 1 X Y + gramSum 1 hamK X Y =
      gramSum hamM 1 X Y + gramSum 1 hamM X Y - 2 * (mu + E₂) * gramSum 1 1 X Y := by
  unfold gramSum
  simp only [hamK_mulVec_supp (hX _), hamK_mulVec_supp (hY _), dotProduct_sub, dotProduct_smul,
    smul_eq_mul, Matrix.one_mulVec, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  push_cast
  ring

/-! ### Numbers -/

theorem number_bounds : 13.1566 < E₂ ^ 2 ∧ E₂ ^ 2 < 13.1568 ∧ -5.1298 < √2 * E₂ ∧
    √2 * E₂ < -5.1296 ∧ 18.6061 < √2 * E₂ ^ 2 ∧ √2 * E₂ ^ 2 < 18.6067 := by
  have h1 := lt_E₂
  have h2 := E₂_lt
  have h3 := lt_sqrt_two
  have h4 := sqrt_two_lt
  have h5 : 13.1566 < E₂ ^ 2 := by nlinarith
  have h6 : E₂ ^ 2 < 13.1568 := by nlinarith
  refine ⟨h5, h6, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem gramSum_one_ge : 2.05 * ((four ⬝ᵥ four) * (two ⬝ᵥ two)) ≤
    gramSum 1 1 (lows four) (ups two) := by
  rw [four_sq, two_sq, gramSum_one]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := number_bounds
  have h7 := lt_E₂
  have h8 := E₂_lt
  have h9 := lt_sqrt_two
  have h10 := sqrt_two_lt
  have key : 8 * ((64 - 16 * √2) * (384 - 24 * E₂ ^ 2 + 3 * E₂ ^ 4) +
      2 * ((8 + 8 * √2) * (4 * E₂ ^ 3))) -
      2.05 * ((128 - 32 * √2) * (512 - 32 * E₂ ^ 2 + 4 * E₂ ^ 4)) =
      -2176 / 5 * (√2 * E₂ ^ 2) + 34304 / 5 * E₂ ^ 2 + 31232 / 5 * (√2 * E₂) + 79872 / 5 * E₂ -
        99328 / 5 * √2 + 192512 / 5 := by
    linear_combination (-608 / 5 * E₂ * √2 + 2432 / 5 * E₂ + 1344 / 5 * √2 + 7424 / 5) * E₂_root
  linarith

theorem gramSum_hamK_le : gramSum hamK 1 (lows four) (ups two) + gramSum 1 hamK (lows four) (ups two) ≤
    1.2 * ((four ⬝ᵥ four) * (two ⬝ᵥ two)) := by
  rw [gramSum_hamK (lows_supp four_supp) (ups_supp two_supp), gramSum_ham, gramSum_one, four_sq,
    two_sq]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := number_bounds
  have h7 := lt_E₂
  have h8 := E₂_lt
  have h9 := lt_sqrt_two
  have h10 := sqrt_two_lt
  have hmu : 2 * (mu + E₂) = E₂ - 2 * √2 := by
    unfold mu
    ring
  rw [hmu]
  have key : 1.2 * ((128 - 32 * √2) * (512 - 32 * E₂ ^ 2 + 4 * E₂ ^ 4)) -
      (8 * ((16 - 80 * √2) * (384 - 24 * E₂ ^ 2 + 3 * E₂ ^ 4) +
        2 * ((24 - 40 * √2) * (4 * E₂ ^ 3)) + (8 + 16 * √2) * (128 - 24 * E₂ ^ 2) +
        (64 - 16 * √2) * (512 - 80 * E₂ ^ 2 + 40 * E₂ ^ 3 + 6 * E₂ ^ 4) +
        2 * ((8 + 8 * √2) * (-512 - 64 * E₂ + 80 * E₂ ^ 2 + 8 * E₂ ^ 3 - E₂ ^ 4))) -
      (E₂ - 2 * √2) * (8 * ((64 - 16 * √2) * (384 - 24 * E₂ ^ 2 + 3 * E₂ ^ 4) +
        2 * ((8 + 8 * √2) * (4 * E₂ ^ 3))))) =
      -45056 / 5 * (√2 * E₂ ^ 2) + 80384 / 5 * E₂ ^ 2 - 53248 / 5 * (√2 * E₂) + 192512 / 5 * E₂ -
        360448 / 5 * √2 + 745472 / 5 := by
    linear_combination (768 * E₂ ^ 4 - 1024 * E₂ ^ 3 - 6144 * E₂ ^ 2 + 98304) * sq_sqrt_two +
      (-384 * E₂ ^ 2 * √2 + 1536 * E₂ ^ 2 - 3328 / 5 * E₂ * √2 + 12032 / 5 * E₂ + 6144 / 5 * √2 -
        39936 / 5) * E₂_root
  linarith

/-! ### The normalized states -/

theorem gramSum_smul (A B : Matrix Conf Conf ℝ) (r t : ℝ) (x y : Conf → ℝ) :
    gramSum A B (lows (r • x)) (ups (t • y)) = r * r * (t * t) * gramSum A B (lows x) (ups y) := by
  unfold gramSum lows ups
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring

theorem weight_one : 2.05 ≤ gramSum 1 1 (lows phi₄) (ups phi₂) := by
  rw [phi₄, phi₂, gramSum_smul, inv_sqrt_sq four_sq_pos, inv_sqrt_sq two_sq_pos, ← mul_inv,
    inv_mul_eq_div, le_div_iff₀ (mul_pos four_sq_pos two_sq_pos)]
  exact gramSum_one_ge

theorem weight_hamK : gramSum hamK 1 (lows phi₄) (ups phi₂) + gramSum 1 hamK (lows phi₄) (ups phi₂) ≤
    1.2 := by
  rw [phi₄, phi₂, gramSum_smul, gramSum_smul, ← mul_add, inv_sqrt_sq four_sq_pos,
    inv_sqrt_sq two_sq_pos, ← mul_inv, inv_mul_eq_div,
    div_le_iff₀ (mul_pos four_sq_pos two_sq_pos)]
  exact gramSum_hamK_le

/-! ### The estimate from below -/

theorem gramSum_rheat_nonneg (X Y : Fin 8 → Conf → ℝ) (τ : ℝ) :
    0 ≤ gramSum (rheat hamK τ) (rheat hamK τ) X Y := by
  obtain ⟨Q, ε, -, hQ, hdiag⟩ := exists_diag hamK_transpose
  rw [rheat_diag hQ hdiag, gramSum_diag]
  refine Finset.sum_nonneg fun jk _ => mul_nonneg (sq_nonneg _) ?_
  positivity

theorem integral_pairing_mixed : 3.4 ≤ ∫ τ in Set.Ioi (0 : ℝ), pairing phi₄ phi₂ τ := by
  have h1 := integral_gramSum hamK_transpose hamK_block (ups_supp phi₄_supp) (lows_supp phi₂_supp)
    (fun z hz => hamK_ge_five hz) (fun z hz => hamK_ge_one hz) (by norm_num)
  have h2 := integral_gramSum hamK_transpose hamK_block (lows_supp phi₄_supp) (ups_supp phi₂_supp)
    (fun z hz => hamK_ge_three hz) (fun z hz => hamK_ge_three hz) (by norm_num)
  have hnonneg : 0 ≤ ∫ τ in Set.Ioi (0 : ℝ),
      gramSum (rheat hamK τ) (rheat hamK τ) (ups phi₄) (lows phi₂) :=
    integral_nonneg fun τ => gramSum_rheat_nonneg _ _ τ
  have hlow := h2.2.2 0.6 (by norm_num)
  have hw := weight_one
  have hw' := weight_hamK
  unfold pairing
  rw [integral_add h1.1 h2.1]
  norm_num at hlow hw hw' ⊢
  linarith

/-- **Lemma 5.2 for the model**: pairs on neighboring rings repel each other. -/
theorem repel_model : (∫ τ in Set.Ioi (0 : ℝ), pairing phi₄ phi₄ τ) +
    (∫ τ in Set.Ioi (0 : ℝ), pairing phi₂ phi₂ τ) <
      2 * ∫ τ in Set.Ioi (0 : ℝ), pairing phi₄ phi₂ τ := by
  have h1 := integral_pairing_four
  have h2 := integral_pairing_two
  have h3 := integral_pairing_mixed
  have h4 : (4 : ℝ) / 1.178 + 4 / 1.968 < 2 * 3.4 := by norm_num
  linarith

end MeissnerFlux.RingModel
