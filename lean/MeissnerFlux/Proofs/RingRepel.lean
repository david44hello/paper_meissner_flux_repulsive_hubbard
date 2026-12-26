-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.RingGap

/-!
# The couplings of two rings

The three integrals of Lemma 5.2 as integrals of `gramSum`, with estimates from above and below.
-/

@[expose] public section

namespace MeissnerFlux.RingModel

open scoped Matrix
open MeasureTheory

/-- The vectors `c_a x`. -/
def lows (x : Conf → ℝ) (a : Fin 8) : Conf → ℝ := annM a *ᵥ x

/-- The vectors `c†_a x`. -/
def ups (x : Conf → ℝ) (a : Fin 8) : Conf → ℝ := (annM a)ᵀ *ᵥ x

theorem lows_supp {k : ℕ} {x : Conf → ℝ} (hx : Supp num (k + 1) x) (a : Fin 8) :
    Supp num k (lows x a) := by
  intro s hs
  rw [lows, annM_mulVec, lo]
  split_ifs with hocc
  · rfl
  · rw [hx, mul_zero]
    rw [num_tog a s (by simpa using hocc)]
    exact fun h => hs (Nat.succ_injective h)

theorem ups_supp {k : ℕ} {x : Conf → ℝ} (hx : Supp num k x) (a : Fin 8) :
    Supp num (k + 1) (ups x a) := by
  intro s hs
  rw [ups, annM_transpose_mulVec, up]
  split_ifs with hocc
  · rw [hx, mul_zero]
    have h := num_tog a (tog a s) (by rw [occ_tog_self, hocc]; rfl)
    rw [tog_tog] at h
    exact fun h' => hs (by rw [h, h'])
  · rfl

theorem lows_dot (A : Matrix Conf Conf ℝ) (x : Conf → ℝ) (a b : Fin 8) :
    lows x a ⬝ᵥ A *ᵥ lows x b = x ⬝ᵥ ((annM a)ᵀ * A * annM b) *ᵥ x := by
  rw [lows, lows, Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem ups_dot (A : Matrix Conf Conf ℝ) (x : Conf → ℝ) (a b : Fin 8) :
    ups x a ⬝ᵥ A *ᵥ ups x b = x ⬝ᵥ (annM a * A * (annM b)ᵀ) *ᵥ x := by
  rw [ups, ups, Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose, dotProduct_comm, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-! ### Estimates from above -/

/-- The sum over the pairs of modes is `tr ρ(1 - ρ) ≤ 2`, with the density matrix `ρ`. -/
theorem gramSum_le_two {x : Conf → ℝ} (hx : x ⬝ᵥ x = 1) : gramSum 1 1 (ups x) (lows x) ≤ 2 := by
  let ρ : Fin 8 → Fin 8 → ℝ := fun a b => lows x a ⬝ᵥ lows x b
  have hups : ∀ a b, ups x a ⬝ᵥ ups x b = (if a = b then 1 else 0) - ρ b a := by
    intro a b
    have h1 := ups_dot 1 x a b
    have h2 := lows_dot 1 x b a
    rw [Matrix.one_mulVec, Matrix.mul_one] at h1 h2
    have h3 := annM_mixed a b
    rw [h1, show ρ b a = _ from h2, eq_sub_of_add_eq h3, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    split_ifs
    · rw [Matrix.one_mulVec, hx]
    · rw [Matrix.zero_mulVec, dotProduct_zero]
  have hterm : ∀ a, ∑ a', (ups x a' ⬝ᵥ (1 : Matrix Conf Conf ℝ) *ᵥ ups x a) *
      (lows x a' ⬝ᵥ (1 : Matrix Conf Conf ℝ) *ᵥ lows x a) ≤ 1 / 4 := by
    intro a
    simp only [Matrix.one_mulVec, hups]
    have hsymm : ∀ a', ρ a a' = lows x a' ⬝ᵥ lows x a := fun a' => dotProduct_comm _ _
    simp only [← hsymm, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hle : ρ a a * ρ a a ≤ ∑ a', ρ a a' * ρ a a' :=
      Finset.single_le_sum (f := fun a' => ρ a a' * ρ a a') (fun a' _ => mul_self_nonneg _)
        (Finset.mem_univ a)
    nlinarith [sq_nonneg (ρ a a - 1 / 2)]
  calc gramSum 1 1 (ups x) (lows x) ≤ ∑ _a : Fin 8, (1 / 4 : ℝ) :=
        Finset.sum_le_sum fun a _ => hterm a
    _ = 2 := by norm_num

theorem gramSum_comm (A B : Matrix Conf Conf ℝ) (X Y : Fin 8 → Conf → ℝ) :
    gramSum A B X Y = gramSum B A Y X := by
  unfold gramSum
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => mul_comm _ _

/-- The integrand of the coupling of two rings in the states `x` and `y`. -/
noncomputable def pairing (x y : Conf → ℝ) (τ : ℝ) : ℝ :=
  gramSum (rheat hamK τ) (rheat hamK τ) (ups x) (lows y) +
    gramSum (rheat hamK τ) (rheat hamK τ) (lows x) (ups y)

theorem integral_pairing_four : ∫ τ in Set.Ioi (0 : ℝ), pairing phi₄ phi₄ τ ≤ 4 / 1.178 := by
  have h1 := integral_gramSum hamK_transpose hamK_block (ups_supp phi₄_supp) (lows_supp phi₄_supp)
    (fun z hz => hamK_ge_five hz) (fun z hz => hamK_ge_three hz) (by norm_num)
  have h2 := integral_gramSum hamK_transpose hamK_block (lows_supp phi₄_supp) (ups_supp phi₄_supp)
    (fun z hz => hamK_ge_three hz) (fun z hz => hamK_ge_five hz) (by norm_num)
  have hle := gramSum_le_two phi₄_sq
  have h1' := h1.2.1
  have h2' := h2.2.1
  rw [gramSum_comm] at h2'
  unfold pairing
  rw [integral_add h1.1 h2.1]
  norm_num at h1' h2' ⊢
  linarith

theorem integral_pairing_two : ∫ τ in Set.Ioi (0 : ℝ), pairing phi₂ phi₂ τ ≤ 4 / 1.968 := by
  have h1 := integral_gramSum hamK_transpose hamK_block (ups_supp phi₂_supp) (lows_supp phi₂_supp)
    (fun z hz => hamK_ge_three hz) (fun z hz => hamK_ge_one hz) (by norm_num)
  have h2 := integral_gramSum hamK_transpose hamK_block (lows_supp phi₂_supp) (ups_supp phi₂_supp)
    (fun z hz => hamK_ge_one hz) (fun z hz => hamK_ge_three hz) (by norm_num)
  have hle := gramSum_le_two phi₂_sq
  have h1' := h1.2.1
  have h2' := h2.2.1
  rw [gramSum_comm] at h2'
  unfold pairing
  rw [integral_add h1.1 h2.1]
  norm_num at h1' h2' ⊢
  linarith

end MeissnerFlux.RingModel
