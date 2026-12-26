-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.CellExistsCell

/-!
# The matrix elements of a cell without hopping between the rings

Two electron operators have a matrix element between the limit states only if they sit on the same
ring, and then it is a matrix element of this ring.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace CellRing

variable {m : ℕ} [NeZero m] {ν : ℝ} (R : RingData ν)

/-- Two electron operators between product states. -/
theorem two_point (τ : ℝ) (a' a : ZMod m) (j' j : RMode) (b' b : Bool) (ξ η : Conf m) :
    star (Ph R ξ) ⬝ᵥ ((Bf a' (lx j' b') * ht (HK m R) τ * Bf a (lx j b)) *ᵥ Ph R η) =
      if a' = a then (if ∀ c, c ≠ a → ξ c = η c then mx R τ j' j b' b (ξ a) (η a) else 0)
      else 0 := by
  have heven : ∀ c : ZMod m, parity RMode *ᵥ ph R (η c) = ph R (η c) := fun c => ph_even R _
  set w : Finset RMode → ℂ := ht (rh R) τ *ᵥ (lx j b *ᵥ ph R (η a)) with hw
  have h1 : ht (HK m R) τ *ᵥ (Bf a (lx j b) *ᵥ Ph R η) =
      pv (Function.update (fun c => ph R (η c)) a w) := by
    rw [Ph, Bf, fer_mulVec _ _ _ fun c _ => heven c, HK, ht_pv]
    congr 1
    funext c
    by_cases hc : c = a
    · subst hc
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hc, Function.update_of_ne hc, heat_ph]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]
  by_cases ha : a' = a
  · subst ha
    rw [ite_eq_left rfl, Bf, fer_mulVec, Function.update_self, Function.update_idem, Ph,
      star_pv_dotProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a'), Function.update_self]
    · have h2 : star (ph R (ξ a')) ⬝ᵥ (lx j' b' *ᵥ w) = mx R τ j' j b' b (ξ a') (η a') := by
        rw [hw, mx, me, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h2]
      by_cases hoff : ∀ c, c ≠ a' → ξ c = η c
      · rw [ite_eq_left hoff, Finset.prod_eq_one, mul_one]
        intro c hc
        have hc' := Finset.ne_of_mem_erase hc
        rw [Function.update_of_ne hc', hoff c hc', ph_unit]
      · rw [ite_eq_right hoff]
        push Not at hoff
        obtain ⟨c, hc, hne⟩ := hoff
        rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩), mul_zero]
        rw [Function.update_of_ne hc, ph_orth R hne]
    · intro c hc
      have hc' : c ≠ a' := fun h => by simp [h] at hc
      rw [Function.update_of_ne hc']
      exact heven c
  · rw [ite_eq_right ha, Bf, fer_mulVec_odd ha, dotProduct_smul, Ph, star_pv_dotProduct]
    · refine smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ a) ?_)
      rw [Function.update_of_ne (Ne.symm ha), Function.update_self]
      exact dot_even_odd (ph_even R _) (ht_lx_odd R τ j b _)
    · intro c hc
      rw [Function.update_of_ne hc]
      exact heven c
    · rw [Function.update_self]
      exact ht_lx_odd R τ j b _

/-- The operator of the two electrons. -/
noncomputable abbrev tp (τ : ℝ) (a' a : ZMod m) (j' j : RMode) (b' b : Bool) :
    Matrix (KIdx m) (KIdx m) ℂ := Bf a' (lx j' b') * ht (HK m R) τ * Bf a (lx j b)

theorem tp_oo (τ : ℝ) (a' a : ZMod m) (j' j : RMode) (b' b : Bool) :
    star (fo R m) ⬝ᵥ (tp R τ a' a j' j b' b *ᵥ fo R m) =
      if a' = a then mx R τ j' j b' b false false else 0 := by
  rw [fo, two_point]
  simp [noPair]

theorem star_fp : star (fp R m) = ∑ b : ZMod m, ((√m)⁻¹ : ℂ) • star (Ph R (onePair b)) := by
  rw [fp_eq, star_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_smul]
  congr 1
  simp

theorem tp_po (τ : ℝ) (a' a : ZMod m) (j' j : RMode) (b' b : Bool) :
    star (fp R m) ⬝ᵥ (tp R τ a' a j' j b' b *ᵥ fo R m) =
      ((√m)⁻¹ : ℂ) * if a' = a then mx R τ j' j b' b true false else 0 := by
  rw [star_fp, sum_dotProduct]
  have h1 : ∀ d : ZMod m, (((√m)⁻¹ : ℂ) • star (Ph R (onePair d))) ⬝ᵥ
      (tp R τ a' a j' j b' b *ᵥ fo R m) = if d = a then
        ((√m)⁻¹ : ℂ) * (if a' = a then mx R τ j' j b' b true false else 0) else 0 := by
    intro d
    rw [smul_dotProduct, fo, two_point, smul_eq_mul]
    by_cases hd : d = a
    · subst hd
      have h2 : ∀ c, c ≠ d → onePair d c = (noPair : Conf m) c := fun c hc => by
        simp [onePair, noPair, hc]
      rw [ite_eq_left (rfl : d = d), ite_eq_left h2]
      simp [onePair, noPair]
    · have h2 : ¬∀ c, c ≠ a → onePair d c = (noPair : Conf m) c := fun h => by
        have := h d hd
        simp [onePair, noPair] at this
      rw [ite_eq_right hd, ite_eq_right h2]
      simp
  rw [Finset.sum_congr rfl fun d _ => h1 d, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a)]

theorem sqrt_inv_sq : ((√m)⁻¹ : ℂ) * ((√m)⁻¹ : ℂ) = (m : ℂ)⁻¹ := by
  have h := sqrt_inv_mul (m := m)
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp at h ⊢
  linear_combination h

theorem tp_pp (τ : ℝ) (a' a : ZMod m) (j' j : RMode) (b' b : Bool) :
    star (fp R m) ⬝ᵥ (tp R τ a' a j' j b' b *ᵥ fp R m) =
      (m : ℂ)⁻¹ * if a' = a then (mx R τ j' j b' b true true +
        ((m : ℂ) - 1) * mx R τ j' j b' b false false) else 0 := by
  rw [star_fp, sum_dotProduct]
  have h1 : ∀ d : ZMod m, (((√m)⁻¹ : ℂ) • star (Ph R (onePair d))) ⬝ᵥ
      (tp R τ a' a j' j b' b *ᵥ fp R m) = (m : ℂ)⁻¹ * (if a' = a then
        (if d = a then mx R τ j' j b' b true true - mx R τ j' j b' b false false else 0) +
          mx R τ j' j b' b false false else 0) := by
    intro d
    rw [fp_eq, Matrix.mulVec_sum, dotProduct_sum, Finset.sum_eq_single d]
    · rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, two_point, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, sqrt_inv_sq, ite_eq_left fun _ _ => rfl]
      by_cases hd : d = a
      · subst hd
        simp [onePair]
      · have h2 : (onePair d : Conf m) a = false := by simp [onePair, Ne.symm hd]
        rw [h2, ite_eq_right hd, zero_add]
    · intro e _ hed
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, two_point]
      have h2 : ¬∀ c, c ≠ a → onePair d c = (onePair e : Conf m) c := by
        intro h
        by_cases hd : d = a
        · have h3 := h e (fun h4 => hed (h4.trans hd.symm))
          simp [onePair, hed] at h3
        · have h3 := h d hd
          simp [onePair, Ne.symm hed] at h3
      rw [ite_eq_right h2]
      simp
    · exact fun h => absurd (Finset.mem_univ d) h
  rw [Finset.sum_congr rfl fun d _ => h1 d, ← Finset.mul_sum]
  congr 1
  by_cases ha : a' = a
  · simp only [eq_true ha, ite_true]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a),
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  · simp [ha]

/-- The pair operator on the ring `1`. -/
theorem pair_po (X : Op RMode) :
    star (fp R m) ⬝ᵥ (lift 1 X *ᵥ fo R m) = ((√m)⁻¹ : ℂ) * me R true X false := by
  rw [star_fp, sum_dotProduct, Finset.sum_eq_single (1 : ZMod m)]
  · rw [smul_dotProduct, smul_eq_mul, fo, Ph, Ph, lift_mulVec, star_pv_dotProduct,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : ZMod m)), Function.update_self,
      Finset.prod_eq_one, mul_one]
    · simp [onePair, noPair, me]
    · intro c hc
      have hc' := Finset.ne_of_mem_erase hc
      rw [Function.update_of_ne hc']
      have h2 : (onePair 1 : Conf m) c = false := by simp [onePair, hc']
      rw [h2]
      exact ph_unit R false
  · intro d _ hd
    rw [smul_dotProduct, fo, Ph, Ph, lift_mulVec, star_pv_dotProduct]
    refine smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ d) ?_)
    rw [Function.update_of_ne hd]
    have h2 : (onePair d : Conf m) d = true := by simp [onePair]
    rw [h2]
    exact ph_orth R (by simp [noPair])
  · exact fun h => absurd (Finset.mem_univ _) h

end CellRing

end MeissnerFlux
