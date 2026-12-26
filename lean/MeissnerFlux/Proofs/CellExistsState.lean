-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.CellExistsCell

/-!
# The two ground states of a cell, on its Fock space

For every `ε > 0` there is a hopping between the rings and an energy of the sites such that the cell
has two ground states with a gap, and these states and the Hamiltonian are close to their limits.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace CellRing

section Transport

variable {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]
  (V : Matrix k n ℂ) (hV : IsUni V)

theorem conjHom_mulVec (X : Matrix k k ℂ) (x : k → ℂ) :
    conjHom V hV X *ᵥ (Vᴴ *ᵥ x) = Vᴴ *ᵥ (X *ᵥ x) := by
  rw [conjHom_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, hV.right, Matrix.mul_one,
    ← Matrix.mulVec_mulVec]

include hV in
theorem tr_dot (x y : k → ℂ) : star (Vᴴ *ᵥ x) ⬝ᵥ (Vᴴ *ᵥ y) = star x ⬝ᵥ y := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.conjTranspose_conjTranspose, hV.right, Matrix.one_mulVec]

theorem conjHom_mono {X Y : Matrix k k ℂ} (h : X ≤ Y) : conjHom V hV X ≤ conjHom V hV Y := by
  rw [Matrix.le_iff, ← map_sub]
  exact (Matrix.le_iff.1 h).conjTranspose_mul_mul_same V

theorem conjHom_proj1 (x : k → ℂ) : conjHom V hV (proj1 x) = proj1 (Vᴴ *ᵥ x) := by
  have h := conj_proj1 Vᴴ x
  rw [Matrix.conjTranspose_conjTranspose] at h
  exact h

theorem conjHom_real_smul (r : ℝ) (X : Matrix k k ℂ) :
    conjHom V hV (r • X) = r • conjHom V hV X := by
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

theorem conjHom_one : conjHom V hV 1 = 1 := (conjHom V hV).map_one'

theorem conjHom_isHermitian {X : Matrix k k ℂ} (hX : X.IsHermitian) :
    (conjHom V hV X).IsHermitian := by
  change star (conjHom V hV X) = _
  rw [← map_star]
  congr 1

end Transport

section State

variable {m : ℕ} [NeZero m] {ν : ℝ} (R : RingData ν)

theorem HK_eq : HK m R = sumLift m (cellMatrix (hubbard 1 0 2 ν)) - (m * R.E₀) • 1 := by
  have h1 : ∀ a : ZMod m, lift a (rh R) =
      lift a (cellMatrix (hubbard 1 0 2 ν)) - (R.E₀ : ℂ) • 1 := fun a => by
    rw [rh, lift_sub, lift_smul, lift_one]
  rw [HK, sumLift, Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, sumLift, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Complex.coe_smul]
  push_cast
  rfl

theorem card_hSite : Fintype.card (HSite m) = 4 * m := by
  rw [Fintype.card_prod, ZMod.card, ZMod.card]

/-- The energy of the sites enters by the number of electrons. -/
theorem cellMatrix_shift (t s : ℝ) : cellMatrix (hubbard m t 2 (ν + s)) =
    cellMatrix (hubbard m t 2 ν) + (-s) • (cellNum (HSite m) - ((4 * m : ℕ) : ℂ) • 1) := by
  rw [hubbard_shift]
  change ((hubbard m t 2 ν).ham + shiftPoly (HSite m) s).eval singleCell = _
  rw [cellPoly_eval_add, shiftPoly_eval, card_hSite, ← Complex.coe_smul (-s), Complex.ofReal_neg]
  rfl

theorem AK_isHermitian (t : ℝ) : (AK m R t).IsHermitian := by
  refine ((HK_isHermitian m R).add ?_).add ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (hopT_isHermitian m).eq, star_trivial]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (DK_isHermitian R).eq, star_trivial]

variable {V : Matrix (KIdx m) (Finset (Mode 0 1 (HSite m))) ℂ} (hV : IsUni V)
  (hVa : ∀ M, conjHom V hV (cellAnn M) = ann M)
include hVa

theorem conjHom_NK : conjHom V hV (NK m) = cellNum (HSite m) := conjHom_num hV hVa

/-- The Hamiltonian with the numbers of second order, on the Fock space of the cell. -/
theorem conjHom_AK (t : ℝ) : conjHom V hV (AK m R t) = cellMatrix (hubbard m t 2 ν) -
    (m * R.E₀ - t ^ 2 * (m * dd R false false)) • 1 +
      (t ^ 2 * c1 R) • (cellNum (HSite m) - ((4 * m : ℕ) : ℂ) • 1) := by
  have h1 : AK m R t = (sumLift m (cellMatrix (hubbard 1 0 2 ν)) + t • hopT m) -
      (m * R.E₀ - t ^ 2 * (m * dd R false false)) • 1 +
        (t ^ 2 * c1 R) • (NK m - ((4 * m : ℕ) : ℂ) • 1) := by
    rw [AK, DK, HK_eq]
    module
  rw [h1, map_add, map_sub, conjHom_ham hV hVa, conjHom_real_smul, conjHom_real_smul, conjHom_one,
    map_sub, conjHom_NK hV hVa, map_smul, conjHom_one]

theorem conjHom_AK_real (t : ℝ) :
    (conjHom V hV (AK m R t)).map (starRingEnd ℂ) = conjHom V hV (AK m R t) := by
  rw [conjHom_AK R hV hVa]
  refine real_add (real_sub (cellMatrix_real _) (real_smul' real_one _)) (real_smul' ?_ _)
  refine real_sub cellNum_real ?_
  have h : ((4 * m : ℕ) : ℂ) • (1 : CellOp (HSite m)) = ((4 * m : ℕ) : ℝ) • 1 := by
    rw [← Complex.coe_smul]
    push_cast
    rfl
  rw [h]
  exact real_smul' real_one _

theorem conjHom_AK_comm (t : ℝ) : conjHom V hV (AK m R t) * cellNum (HSite m) =
    cellNum (HSite m) * conjHom V hV (AK m R t) := by
  rw [conjHom_AK R hV hVa, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    cellMatrix_comm]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one]

/-- **The two ground states of a cell.** -/
theorem exists_states (hm : 4 ≤ m) : ∃ K > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ t > (0 : ℝ),
    ∃ (ν₀ E g : ℝ) (o p : Finset (Mode 0 1 (HSite m)) → ℝ), 0 < g ∧ ∑ s, o s ^ 2 = 1 ∧
      ∑ s, p s ^ 2 = 1 ∧ cellNum (HSite m) *ᵥ cv o = ((4 * m : ℕ) : ℂ) • cv o ∧
      cellNum (HSite m) *ᵥ cv p = ((4 * m - 2 : ℕ) : ℂ) • cv p ∧
      cellMatrix (hubbard m t 2 ν₀) *ᵥ cv o = (E : ℂ) • cv o ∧
      cellMatrix (hubbard m t 2 ν₀) *ᵥ cv p = (E : ℂ) • cv p ∧
      g • (1 - (proj1 (cv o) + proj1 (cv p))) ≤ cellMatrix (hubbard m t 2 ν₀) - E • 1 ∧
      ‖proj1 (cv o) - proj1 (Vᴴ *ᵥ fo R m)‖ ≤ ε ∧ ‖proj1 (cv p) - proj1 (Vᴴ *ᵥ fp R m)‖ ≤ ε ∧
      ‖cellMatrix (hubbard m t 2 ν₀) - E • 1 - conjHom V hV (HK m R)‖ ≤ K * ε := by
  obtain ⟨δ, hδ, C, hC, C', hC', t₀, ht₀, h2nd⟩ := second_order R hm
  set B : CellOp (HSite m) := cellNum (HSite m) - ((4 * m : ℕ) : ℂ) • 1 with hB
  refine ⟨‖conjHom V hV (hopT m)‖ + ‖conjHom V hV (DK m R)‖ + ‖B‖ +
    ‖(1 : CellOp (HSite m))‖ + 1, by positivity, fun ε hε => ?_⟩
  have hnum : cellNum (HSite m) = numOp Finset.card := cellNum_eq
  have hNV : ∀ {k : ℕ} {φ : KIdx m → ℂ}, NK m *ᵥ φ = (k : ℂ) • φ →
      numOp Finset.card *ᵥ (Vᴴ *ᵥ φ) = (k : ℂ) • (Vᴴ *ᵥ φ) := by
    intro k φ hφ
    rw [← hnum, ← conjHom_NK hV hVa, conjHom_mulVec, hφ, Matrix.mulVec_smul]
  have hup : ∀ {k : ℕ} {t : ℝ}, (∃ ψ, NK m *ᵥ ψ = (k : ℂ) • ψ ∧ 1 / 2 ≤ (star ψ ⬝ᵥ ψ).re ∧
        (star ψ ⬝ᵥ (AK m R t *ᵥ ψ)).re ≤ C' * t ^ 3) →
      ∃ ψ, numOp Finset.card *ᵥ ψ = (k : ℂ) • ψ ∧ 1 / 2 ≤ (star ψ ⬝ᵥ ψ).re ∧
        (star ψ ⬝ᵥ (conjHom V hV (AK m R t) *ᵥ ψ)).re ≤ C' * t ^ 3 := by
    rintro k t ⟨ψ, h1, h2, h3⟩
    refine ⟨Vᴴ *ᵥ ψ, hNV h1, ?_, ?_⟩
    · rwa [tr_dot V hV]
    · rwa [conjHom_mulVec, tr_dot V hV]
  obtain ⟨t, ht, htε, o, p, E, μ, g, hg, ho1, hp1, ho2, hp2, ho3, hp3, hgap, hoc, hpc, hEc, hμc⟩ :=
    exists_two_ground (A := fun t => conjHom V hV (AK m R t)) (num := Finset.card)
      (ko := 4 * m) (kp := 4 * m - 2) (φo := Vᴴ *ᵥ fo R m) (φp := Vᴴ *ᵥ fp R m) (δ := δ) (C := C)
      (C' := C') (t₀ := t₀) (ε := min ε 1)
      (fun t => conjHom_isHermitian V hV (AK_isHermitian R t))
      (conjHom_AK_real R hV hVa) (fun t => by rw [← hnum]; exact conjHom_AK_comm R hV hVa t)
      (by omega) (by rw [tr_dot V hV, fo_unit]) (by rw [tr_dot V hV, fp_unit]) (hNV (fo_num R))
      (hNV (fp_num R)) hδ hC hC' ht₀
      (fun t ht htle => by
        have h := conjHom_mono V hV (h2nd t ht htle).1
        rwa [map_sub, conjHom_real_smul, conjHom_real_smul, map_sub, conjHom_one, map_add,
          conjHom_proj1, conjHom_proj1] at h)
      (fun t ht htle => hup (h2nd t ht htle).2.1) (fun t ht htle => hup (h2nd t ht htle).2.2)
      (by positivity)
  rw [← hnum] at ho2 hp2 ho3 hp3 hgap
  have hε1 : t ≤ ε := htε.trans (min_le_left _ _)
  have ht1 : t ≤ 1 := htε.trans (min_le_right _ _)
  -- the shift of the energy of the sites
  set s : ℝ := -(t ^ 2 * c1 R + μ) with hs
  set E' : ℝ := E + (m * R.E₀ - t ^ 2 * (m * dd R false false)) with hE'
  have hham : cellMatrix (hubbard m t 2 (ν + s)) =
      conjHom V hV (AK m R t) + μ • B + (E' - E) • 1 := by
    rw [cellMatrix_shift, conjHom_AK R hV hVa, ← hB, hs, hE']
    module
  have hdiff : cellMatrix (hubbard m t 2 (ν + s)) - E' • 1 =
      conjHom V hV (AK m R t) + μ • B - E • 1 := by
    rw [hham]
    module
  have heig : ∀ v : Finset (Mode 0 1 (HSite m)) → ℝ,
      (conjHom V hV (AK m R t) + μ • B) *ᵥ cv v = (E : ℂ) • cv v →
        cellMatrix (hubbard m t 2 (ν + s)) *ᵥ cv v = (E' : ℂ) • cv v := by
    intro v hv
    rw [hham, Matrix.add_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec, ← Complex.coe_smul,
      ← add_smul]
    push_cast
    congr 1
    ring
  refine ⟨t, ht, ν + s, E', g, o, p, hg, ho1, hp1, ho2, hp2, heig o ho3, heig p hp3, ?_,
    hoc.trans (min_le_left _ _), hpc.trans (min_le_left _ _), ?_⟩
  · rw [hdiff]
    exact hgap
  · have hdist : cellMatrix (hubbard m t 2 (ν + s)) - E' • 1 - conjHom V hV (HK m R) =
        t • conjHom V hV (hopT m) + t ^ 2 • conjHom V hV (DK m R) + μ • B - E • 1 := by
      rw [hdiff, AK, map_add, map_add, conjHom_real_smul, conjHom_real_smul]
      abel
    rw [hdist]
    have h1 : ‖t • conjHom V hV (hopT m)‖ ≤ ε * ‖conjHom V hV (hopT m)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      gcongr
    have h2 : ‖t ^ 2 • conjHom V hV (DK m R)‖ ≤ ε * ‖conjHom V hV (DK m R)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      nlinarith
    have h3 : ‖μ • B‖ ≤ ε * ‖B‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hμc.trans (min_le_left _ _)) (norm_nonneg _)
    have h4 : ‖E • (1 : CellOp (HSite m))‖ ≤ ε * ‖(1 : CellOp (HSite m))‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hEc.trans (min_le_left _ _)) (norm_nonneg _)
    have h5 := norm_sub_le (t • conjHom V hV (hopT m) + t ^ 2 • conjHom V hV (DK m R) + μ • B)
      (E • (1 : CellOp (HSite m)))
    have h6 := norm_add_le (t • conjHom V hV (hopT m) + t ^ 2 • conjHom V hV (DK m R)) (μ • B)
    have h7 := norm_add_le (t • conjHom V hV (hopT m)) (t ^ 2 • conjHom V hV (DK m R))
    nlinarith

end State

end CellRing

end MeissnerFlux
