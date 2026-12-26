-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.CellExistsSecond

/-!
# The two ground states of a cell

The effective operator of second order is the operator of the pairs on the cycle. So for a weak
hopping between the rings and the right energy of the sites the cell has two ground states.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open MeasureTheory

namespace CellRing

section Effective

variable {m : ℕ} [NeZero m] {ν : ℝ} (R : RingData ν)

/-- The numbers `-D_{rs}`. -/
noncomputable def dd (r s : Bool) : ℝ := ∫ τ in Set.Ioi (0 : ℝ), dI R r s τ

/-- The coupling `u` of a ring. -/
noncomputable def uu : ℝ := ∫ τ in Set.Ioi (0 : ℝ), uI R τ

theorem dd_comm (r s : Bool) : dd R r s = dd R s r := by
  unfold dd
  congr 1
  funext τ
  exact dI_comm R r s τ

/-- The repulsion of pairs on neighboring rings. -/
noncomputable def vv : ℝ := 2 * dd R false true - dd R false false - dd R true true

theorem vv_pos : 0 < vv R := by
  have h : dd R false false + dd R true true < 2 * dd R false true := by
    have h1 := R.repel
    have h2 : ∀ r s, coupD (rh R) (rv R r) (rv R s) = dd R r s := coupD_eq R
    have h3 := h2 false false
    have h4 := h2 true true
    have h5 := h2 false true
    rw [← h3, ← h4, ← h5]
    exact h1
  unfold vv
  linarith

theorem uu_pos : 0 < uu R := ring_u_pos R

/-- The coefficient of the number of electrons. -/
noncomputable def c1 : ℝ := -(dd R false true - dd R false false + uu R)

variable (m)

/-- The number that is added to the Hamiltonian in second order. -/
noncomputable def DK : Matrix (KIdx m) (KIdx m) ℂ :=
  (m * dd R false false) • 1 + c1 R • (NK m - ((4 * m : ℕ) : ℂ) • 1)

variable {m}

/-- The matrix elements of the operator of second order. -/
theorem E_elt (hm : 3 ≤ m) (ξ η : Conf m) :
    star (Ph R ξ) ⬝ᵥ ((star (YK m R) * HK m R * YK m R) *ᵥ Ph R η) =
      ((∑ a : ZMod m, ((if ξ = η then dd R (η a) (η (a + 1)) else 0) +
        (if η a ≠ η (a + 1) ∧ ξ = flipConf a η then uu R else 0)) : ℝ) : ℂ) := by
  have hm2 : 2 ≤ m := by omega
  have hTG : ∀ ζ : Conf m, (hopT m * GK m R) *ᵥ Ph R ζ = hopT m *ᵥ Ph R ζ := fun ζ => by
    rw [← Matrix.mulVec_mulVec, GK_Ph]
  have h1 : star (YK m R) * HK m R = (hopT m * GK m R)ᴴ := by
    rw [← HK_mul_YK R hm2, Matrix.conjTranspose_mul, (HK_isHermitian m R).eq]
    rfl
  have h2 : star (Ph R ξ) ⬝ᵥ ((star (YK m R) * HK m R * YK m R) *ᵥ Ph R η) =
      dotL (hopT m *ᵥ Ph R ξ) (Ph R η) (YK m R) := by
    rw [h1, ← Matrix.mulVec_mulVec, ← dot_mulVec_left, hTG]
    rfl
  have h3 : dotL (hopT m *ᵥ Ph R ξ) (Ph R η) (YK m R) = ∫ τ in Set.Ioi (0 : ℝ),
      dotL (hopT m *ᵥ Ph R ξ) (Ph R η) (ht (HK m R) τ * (hopT m * GK m R)) :=
    ((dotL (hopT m *ᵥ Ph R ξ) (Ph R η)).integral_comp_comm (YK_integrable R hm2)).symm
  have h4 : ∀ τ : ℝ, dotL (hopT m *ᵥ Ph R ξ) (Ph R η) (ht (HK m R) τ * (hopT m * GK m R)) =
      ((∑ a : ZMod m, ((if ξ = η then dI R (η a) (η (a + 1)) τ else 0) +
        (if η a ≠ η (a + 1) ∧ ξ = flipConf a η then uI R τ else 0)) : ℝ) : ℂ) := by
    intro τ
    rw [dotL_apply, ← Matrix.mulVec_mulVec, hTG]
    exact hop_form R hm τ ξ η
  rw [h2, h3]
  simp only [h4]
  rw [integral_complex_ofReal]
  congr 1
  have hint1 : ∀ a : ZMod m, Integrable (fun τ => if ξ = η then dI R (η a) (η (a + 1)) τ else 0)
      (volume.restrict (Set.Ioi 0)) := by
    intro a
    split_ifs
    · exact integrableOn_dI R _ _
    · exact integrable_zero _ _ _
  have hint2 : ∀ a : ZMod m, Integrable
      (fun τ => if η a ≠ η (a + 1) ∧ ξ = flipConf a η then uI R τ else 0)
      (volume.restrict (Set.Ioi 0)) := by
    intro a
    split_ifs
    · exact integrableOn_uI R
    · exact integrable_zero _ _ _
  refine (integral_finsetSum _ fun a _ => (hint1 a).add (hint2 a)).trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (integral_add (hint1 a) (hint2 a)).trans ?_
  congr 1
  · split_ifs
    · rfl
    · exact integral_zero _ _
  · split_ifs
    · rfl
    · exact integral_zero _ _

theorem DK_Ph (η : Conf m) : DK m R *ᵥ Ph R η =
    ((m * dd R false false + c1 R * ((∑ a, (kn (η a) : ℝ)) - 4 * m) : ℝ) : ℂ) • Ph R η := by
  rw [DK, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, NK_Ph, ← Complex.coe_smul, ← Complex.coe_smul]
  push_cast
  module

theorem DK_comm_GK : DK m R * GK m R = GK m R * DK m R := by
  rw [DK, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, NK_comm_GK, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]

theorem DK_isHermitian : (DK m R).IsHermitian := by
  rw [Matrix.IsHermitian, DK, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, (NK_isHermitian m).eq]
  simp

/-- The effective operator of second order, `-Π T R T Π` and the added numbers. -/
noncomputable def WK (m : ℕ) [NeZero m] : Matrix (KIdx m) (KIdx m) ℂ :=
  GK m R * DK m R - star (YK m R) * HK m R * YK m R

theorem W_elt (hm : 3 ≤ m) (ξ η : Conf m) :
    star (Ph R ξ) ⬝ᵥ (WK R m *ᵥ Ph R η) = pairHam (vv R) (uu R) ξ η := by
  rw [WK, Matrix.sub_mulVec, dotProduct_sub, E_elt R hm, ← DK_comm_GK, ← Matrix.mulVec_mulVec,
    GK_Ph, DK_Ph, dotProduct_smul, Ph_dot, pairHam, smul_eq_mul]
  have hlocal : ∀ x y : Bool, dd R x y + ((if x = true ∧ y = true then vv R else 0) +
      uu R * ((if x = true then 1 else 0) + if y = true then 1 else 0)) =
      dd R false false - c1 R * ((if x = true then 1 else 0) + if y = true then 1 else 0) := by
    intro x y
    cases x <;> cases y <;> simp [vv, c1, dd_comm R true false] <;> ring
  have hshift : ∑ a : ZMod m, (if η (a + 1) = true then (1 : ℝ) else 0) =
      ∑ a : ZMod m, if η a = true then (1 : ℝ) else 0 :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) fun a => if η a = true then (1 : ℝ) else 0
  have hkn : ∑ a : ZMod m, (kn (η a) : ℝ) =
      4 * m - 2 * ∑ a : ZMod m, if η a = true then (1 : ℝ) else 0 := by
    have h1 : ∀ a, (kn (η a) : ℝ) = 4 - 2 * if η a = true then (1 : ℝ) else 0 := by
      intro a
      cases η a <;> simp [kn]
      norm_num
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  by_cases h : ξ = η
  · simp only [eq_true h, ite_true, mul_one]
    rw [← Complex.ofReal_sub]
    congr 1
    have hsum := Finset.sum_congr rfl fun (a : ZMod m) (_ : a ∈ Finset.univ) =>
      hlocal (η a) (η (a + 1))
    rw [hkn]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hshift,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum ⊢
    linarith
  · simp only [eq_false h, ite_false, mul_zero, zero_add, zero_sub, Finset.sum_neg_distrib]
    push_cast
    rfl

theorem GK_mul_WK (hm : 2 ≤ m) : GK m R * WK R m = WK R m := by
  have h1 : star (YK m R) * HK m R = GK m R * hopT m := by
    have h2 := congrArg Matrix.conjTranspose (HK_mul_YK R hm)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (HK_isHermitian m R).eq,
      (GK_isHermitian m R).eq, (hopT_isHermitian m).eq] at h2
  rw [WK, h1, Matrix.mul_sub, ← Matrix.mul_assoc, GK_mul_GK, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, GK_mul_GK]

theorem WK_isHermitian : (WK R m).IsHermitian := by
  refine Matrix.IsHermitian.sub ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (GK_isHermitian m R).eq,
      (DK_isHermitian R).eq, DK_comm_GK]
  · exact Matrix.isHermitian_conjTranspose_mul_mul (YK m R) (HK_isHermitian m R)

theorem WK_mul_GK (hm : 2 ≤ m) : WK R m * GK m R = WK R m := by
  have h := congrArg Matrix.conjTranspose (GK_mul_WK R hm)
  rwa [Matrix.conjTranspose_mul, (GK_isHermitian m R).eq, (WK_isHermitian R).eq] at h

theorem WK_eq (hm : 3 ≤ m) : WK R m =
    JK m R * (pairHam (vv R) (uu R) : Matrix (Conf m) (Conf m) ℂ) * (JK m R)ᴴ := by
  have h1 : (JK m R)ᴴ * WK R m * JK m R =
      (pairHam (vv R) (uu R) : Matrix (Conf m) (Conf m) ℂ) := by
    ext ξ η
    rw [← W_elt R hm, Matrix.mul_assoc]
    rfl
  rw [← h1]
  calc WK R m = GK m R * WK R m * GK m R := by
        rw [GK_mul_WK R (by omega), WK_mul_GK R (by omega)]
    _ = _ := by
        rw [← JK_mul]
        simp only [Matrix.mul_assoc]

/-- The product state without pairs. -/
def fo (m : ℕ) [NeZero m] : KIdx m → ℂ := Ph R noPair

/-- The state with one pair and constant amplitude. -/
noncomputable def fp (m : ℕ) [NeZero m] : KIdx m → ℂ := JK m R *ᵥ vecP

theorem fo_eq : fo R m = JK m R *ᵥ vecO := (JK_mulVec_single m R noPair).symm

theorem fp_eq : fp R m = ∑ b : ZMod m, ((√m)⁻¹ : ℂ) • Ph R (onePair b) := by
  rw [fp, vecP, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [Matrix.mulVec_smul, JK_mulVec_single]

theorem JK_dot (x y : Conf m → ℂ) : star (JK m R *ᵥ x) ⬝ᵥ (JK m R *ᵥ y) = star x ⬝ᵥ y := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, JK_mul',
    Matrix.one_mulVec]

theorem fo_unit : star (fo R m) ⬝ᵥ fo R m = 1 := by rw [fo_eq, JK_dot, vecO_unit]

theorem fp_unit : star (fp R m) ⬝ᵥ fp R m = 1 := by rw [fp, JK_dot, vecP_unit]

theorem fo_num : NK m *ᵥ fo R m = ((4 * m : ℕ) : ℂ) • fo R m := by
  rw [fo, NK_Ph]
  congr 2
  simp [noPair, kn, ZMod.card, mul_comm]

theorem fp_num : NK m *ᵥ fp R m = ((4 * m - 2 : ℕ) : ℂ) • fp R m := by
  rw [fp_eq, Matrix.mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mulVec_smul, NK_Ph, smul_comm]
  congr 3
  have h1 : ∀ a : ZMod m, kn (onePair b a) + (if a = b then 2 else 0) = 4 := by
    intro a
    by_cases h : a = b <;> simp [onePair, kn, h]
  have h2 := Finset.sum_congr rfl fun (a : ZMod m) (_ : a ∈ Finset.univ) => h1 a
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ b),
    Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at h2
  omega

theorem mulVec_fp {A : Matrix (KIdx m) (KIdx m) ℂ} (h : ∀ η, A *ᵥ Ph R η = 0) :
    A *ᵥ fp R m = 0 := by
  rw [fp_eq, Matrix.mulVec_sum]
  exact Finset.sum_eq_zero fun b _ => by rw [Matrix.mulVec_smul, h, smul_zero]

theorem GK_fp : GK m R *ᵥ fp R m = fp R m := by
  rw [fp_eq, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [Matrix.mulVec_smul, GK_Ph]

theorem conj_proj1 {k n : Type*} [Fintype n] (A : Matrix k n ℂ) (x : n → ℂ) :
    A * proj1 x * Aᴴ = Matrix.vecMulVec (A *ᵥ x) (star (A *ᵥ x)) := by
  have h1 : A * Matrix.vecMulVec x (star x) = Matrix.vecMulVec (A *ᵥ x) (star x) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [proj1, h1, Matrix.star_mulVec, Matrix.vecMulVec_mul]

theorem J_proj1 (x : Conf m → ℂ) :
    JK m R * proj1 x * (JK m R)ᴴ = proj1 (JK m R *ᵥ x) := conj_proj1 (JK m R) x

/-- The gap of the effective operator. -/
theorem WK_gap (hm : 3 ≤ m) : ∃ δ > (0 : ℝ),
    δ • (GK m R - (proj1 (fo R m) + proj1 (fp R m))) ≤ WK R m := by
  obtain ⟨δ, hδ, hle⟩ := pairHam_gap (m := m) (by omega) (vv_pos R).le (uu_pos R)
  refine ⟨δ, hδ, ?_⟩
  have h1 := (Matrix.le_iff.1 hle).mul_mul_conjTranspose_same (JK m R)
  rw [Matrix.le_iff]
  convert h1 using 1
  rw [WK_eq R hm, fo_eq, fp, ← J_proj1, ← J_proj1, ← JK_mul]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.mul_add, Matrix.add_mul]

theorem WK_elt_zero (hm : 3 ≤ m) {x : Conf m → ℂ} (hx : IsKer x) :
    star (JK m R *ᵥ x) ⬝ᵥ (WK R m *ᵥ (JK m R *ᵥ x)) = 0 := by
  have h1 : WK R m *ᵥ (JK m R *ᵥ x) = 0 := by
    rw [WK_eq R hm, Matrix.mulVec_mulVec, Matrix.mul_assoc, JK_mul', Matrix.mul_one,
      ← Matrix.mulVec_mulVec, mulVec_of_isKer hx, Matrix.mulVec_zero]
  rw [h1, dotProduct_zero]

variable (m)

/-- The Hamiltonian of the cell with the hopping `t` and with the numbers of second order. -/
noncomputable def AK (t : ℝ) : Matrix (KIdx m) (KIdx m) ℂ :=
  HK m R + t • hopT m + t ^ 2 • DK m R

variable {m}

/-- **The second order.** -/
theorem second_order (hm : 4 ≤ m) : ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ C' > (0 : ℝ), ∃ t₀ > (0 : ℝ),
    ∀ t : ℝ, 0 < t → t ≤ t₀ →
      (δ * t ^ 2) • (1 - (proj1 (fo R m) + proj1 (fp R m))) -
        (C * t ^ 3) • (1 : Matrix (KIdx m) (KIdx m) ℂ) ≤ AK m R t ∧
      (∃ ψ, NK m *ᵥ ψ = ((4 * m : ℕ) : ℂ) • ψ ∧ 1 / 2 ≤ (star ψ ⬝ᵥ ψ).re ∧
        (star ψ ⬝ᵥ (AK m R t *ᵥ ψ)).re ≤ C' * t ^ 3) ∧
      ∃ ψ, NK m *ᵥ ψ = ((4 * m - 2 : ℕ) : ℂ) • ψ ∧ 1 / 2 ≤ (star ψ ⬝ᵥ ψ).re ∧
        (star ψ ⬝ᵥ (AK m R t *ᵥ ψ)).re ≤ C' * t ^ 3 := by
  obtain ⟨δ, hδ, hW⟩ := WK_gap R (by omega : 3 ≤ m)
  obtain ⟨C, hC, t₁, ht₁, hlow⟩ := pert_lower (H₀ := HK m R) (T := hopT m) (D := DK m R)
    (G := GK m R) (Y := YK m R) (P := proj1 (fo R m) + proj1 (fp R m)) R.g₀_pos hδ
    (hopT_isHermitian m) (DK_isHermitian R) (GK_isHermitian m R) (GK_mul_GK m R)
    (HK_isHermitian m R) (HK_gap m R) (GK_hop_GK m R (by omega)) (DK_comm_GK R)
    (HK_mul_YK R (by omega)) hW
  obtain ⟨Co, hCo, tO, htO, hupo⟩ := exists_trial (φ := fo R m) (HK_isHermitian m R)
    (hopT_isHermitian m) (GK_isHermitian m R) (D := DK m R) (fo_unit R) (HK_Ph m R _) (GK_Ph m R _)
    (HK_mul_YK R (by omega)) (by
      have h := WK_elt_zero R (by omega : 3 ≤ m) (isKer_vecO (m := m))
      rw [← fo_eq] at h
      exact h)
  obtain ⟨Cp, hCp, tP, htP, hupp⟩ := exists_trial (φ := fp R m) (HK_isHermitian m R)
    (hopT_isHermitian m) (GK_isHermitian m R) (D := DK m R) (fp_unit R)
    (mulVec_fp R (HK_Ph m R)) (GK_fp R) (HK_mul_YK R (by omega))
    (WK_elt_zero R (by omega : 3 ≤ m) (isKer_vecP (m := m) (by omega)))
  have hnum : ∀ {k : ℕ} {φ : KIdx m → ℂ} (t : ℝ), NK m *ᵥ φ = (k : ℂ) • φ →
      NK m *ᵥ (φ - (t : ℂ) • (YK m R *ᵥ φ)) = (k : ℂ) • (φ - (t : ℂ) • (YK m R *ᵥ φ)) := by
    intro k φ t hφ
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, NK_comm_YK R (by omega),
      ← Matrix.mulVec_mulVec, hφ, Matrix.mulVec_smul, smul_sub, smul_comm]
  refine ⟨δ, hδ, C, hC, Co + Cp, by positivity, min t₁ (min tO tP), by positivity,
    fun t ht htle => ⟨hlow t ht (htle.trans (min_le_left _ _)), ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hupo t ht (htle.trans ((min_le_right _ _).trans (min_le_left _ _)))
    refine ⟨_, hnum t (fo_num R), h1, h2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨h1, h2⟩ := hupp t ht (htle.trans ((min_le_right _ _).trans (min_le_right _ _)))
    refine ⟨_, hnum t (fp_num R), h1, h2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Effective

end CellRing

end MeissnerFlux
