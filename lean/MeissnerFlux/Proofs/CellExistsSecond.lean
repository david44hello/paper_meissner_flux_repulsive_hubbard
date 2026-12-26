-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.CellExistsEff
public import MeissnerFlux.Proofs.CellExistsDecay
public import MeissnerFlux.Proofs.CellExistsPert

/-!
# The energies of a cell in second order

The lower bound and the trial states of third order for the Hamiltonian of a cell on the product of
the Fock spaces of the rings.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open MeasureTheory

namespace CellRing

section Trial

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem dot_mulVec_left (A : Matrix n n ℂ) (x y : n → ℂ) :
    star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Aᴴ *ᵥ y) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

/-- The trial state `φ - t Y φ` has an energy of third order. -/
theorem exists_trial {H₀ T D G Y : Matrix n n ℂ} (hH : H₀.IsHermitian) (hT : T.IsHermitian)
    (hG : G.IsHermitian) {φ : n → ℂ} (hφ : star φ ⬝ᵥ φ = 1) (hHφ : H₀ *ᵥ φ = 0)
    (hGφ : G *ᵥ φ = φ) (hY : H₀ * Y = T * G)
    (hzero : star φ ⬝ᵥ ((G * D - star Y * H₀ * Y) *ᵥ φ) = 0) :
    ∃ C' > 0, ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      1 / 2 ≤ (star (φ - (t : ℂ) • (Y *ᵥ φ)) ⬝ᵥ (φ - (t : ℂ) • (Y *ᵥ φ))).re ∧
      (star (φ - (t : ℂ) • (Y *ᵥ φ)) ⬝ᵥ
        ((H₀ + t • T + t ^ 2 • D) *ᵥ (φ - (t : ℂ) • (Y *ᵥ φ)))).re ≤ C' * t ^ 3 := by
  set y : n → ℂ := Y *ᵥ φ with hy
  have hHy : H₀ *ᵥ y = T *ᵥ φ := by
    rw [hy, Matrix.mulVec_mulVec, hY, ← Matrix.mulVec_mulVec, hGφ]
  have h0 : star φ ⬝ᵥ (D *ᵥ φ - T *ᵥ y) = 0 := by
    rw [Matrix.sub_mulVec, dotProduct_sub] at hzero
    have h1 : star φ ⬝ᵥ ((G * D) *ᵥ φ) = star φ ⬝ᵥ (D *ᵥ φ) := by
      have h2 := dot_mulVec_left G φ (D *ᵥ φ)
      rw [hGφ, hG.eq, Matrix.mulVec_mulVec] at h2
      exact h2.symm
    have h3 : star φ ⬝ᵥ ((star Y * H₀ * Y) *ᵥ φ) = star φ ⬝ᵥ (T *ᵥ y) := by
      have h4 := dot_mulVec_left Y φ (H₀ *ᵥ y)
      have h5 := dot_mulVec_left H₀ y y
      have h6 := dot_mulVec_left T φ y
      rw [hHy, hH.eq] at h5
      rw [hT.eq] at h6
      rw [← h6, h5, ← hy] at *
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hy]
      exact h4.symm
    rw [h1, h3] at hzero
    rw [dotProduct_sub]
    exact hzero
  set z1 : ℂ := star φ ⬝ᵥ (D *ᵥ y) with hz1
  set z2 : ℂ := star y ⬝ᵥ (D *ᵥ φ - T *ᵥ y) with hz2
  set z3 : ℂ := star y ⬝ᵥ (D *ᵥ y) with hz3
  set w : ℂ := star φ ⬝ᵥ y with hw
  refine ⟨‖z1‖ + ‖z2‖ + ‖z3‖ + 1, by positivity, min 1 (1 / (4 * (‖w‖ + 1))), by positivity,
    fun t ht htle => ⟨?_, ?_⟩⟩
  · have h1 : star (φ - (t : ℂ) • y) ⬝ᵥ (φ - (t : ℂ) • y) =
        1 - (t : ℂ) * w - (t : ℂ) * (starRingEnd ℂ) w + ((t ^ 2 : ℝ) : ℂ) * (star y ⬝ᵥ y) := by
      have h2 : star y ⬝ᵥ φ = (starRingEnd ℂ) w := star_dot_comm φ y
      rw [star_sub, star_smul, Complex.star_def, Complex.conj_ofReal]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hφ, h2, ← hw]
      push_cast
      ring
    have h3 : 0 ≤ (star y ⬝ᵥ y).re := by
      rw [star_dot_self, Complex.ofReal_re]
      exact Finset.sum_nonneg fun _ _ => by positivity
    have h4 : t * w.re ≤ 1 / 4 := by
      have h5 := htle.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h5
      have h6 : t * w.re ≤ t * ‖w‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm w) ht.le
      nlinarith
    rw [h1]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul,
      Complex.conj_re]
    have h7 : 0 ≤ t ^ 2 * (star y ⬝ᵥ y).re := by positivity
    linarith
  · have ht1 : t ≤ 1 := htle.trans (min_le_left _ _)
    have h1 : (H₀ + t • T + t ^ 2 • D) *ᵥ (φ - (t : ℂ) • y) =
        ((t ^ 2 : ℝ) : ℂ) • (D *ᵥ φ - T *ᵥ y) - ((t ^ 3 : ℝ) : ℂ) • (D *ᵥ y) := by
      simp only [Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.smul_mulVec, hHφ,
        hHy, ← Complex.coe_smul]
      push_cast
      module
    have h2 : star (φ - (t : ℂ) • y) ⬝ᵥ ((H₀ + t • T + t ^ 2 • D) *ᵥ (φ - (t : ℂ) • y)) =
        ((t ^ 3 : ℝ) : ℂ) * (-z1 - z2 + (t : ℂ) * z3) := by
      rw [h1, star_sub, star_smul, Complex.star_def, Complex.conj_ofReal]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_sub] at h0
      have h3 : z2 = star y ⬝ᵥ (D *ᵥ φ) - star y ⬝ᵥ (T *ᵥ y) := by rw [hz2, dotProduct_sub]
      rw [h3, hz1, hz3]
      push_cast
      linear_combination ((t : ℂ) ^ 2) * h0
    rw [h2, Complex.re_ofReal_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h4 : (-z1 - z2 + (t : ℂ) * z3).re ≤ ‖z1‖ + ‖z2‖ + ‖z3‖ := by
      refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
      have h5 : ‖-z1 - z2‖ ≤ ‖z1‖ + ‖z2‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg]
      have h6 : ‖(t : ℂ) * z3‖ ≤ ‖z3‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
        exact mul_le_of_le_one_left (norm_nonneg _) ht1
      linarith
    linarith

end Trial

section Lifts

variable {m : ℕ} [NeZero m]

theorem lift_nonneg (a : ZMod m) {X : Op RMode} (hX : 0 ≤ X) : 0 ≤ lift a X := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hX
  rw [lift_mul]
  have h : lift a (star B) = star (lift a B) := (lift_conjTranspose a B).symm
  rw [h]
  exact star_mul_self_nonneg _

theorem sumLift_conjTranspose {X : Op RMode} (hX : X.IsHermitian) :
    (sumLift m X).IsHermitian := by
  rw [Matrix.IsHermitian, sumLift, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [lift_conjTranspose, hX.eq]

theorem sumLift_comm {X Y : Op RMode} (h : X * Y = Y * X) :
    Commute (sumLift m X) (sumLift m Y) := by
  unfold sumLift
  refine Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    change lift a X * lift a Y = lift a Y * lift a X
    rw [← lift_mul, ← lift_mul, h]
  · exact lift_commute hab X Y

theorem sumLift_mulVec (X : Op RMode) (v : ZMod m → Finset RMode → ℂ) :
    sumLift m X *ᵥ pv v = ∑ a, pv (Function.update v a (X *ᵥ v a)) := by
  rw [sumLift, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun a _ => lift_mulVec a X v

/-- The complement of a product of projections is at most the sum of the complements. -/
theorem one_sub_tens_le {q : Op RMode} (hq : qᴴ = q) (hq2 : q * q = q) :
    1 - tens (fun _ : ZMod m => q) ≤ sumLift m (1 - q) := by
  have key : ∀ s : Finset (ZMod m), (tens fun a => if a ∈ s then q else 1)ᴴ =
      (tens fun a => if a ∈ s then q else 1) ∧
      (tens fun a => if a ∈ s then q else 1) * (tens fun a => if a ∈ s then q else 1) =
        (tens fun a => if a ∈ s then q else 1) ∧
      1 - (tens fun a => if a ∈ s then q else 1) ≤ ∑ a ∈ s, lift a (1 - q) := by
    intro s
    have hh : (tens fun a => if a ∈ s then q else 1)ᴴ = (tens fun a => if a ∈ s then q else 1) := by
      rw [tens_conjTranspose]
      congr 1
      funext a
      split_ifs
      · exact hq
      · exact Matrix.conjTranspose_one
    have hh2 : (tens fun a => if a ∈ s then q else 1) * (tens fun a => if a ∈ s then q else 1) =
        (tens fun a => if a ∈ s then q else 1) := by
      rw [tens_mul]
      congr 1
      funext a
      split_ifs
      · exact hq2
      · exact Matrix.one_mul 1
    refine ⟨hh, hh2, ?_⟩
    clear hh hh2
    induction s using Finset.induction_on with
    | empty => simp [tens_one]
    | insert a s ha ih =>
      set P : Matrix (KIdx m) (KIdx m) ℂ := tens fun a => if a ∈ s then q else 1 with hP
      have hPh : Pᴴ = P := by
        rw [hP, tens_conjTranspose]
        congr 1
        funext a
        split_ifs
        · exact hq
        · exact Matrix.conjTranspose_one
      have hP2 : P * P = P := by
        rw [hP, tens_mul]
        congr 1
        funext a
        split_ifs
        · exact hq2
        · exact Matrix.one_mul 1
      have hins : (tens fun b => if b ∈ insert a s then q else 1) = lift a q * P := by
        rw [hP, lift, tens_mul]
        congr 1
        funext b
        by_cases hb : b = a
        · subst hb
          simp [ha]
        · simp [hb]
      have hins' : P * lift a q = lift a q * P := by
        rw [hP, lift, tens_mul, tens_mul]
        congr 1
        funext b
        by_cases hb : b = a
        · subst hb
          simp [ha]
        · simp [Function.update_of_ne hb]
      set L : Matrix (KIdx m) (KIdx m) ℂ := lift a q with hL
      have hLh : Lᴴ = L := by rw [hL, lift_conjTranspose, hq]
      have hL2 : L * L = L := by rw [hL, ← lift_mul, hq2]
      have hZ : 0 ≤ (1 - L) * (1 - P) := by
        have h1 : (1 - L) * (1 - P) = star ((1 - L) * (1 - P)) * ((1 - L) * (1 - P)) := by
          have hs : star ((1 - L) * (1 - P)) = (1 - P) * (1 - L) := by
            rw [star_mul, star_sub, star_sub, star_one, Matrix.star_eq_conjTranspose,
              Matrix.star_eq_conjTranspose, hPh, hLh]
          have hL' : (1 - L) * (1 - L) = 1 - L := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hL2]
            abel
          have hP' : (1 - P) * (1 - P) = 1 - P := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hP2]
            abel
          have hc : (1 - P) * (1 - L) = (1 - L) * (1 - P) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hins']
            abel
          calc (1 - L) * (1 - P) = (1 - L) * ((1 - P) * (1 - P)) := by rw [hP']
            _ = (1 - P) * (1 - L) * (1 - P) := by rw [← Matrix.mul_assoc, ← hc]
            _ = (1 - P) * ((1 - L) * (1 - L)) * (1 - P) := by rw [hL']
            _ = _ := by rw [hs]; simp only [Matrix.mul_assoc]
        rw [h1]
        exact star_mul_self_nonneg _
      rw [Finset.sum_insert ha, hins, lift_sub, lift_one, ← hL, ← sub_nonneg]
      have hsum := add_nonneg (sub_nonneg.2 ih) hZ
      refine hsum.trans_eq ?_
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
      abel
  have h := (key Finset.univ).2.2
  simpa [sumLift] using h

end Lifts

section Cell

variable (m : ℕ) [NeZero m] {ν : ℝ} (R : RingData ν)

/-- The Hamiltonian of the rings, with the lowest eigenvalue zero. -/
noncomputable def HK : Matrix (KIdx m) (KIdx m) ℂ := sumLift m (rh R)

/-- The projection onto the products of the ground states. -/
def GK : Matrix (KIdx m) (KIdx m) ℂ := tens fun _ => rp R

/-- The number of electrons. -/
noncomputable def NK : Matrix (KIdx m) (KIdx m) ℂ := sumLift m (cellNum (HSite 1))

theorem rp_isHermitian : (rp R)ᴴ = rp R := two_isHermitian _ _

theorem rp_mul_rp : rp R * rp R = rp R :=
  two_mul_two (ph_unit R false) (ph_unit R true) (ph_orth R (by decide))

theorem GK_isHermitian : (GK m R).IsHermitian := by
  rw [Matrix.IsHermitian, GK, tens_conjTranspose, rp_isHermitian]

theorem GK_mul_GK : GK m R * GK m R = GK m R := by
  rw [GK, tens_mul, rp_mul_rp]

theorem HK_isHermitian : (HK m R).IsHermitian := sumLift_conjTranspose (rh_isHermitian R)

theorem NK_isHermitian : (NK m).IsHermitian := by
  refine sumLift_conjTranspose ?_
  rw [cellNum_eq]
  exact numOp_isHermitian

theorem HK_gap : R.g₀ • (1 - GK m R) ≤ HK m R := by
  have h1 := one_sub_tens_le (m := m) (rp_isHermitian R) (rp_mul_rp R)
  have h2 : R.g₀ • sumLift m (1 - rp R) ≤ HK m R := by
    rw [← sub_nonneg, HK, sumLift, sumLift, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun a _ => ?_
    rw [← lift_real_smul, ← lift_sub]
    exact lift_nonneg a (sub_nonneg.2 (rh_gap R))
  exact (smul_le_smul_of_nonneg_left h1 R.g₀_pos.le).trans h2

theorem HK_Ph (η : Conf m) : HK m R *ᵥ Ph R η = 0 := by
  rw [HK, Ph, sumLift_mulVec]
  refine Finset.sum_eq_zero fun a _ => ?_
  exact pv_eq_zero _ a (by rw [Function.update_self, rh_mulVec])

theorem NK_Ph (η : Conf m) : NK m *ᵥ Ph R η = ((∑ a, kn (η a) : ℕ) : ℂ) • Ph R η := by
  rw [NK, Ph, sumLift_mulVec, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ph_num, pv_update_smul, Function.update_eq_self]

/-- The matrix with the product states as columns. -/
def JK : Matrix (KIdx m) (Conf m) ℂ := fun s η => Ph R η s

theorem JK_mul : JK m R * (JK m R)ᴴ = GK m R := by
  ext s t
  rw [Matrix.mul_apply, GK, tens]
  have h1 : ∀ a : ZMod m, rp R (s a) (t a) =
      ∑ b : Bool, ph R b (s a) * star (ph R b (t a)) := by
    intro a
    rw [Fintype.sum_bool, rp, Matrix.add_apply, add_comm]
    rfl
  rw [Finset.prod_congr rfl fun a _ => h1 a, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.prod_mul_distrib, Matrix.conjTranspose_apply, ← star_prod]
  rfl

theorem JK_mul' : (JK m R)ᴴ * JK m R = 1 := by
  ext ξ η
  rw [Matrix.one_apply, ← Ph_dot R]
  rfl

theorem JK_mulVec_single (η : Conf m) : JK m R *ᵥ Pi.single η 1 = Ph R η := by
  rw [Matrix.mulVec_single_one]
  rfl

theorem GK_Ph (η : Conf m) : GK m R *ᵥ Ph R η = Ph R η := by
  rw [← JK_mulVec_single, Matrix.mulVec_mulVec, ← JK_mul, Matrix.mul_assoc, JK_mul',
    Matrix.mul_one]

/-- A matrix that annihilates all product states annihilates the projection. -/
theorem mul_GK_of {A : Matrix (KIdx m) (KIdx m) ℂ} (h : ∀ η, A *ᵥ Ph R η = 0) :
    A * GK m R = 0 := by
  have h1 : A * JK m R = 0 := by
    ext s η
    exact congrFun (h η) s
  rw [← JK_mul, ← Matrix.mul_assoc, h1, Matrix.zero_mul]

theorem HK_mul_GK : HK m R * GK m R = 0 := mul_GK_of m R (HK_Ph m R)

theorem hopT_isHermitian : (hopT m).IsHermitian := by
  rw [Matrix.IsHermitian, hopT, Matrix.conjTranspose_neg, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (ann j)ᴴ = cre j := rfl
  have h2 : (cre j)ᴴ = ann j := by rw [← h1, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Bf_conjTranspose, Bf_conjTranspose, Bf_conjTranspose, Bf_conjTranspose, h1, h2, add_comm]

theorem Ph_dot_hop (hm : 2 ≤ m) (ξ η : Conf m) : star (Ph R ξ) ⬝ᵥ (hopT m *ᵥ Ph R η) = 0 := by
  rw [hopT_Ph R hm, dotProduct_neg, dotProduct_sum, neg_eq_zero]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [dotProduct_smul, Vx, dotProduct_sum]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
  rw [dotProduct_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [dotProduct_smul, Ph, Ex, star_pv_dotProduct]
  refine smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (a + 1)) ?_)
  rw [Function.update_self]
  exact dot_even_odd (ph_even R _) (lx_ph_odd R j _ _)

theorem GK_hop_GK (hm : 2 ≤ m) : GK m R * hopT m * GK m R = 0 := by
  refine mul_GK_of m R fun η => ?_
  have h1 : (JK m R)ᴴ *ᵥ (hopT m *ᵥ Ph R η) = 0 := by
    ext ξ
    exact Ph_dot_hop m R hm ξ η
  rw [← Matrix.mulVec_mulVec, ← JK_mul, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]

theorem NK_comm_GK : NK m * GK m R = GK m R * NK m := by
  have h1 : (1 - GK m R) * NK m * GK m R = 0 := by
    refine mul_GK_of m R fun η => ?_
    rw [← Matrix.mulVec_mulVec, NK_Ph, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec,
      GK_Ph, sub_self, smul_zero]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, sub_eq_zero] at h1
  have h2 := congrArg Matrix.conjTranspose h1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (NK_isHermitian m).eq, (GK_isHermitian m R).eq, ← Matrix.mul_assoc] at h2
  exact h1.trans h2.symm

theorem conjHom_injective {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]
    (V : Matrix k n ℂ) (hV : IsUni V) {X : Matrix k k ℂ} (h : conjHom V hV X = 0) : X = 0 := by
  rw [conjHom_apply] at h
  have h1 : V * (Vᴴ * X * V) * Vᴴ = X := by
    simp only [← Matrix.mul_assoc]
    rw [hV.right, Matrix.one_mul, Matrix.mul_assoc, hV.right, Matrix.mul_one]
  rw [← h1, h, Matrix.mul_zero, Matrix.zero_mul]

theorem NK_comm_hop : NK m * hopT m = hopT m * NK m := by
  obtain ⟨V, hV, hVa⟩ := exists_cellUnitary m
  rw [← sub_eq_zero]
  refine conjHom_injective V hV ?_
  have hhop : conjHom V hV (hopT m) =
      cellMatrix (hubbard m 1 0 0) - cellMatrix (hubbard m 0 0 0) := by
    rw [← conjHom_ham hV hVa, ← conjHom_ham hV hVa, ← map_sub]
    congr 1
    module
  rw [map_sub, map_mul, map_mul, hhop, NK, conjHom_num hV hVa, Matrix.mul_sub, Matrix.sub_mul,
    cellMatrix_comm, cellMatrix_comm, sub_self]

theorem NK_comm_HK : NK m * HK m R = HK m R * NK m := sumLift_comm (rh_comm_num R).symm

/-! ### The inverse of `H₀` on the states after one hop -/

/-- `∫₀^∞ e^{-τ H₀} T G dτ`. -/
noncomputable def YK : Matrix (KIdx m) (KIdx m) ℂ :=
  ∫ τ in Set.Ioi (0 : ℝ), ht (HK m R) τ * (hopT m * GK m R)

variable {m}

theorem YK_bound (hm : 2 ≤ m) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖ht (HK m R) τ * (hopT m * GK m R)‖ ≤
      ‖hopT m * GK m R‖ * Real.exp (-(R.g₀ * τ)) := by
  have hQh : (1 - GK m R).IsHermitian := Matrix.isHermitian_one.sub (GK_isHermitian m R)
  have hQ2 : (1 - GK m R) * (1 - GK m R) = 1 - GK m R := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, GK_mul_GK]
    abel
  have hGH : GK m R * HK m R = 0 := by
    have h := congrArg Matrix.conjTranspose (HK_mul_GK m R)
    rwa [Matrix.conjTranspose_mul, (HK_isHermitian m R).eq, (GK_isHermitian m R).eq,
      Matrix.conjTranspose_zero] at h
  have hcomm : Commute (1 - GK m R) (HK m R) := by
    change (1 - GK m R) * HK m R = HK m R * (1 - GK m R)
    rw [Matrix.sub_mul, Matrix.mul_sub, hGH, HK_mul_GK, Matrix.one_mul, Matrix.mul_one]
  have hc : R.g₀ • (1 - GK m R) ≤ HK m R * (1 - GK m R) := by
    rw [Matrix.mul_sub, HK_mul_GK, sub_zero, Matrix.mul_one]
    exact HK_gap m R
  have h1 := norm_ht_mul_le (HK_isHermitian m R) hQh hQ2 hcomm hc hτ
  have h2 : ht (HK m R) τ * (hopT m * GK m R) =
      ht (HK m R) τ * (1 - GK m R) * (hopT m * GK m R) := by
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc (GK m R),
      GK_hop_GK m R hm, sub_zero]
  rw [h2, mul_comm]
  refine (norm_mul_le _ _).trans ?_
  gcongr

theorem YK_integrable (hm : 2 ≤ m) :
    IntegrableOn (fun τ => ht (HK m R) τ * (hopT m * GK m R)) (Set.Ioi 0) :=
  integrableOn_of_exp_bound ((continuous_ht _).mul continuous_const) R.g₀_pos
    fun _ hτ => YK_bound R hm hτ.le

theorem HK_mul_YK (hm : 2 ≤ m) : HK m R * YK m R = hopT m * GK m R := by
  let L := ContinuousLinearMap.mul ℂ (Matrix (KIdx m) (KIdx m) ℂ) (HK m R)
  have h1 : HK m R * YK m R =
      ∫ τ in Set.Ioi (0 : ℝ), HK m R * (ht (HK m R) τ * (hopT m * GK m R)) :=
    (L.integral_comp_comm (YK_integrable R hm)).symm
  have hint : IntegrableOn (fun τ => HK m R * (ht (HK m R) τ * (hopT m * GK m R)))
      (Set.Ioi 0) := L.integrable_comp (YK_integrable R hm)
  have hder : ∀ τ ∈ Set.Ici (0 : ℝ), HasDerivAt
      (fun τ => -(ht (HK m R) τ * (hopT m * GK m R)))
      (HK m R * (ht (HK m R) τ * (hopT m * GK m R))) τ := by
    intro τ _
    have h2 := ((hasDerivAt_ht (HK m R) τ).mul_const (hopT m * GK m R)).neg
    rw [neg_mul, neg_neg, mul_assoc] at h2
    exact h2
  have hlim : Filter.Tendsto (fun τ => -(ht (HK m R) τ * (hopT m * GK m R))) Filter.atTop
      (nhds 0) := by
    refine squeeze_zero_norm' (a := fun τ => ‖hopT m * GK m R‖ * Real.exp (-(R.g₀ * τ))) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 0] with τ hτ
      rw [norm_neg]
      exact YK_bound R hm hτ
    · have h3 : Filter.Tendsto (fun τ : ℝ => Real.exp (-(R.g₀ * τ))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Filter.tendsto_id.const_mul_atTop R.g₀_pos)
      simpa using h3.const_mul ‖hopT m * GK m R‖
  rw [h1, integral_Ioi_of_hasDerivAt_of_tendsto' hder hint hlim, ht_zero, Matrix.one_mul,
    zero_sub, neg_neg]

theorem NK_comm_YK (hm : 2 ≤ m) : NK m * YK m R = YK m R * NK m := by
  let L := ContinuousLinearMap.mul ℂ (Matrix (KIdx m) (KIdx m) ℂ) (NK m)
  let L' := (ContinuousLinearMap.mul ℂ (Matrix (KIdx m) (KIdx m) ℂ)).flip (NK m)
  have h1 : NK m * YK m R =
      ∫ τ in Set.Ioi (0 : ℝ), NK m * (ht (HK m R) τ * (hopT m * GK m R)) :=
    (L.integral_comp_comm (YK_integrable R hm)).symm
  have h2 : YK m R * NK m =
      ∫ τ in Set.Ioi (0 : ℝ), ht (HK m R) τ * (hopT m * GK m R) * NK m :=
    (L'.integral_comp_comm (YK_integrable R hm)).symm
  rw [h1, h2]
  congr 1
  funext τ
  have h3 : NK m * ht (HK m R) τ = ht (HK m R) τ * NK m := ht_commute (NK_comm_HK m R) τ
  rw [← Matrix.mul_assoc, h3, Matrix.mul_assoc, ← Matrix.mul_assoc (NK m), NK_comm_hop,
    Matrix.mul_assoc, NK_comm_GK]
  simp only [Matrix.mul_assoc]

end Cell

end CellRing

end MeissnerFlux
