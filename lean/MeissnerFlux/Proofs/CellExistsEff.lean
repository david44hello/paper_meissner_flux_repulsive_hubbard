-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.CellExistsRing
public import MeissnerFlux.Proofs.CellExistsSpin

/-!
# The hopping between product states

The matrix elements of `T e^{-τ H₀} T` between the products of the ground states of the rings.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace CellRing

section Exp

variable {m : ℕ} [NeZero m]

theorem ht_lift (a : ZMod m) (X : Op RMode) (τ : ℝ) : ht (lift a X) τ = lift a (ht X τ) := by
  have hcont : Continuous (liftHom (I := ZMod m) (n := Finset RMode) a) :=
    (liftHom (I := ZMod m) (n := Finset RMode) a).toLinearMap.continuous_of_finiteDimensional
  let _ : NormedAlgebra ℚ (Op RMode) := NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (Matrix (KIdx m) (KIdx m) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h := NormedSpace.map_exp (liftHom (I := ZMod m) (n := Finset RMode) a) hcont
    ((-τ : ℂ) • X)
  rw [map_smul] at h
  exact h.symm

/-- For a sum over the rings the operator `e^{-τH}` is a product. -/
theorem ht_sumLift (X : Op RMode) (τ : ℝ) : ht (sumLift m X) τ = tens fun _ => ht X τ := by
  have key : ∀ s : Finset (ZMod m), ht (∑ a ∈ s, lift a X) τ =
      tens fun a => if a ∈ s then ht X τ else 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ht, NormedSpace.exp_zero, tens_one]
    | insert a s ha ih =>
      have hcomm : Commute (lift a X) (∑ b ∈ s, lift b X) := by
        refine Commute.sum_right _ _ _ fun b hb => ?_
        have hab : a ≠ b := fun h => ha (by rw [h]; exact hb)
        exact lift_commute hab X X
      have hadd : ht (lift a X + ∑ b ∈ s, lift b X) τ =
          ht (lift a X) τ * ht (∑ b ∈ s, lift b X) τ := by
        unfold ht
        rw [smul_add]
        exact Matrix.exp_add_of_commute _ _ ((hcomm.smul_left _).smul_right _)
      rw [Finset.sum_insert ha, hadd, ih, ht_lift, lift, tens_mul]
      congr 1
      funext b
      by_cases hb : b = a
      · subst hb
        simp [ha]
      · simp [hb]
  have h := key Finset.univ
  simpa [sumLift] using h

theorem ht_pv (X : Op RMode) (τ : ℝ) (v : ZMod m → Finset RMode → ℂ) :
    ht (sumLift m X) τ *ᵥ pv v = pv fun a => ht X τ *ᵥ v a := by
  rw [ht_sumLift, tens_mulVec]

end Exp

section Parity

theorem dot_odd_even {M : Type*} [Fintype M] [LinearOrder M] {x y : Finset M → ℂ}
    (hx : parity M *ᵥ x = -x) (hy : parity M *ᵥ y = y) : star x ⬝ᵥ y = 0 := by
  have h1 : star x ⬝ᵥ (parity M *ᵥ y) = -(star x ⬝ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← parity_isHermitian, ← Matrix.star_mulVec, hx, star_neg,
      neg_dotProduct]
  rw [hy] at h1
  exact self_eq_neg.1 h1

theorem dot_even_odd {M : Type*} [Fintype M] [LinearOrder M] {x y : Finset M → ℂ}
    (hx : parity M *ᵥ x = x) (hy : parity M *ᵥ y = -y) : star x ⬝ᵥ y = 0 := by
  rw [star_dot_comm, dot_odd_even hy hx, star_zero]

end Parity

section Eff

variable {m : ℕ} [NeZero m] {ν : ℝ} (R : RingData ν)

theorem parity_ht (τ : ℝ) : parity RMode * ht (rh R) τ = ht (rh R) τ * parity RMode :=
  (ht_commute (parity_comm_of_num (rh_comm_num R)) τ)

/-- The products of the ground states of the rings. -/
def Ph (η : Conf m) : KIdx m → ℂ := pv fun a => ph R (η a)

theorem Ph_dot (ξ η : Conf m) : star (Ph R ξ) ⬝ᵥ Ph R η = if ξ = η then 1 else 0 := by
  rw [Ph, Ph, star_pv_dotProduct]
  simp only [ph_dot]
  by_cases h : ξ = η
  · subst h
    simp
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)

/-- The product state after one hop on the bond `(a, a + 1)`. -/
noncomputable def Ex (a : ZMod m) (j : RMode) (b : Bool) (η : Conf m) : KIdx m → ℂ :=
  pv (Function.update (Function.update (fun c => ph R (η c)) a (lx j b *ᵥ ph R (η a))) (a + 1)
    (lx j (!b) *ᵥ ph R (η (a + 1))))

/-- The sign from the strings of parities. -/
noncomputable def sg (a : ZMod m) : ℂ := if a.val < (a + 1).val then 1 else -1

theorem sg_sq (a : ZMod m) : sg a * sg a = 1 := by
  unfold sg
  split_ifs <;> simp

theorem star_sg (a : ZMod m) : star (sg a) = sg a := by
  unfold sg
  split_ifs <;> simp

/-- The states after one hop on the bond `(a, a + 1)`, summed over the modes. -/
noncomputable def Vx (a : ZMod m) (η : Conf m) : KIdx m → ℂ :=
  ∑ j : RMode, ∑ b : Bool, (if b then 1 else -1 : ℂ) • Ex R a j b η

theorem ne_add_one (hm : 2 ≤ m) (a : ZMod m) : a ≠ a + 1 := by
  have : Fact (1 < m) := ⟨hm⟩
  exact fun h => one_ne_zero (left_eq_add.1 h)

theorem hopT_Ph (hm : 2 ≤ m) (η : Conf m) :
    hopT m *ᵥ Ph R η = -∑ a : ZMod m, sg a • Vx R a η := by
  have hterm : ∀ (a : ZMod m) (j : RMode),
      (Bf a (cre j) * Bf (a + 1) (ann j) + Bf (a + 1) (cre j) * Bf a (ann j)) *ᵥ Ph R η =
        sg a • ∑ b : Bool, (if b then 1 else -1 : ℂ) • Ex R a j b η := by
    intro a j
    have hne := ne_add_one hm a
    have hval : a.val ≠ (a + 1).val := fun h => hne (ZMod.val_injective m h)
    have heven : ∀ b : ZMod m, parity RMode *ᵥ ph R (η b) = ph R (η b) := fun b => ph_even R _
    have h1 : (Bf a (cre j) * Bf (a + 1) (ann j)) *ᵥ Ph R η = sg a • Ex R a j true η := by
      rw [← Matrix.mulVec_mulVec, Ph, Bf, fer_mulVec _ _ _ fun b _ => heven b,
        fer_mulVec_odd hne]
      · have hs : (if (a + 1).val < a.val then (-1 : ℂ) else 1) = sg a := by
          unfold sg
          rcases lt_or_gt_of_ne hval with h | h
          · rw [ite_eq_right h.not_gt, ite_eq_left h]
          · rw [ite_eq_left h, ite_eq_right h.not_gt]
        rw [hs, Function.update_of_ne hne, Function.update_comm (Ne.symm hne)]
        rfl
      · intro b hb
        rw [Function.update_of_ne hb]
        exact heven b
      · rw [Function.update_self]
        exact lx_ph_odd R j false _
    have h2 : (Bf (a + 1) (cre j) * Bf a (ann j)) *ᵥ Ph R η = (-sg a) • Ex R a j false η := by
      rw [← Matrix.mulVec_mulVec, Ph, Bf, fer_mulVec _ _ _ fun b _ => heven b,
        fer_mulVec_odd (Ne.symm hne)]
      · have hs : (if a.val < (a + 1).val then (-1 : ℂ) else 1) = -sg a := by
          unfold sg
          split_ifs <;> simp
        rw [hs, Function.update_of_ne (Ne.symm hne)]
        rfl
      · intro b hb
        rw [Function.update_of_ne hb]
        exact heven b
      · rw [Function.update_self]
        exact lx_ph_odd R j false _
    rw [Matrix.add_mulVec, h1, h2, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    module
  rw [hopT, Matrix.neg_mulVec, Matrix.sum_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.sum_mulVec, Vx, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => hterm a j

/-- The matrix element of one ring, in the form in which it appears here. -/
theorem star_lx_dot (τ : ℝ) (j k : RMode) (b c r s : Bool) :
    star (lx j b *ᵥ ph R r) ⬝ᵥ (ht (rh R) τ *ᵥ (lx k c *ᵥ ph R s)) = mx R τ j k (!b) c r s := by
  rw [Matrix.star_mulVec, lx_conjTranspose, ← Matrix.dotProduct_mulVec, mx, me,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem ht_lx_odd (τ : ℝ) (j : RMode) (b s : Bool) :
    parity RMode *ᵥ (ht (rh R) τ *ᵥ (lx j b *ᵥ ph R s)) =
      -(ht (rh R) τ *ᵥ (lx j b *ᵥ ph R s)) := by
  rw [Matrix.mulVec_mulVec, parity_ht, ← Matrix.mulVec_mulVec, lx_ph_odd, Matrix.mulVec_neg]

theorem Ex_dot (hm : 3 ≤ m) (τ : ℝ) (a b : ZMod m) (j k : RMode) (β γ : Bool) (ξ η : Conf m) :
    star (Ex R a j β ξ) ⬝ᵥ (ht (sumLift m (rh R)) τ *ᵥ Ex R b k γ η) =
      if a = b then (if ∀ c, c ≠ a → c ≠ a + 1 → ξ c = η c then 1 else 0) *
        (mx R τ j k (!β) γ (ξ a) (η a) * mx R τ j k β (!γ) (ξ (a + 1)) (η (a + 1))) else 0 := by
  have hne : ∀ c : ZMod m, c ≠ c + 1 := ne_add_one (by omega)
  rw [Ex, Ex, ht_pv, star_pv_dotProduct]
  split_ifs with hab hoff
  · -- the same bond, equal at the other places
    subst hab
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _
      (Finset.mem_erase.2 ⟨Ne.symm (hne a), Finset.mem_univ (a + 1)⟩), Finset.prod_eq_one]
    · rw [Function.update_of_ne (hne a), Function.update_of_ne (hne a), Function.update_self,
        Function.update_self, Function.update_self, Function.update_self, star_lx_dot,
        star_lx_dot, Bool.not_not]
      ring
    · intro c hc
      rw [Finset.mem_erase, Finset.mem_erase] at hc
      rw [Function.update_of_ne hc.1, Function.update_of_ne hc.1, Function.update_of_ne hc.2.1,
        Function.update_of_ne hc.2.1, heat_ph, hoff c hc.2.1 hc.1, ph_unit]
  · subst hab
    push Not at hoff
    obtain ⟨c, hca, hca', hc⟩ := hoff
    rw [zero_mul]
    refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
    rw [Function.update_of_ne hca', Function.update_of_ne hca', Function.update_of_ne hca,
      Function.update_of_ne hca, heat_ph, ph_orth R hc]
  · -- different bonds: an odd vector meets an even one
    have hodd : ∃ c, (c = a ∨ c = a + 1) ∧ c ≠ b ∧ c ≠ b + 1 := by
      by_cases h1 : a = b + 1
      · refine ⟨a + 1, Or.inr rfl, ?_, ?_⟩
        · rw [h1]
          intro h2
          have h3 : ((2 : ℕ) : ZMod m) = 0 := by
            have : b + 1 + 1 = b + 2 := by ring
            rw [this] at h2
            exact_mod_cast left_eq_add.1 h2.symm
          rw [ZMod.natCast_eq_zero_iff] at h3
          exact absurd (Nat.le_of_dvd (by norm_num) h3) (by omega)
        · intro h2
          exact hab (add_right_cancel h2)
      · exact ⟨a, Or.inl rfl, hab, h1⟩
    obtain ⟨c, hc, hcb, hcb'⟩ := hodd
    refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
    have hright : (Function.update (Function.update (fun c => ph R (η c)) b
        (lx k γ *ᵥ ph R (η b))) (b + 1) (lx k (!γ) *ᵥ ph R (η (b + 1)))) c = ph R (η c) := by
      rw [Function.update_of_ne hcb', Function.update_of_ne hcb]
    rw [hright, heat_ph]
    refine dot_odd_even ?_ (ph_even R _)
    rcases hc with rfl | rfl
    · rw [Function.update_of_ne (hne c), Function.update_self]
      exact lx_ph_odd R j β _
    · rw [Function.update_self]
      exact lx_ph_odd R j (!β) _

theorem Vx_dot (hm : 3 ≤ m) (τ : ℝ) (a b : ZMod m) (ξ η : Conf m) :
    star (Vx R a ξ) ⬝ᵥ (ht (sumLift m (rh R)) τ *ᵥ Vx R b η) =
      if a = b then (((if ξ = η then dI R (η a) (η (a + 1)) τ else 0) +
        (if η a ≠ η (a + 1) ∧ ξ = flipConf a η then uI R τ else 0) : ℝ) : ℂ) else 0 := by
  have hexp : star (Vx R a ξ) ⬝ᵥ (ht (sumLift m (rh R)) τ *ᵥ Vx R b η) =
      ∑ j : RMode, ∑ k : RMode, ∑ β : Bool, ∑ γ : Bool,
        ((if β then 1 else -1 : ℂ) * (if γ then 1 else -1)) *
          (star (Ex R a j β ξ) ⬝ᵥ (ht (sumLift m (rh R)) τ *ᵥ Ex R b k γ η)) := by
    have hstar : ∀ β : Bool, star (if β then 1 else -1 : ℂ) = if β then 1 else -1 := by
      intro β
      cases β <;> simp
    simp only [Vx, star_sum, star_smul, hstar, sum_dotProduct, smul_dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun γ _ => by ring
  rw [hexp]
  by_cases hab : a = b
  swap
  · rw [ite_eq_right hab]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun β _ =>
      Finset.sum_eq_zero fun γ _ => ?_
    rw [Ex_dot R hm, ite_eq_right hab, mul_zero]
  subst hab
  rw [ite_eq_left (rfl : a = a)]
  have hne := ne_add_one (by omega : 2 ≤ m) a
  set off : ℂ := if ∀ c, c ≠ a → c ≠ a + 1 → ξ c = η c then 1 else 0 with hoff
  have hex : ∀ j k β γ, star (Ex R a j β ξ) ⬝ᵥ (ht (sumLift m (rh R)) τ *ᵥ Ex R a k γ η) =
      off * (mx R τ j k (!β) γ (ξ a) (η a) * mx R τ j k β (!γ) (ξ (a + 1)) (η (a + 1))) :=
    fun j k β γ => by rw [Ex_dot R hm, ite_eq_left rfl]
  simp only [hex]
  have hpull : ∑ j : RMode, ∑ k : RMode, ∑ β : Bool, ∑ γ : Bool,
        ((if β then 1 else -1 : ℂ) * (if γ then 1 else -1)) *
          (off * (mx R τ j k (!β) γ (ξ a) (η a) * mx R τ j k β (!γ) (ξ (a + 1)) (η (a + 1)))) =
      off * ∑ j : RMode, ∑ k : RMode, ∑ β : Bool, ∑ γ : Bool,
        ((if β then 1 else -1 : ℂ) * (if γ then 1 else -1)) *
          (mx R τ j k (!β) γ (ξ a) (η a) * mx R τ j k β (!γ) (ξ (a + 1)) (η (a + 1))) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => by ring
  rw [hpull, local_sum]
  have hiff1 : ξ = η ↔ (∀ c, c ≠ a → c ≠ a + 1 → ξ c = η c) ∧ ξ a = η a ∧
      ξ (a + 1) = η (a + 1) := by
    constructor
    · rintro rfl
      exact ⟨fun _ _ _ => rfl, rfl, rfl⟩
    · rintro ⟨h1, h2, h3⟩
      funext c
      by_cases hc : c = a
      · rw [hc, h2]
      · by_cases hc' : c = a + 1
        · rw [hc', h3]
        · exact h1 c hc hc'
  have hiff2 : ξ = flipConf a η ↔ (∀ c, c ≠ a → c ≠ a + 1 → ξ c = η c) ∧ ξ a = η (a + 1) ∧
      ξ (a + 1) = η a := by
    constructor
    · rintro rfl
      refine ⟨fun c hc hc' => ?_, ?_, ?_⟩
      · rw [flipConf, Equiv.swap_apply_of_ne_of_ne hc hc']
      · rw [flipConf, Equiv.swap_apply_left]
      · rw [flipConf, Equiv.swap_apply_right]
    · rintro ⟨h1, h2, h3⟩
      funext c
      by_cases hc : c = a
      · rw [hc, h2, flipConf, Equiv.swap_apply_left]
      · by_cases hc' : c = a + 1
        · rw [hc', h3, flipConf, Equiv.swap_apply_right]
        · rw [h1 c hc hc', flipConf, Equiv.swap_apply_of_ne_of_ne hc hc']
  simp only [hiff1, hiff2]
  by_cases ho : ∀ c, c ≠ a → c ≠ a + 1 → ξ c = η c
  · have h1 : off = 1 := ite_eq_left ho
    rw [h1, one_mul, Complex.ofReal_add]
    simp only [eq_true ho, true_and]
  · have h1 : off = 0 := ite_eq_right ho
    rw [h1, zero_mul]
    simp only [eq_false ho, false_and, and_false, ite_false, add_zero, Complex.ofReal_zero]

/-- **The matrix elements of the second order.** -/
theorem hop_form (hm : 3 ≤ m) (τ : ℝ) (ξ η : Conf m) :
    star (hopT m *ᵥ Ph R ξ) ⬝ᵥ (ht (sumLift m (rh R)) τ *ᵥ (hopT m *ᵥ Ph R η)) =
      ((∑ a : ZMod m, ((if ξ = η then dI R (η a) (η (a + 1)) τ else 0) +
        (if η a ≠ η (a + 1) ∧ ξ = flipConf a η then uI R τ else 0)) : ℝ) : ℂ) := by
  rw [hopT_Ph R (by omega), hopT_Ph R (by omega), star_neg, Matrix.mulVec_neg, neg_dotProduct,
    dotProduct_neg, neg_neg, star_sum, sum_dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_smul, star_sg, smul_dotProduct, Matrix.mulVec_sum, dotProduct_sum, Finset.sum_eq_single a]
  · rw [Matrix.mulVec_smul, dotProduct_smul, Vx_dot R hm, ite_eq_left rfl, smul_smul, sg_sq,
      one_smul]
  · intro b _ hb
    rw [Matrix.mulVec_smul, dotProduct_smul, Vx_dot R hm, ite_eq_right (Ne.symm hb), smul_zero]
  · exact fun h => absurd (Finset.mem_univ a) h

end Eff

end CellRing

end MeissnerFlux
