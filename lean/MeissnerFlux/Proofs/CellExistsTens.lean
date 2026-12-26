-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.CellHerm

/-!
# Tensor products of matrices over a finite index set

`tens X` is the tensor product of the matrices `X a`, as a matrix on the functions `I → n`, and
`pv v` is the product of the vectors `v a`. With strings of parities one gets from a family of odd
operators with the canonical anticommutation relations such a family for all factors.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix

namespace CellRing

section Tens

variable {I n : Type*} [Fintype I] [DecidableEq I]

/-- The tensor product of matrices. -/
def tens (X : I → Matrix n n ℂ) : Matrix (I → n) (I → n) ℂ := fun s t => ∏ a, X a (s a) (t a)

/-- The product of vectors. -/
def pv (v : I → n → ℂ) : (I → n) → ℂ := fun s => ∏ a, v a (s a)

theorem tens_conjTranspose (X : I → Matrix n n ℂ) : (tens X)ᴴ = tens fun a => (X a)ᴴ := by
  ext s t
  simp [tens, Matrix.conjTranspose_apply]

theorem tens_update_add (X : I → Matrix n n ℂ) (a : I) (Y Z : Matrix n n ℂ) :
    tens (Function.update X a (Y + Z)) =
      tens (Function.update X a Y) + tens (Function.update X a Z) := by
  ext s t
  simp only [tens, Matrix.add_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have key : ∀ W : Matrix n n ℂ, ∏ b ∈ Finset.univ.erase a, Function.update X a W b (s b) (t b) =
      ∏ b ∈ Finset.univ.erase a, X b (s b) (t b) := fun W =>
    Finset.prod_congr rfl fun b hb => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  rw [key, key, key, Function.update_self, Function.update_self, Function.update_self,
    Matrix.add_apply, add_mul]

theorem tens_update_smul (X : I → Matrix n n ℂ) (a : I) (z : ℂ) (Y : Matrix n n ℂ) :
    tens (Function.update X a (z • Y)) = z • tens (Function.update X a Y) := by
  ext s t
  simp only [tens, Matrix.smul_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have key : ∀ W : Matrix n n ℂ, ∏ b ∈ Finset.univ.erase a, Function.update X a W b (s b) (t b) =
      ∏ b ∈ Finset.univ.erase a, X b (s b) (t b) := fun W =>
    Finset.prod_congr rfl fun b hb => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  rw [key, key, Function.update_self, Function.update_self, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_assoc]

theorem pv_update_smul (v : I → n → ℂ) (a : I) (z : ℂ) (w : n → ℂ) :
    pv (Function.update v a (z • w)) = z • pv (Function.update v a w) := by
  ext s
  simp only [pv, Pi.smul_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have key : ∀ w : n → ℂ, ∏ b ∈ Finset.univ.erase a, Function.update v a w b (s b) =
      ∏ b ∈ Finset.univ.erase a, v b (s b) := fun w =>
    Finset.prod_congr rfl fun b hb => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  rw [key, key, Function.update_self, Function.update_self, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_assoc]

theorem pv_eq_zero (v : I → n → ℂ) (a : I) (h : v a = 0) : pv v = 0 := by
  ext s
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [h]; rfl)

variable [Fintype n]

theorem tens_mul (X Y : I → Matrix n n ℂ) : tens X * tens Y = tens fun a => X a * Y a := by
  ext s t
  simp only [tens, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.prod_mul_distrib.symm

theorem tens_mulVec (X : I → Matrix n n ℂ) (v : I → n → ℂ) :
    tens X *ᵥ pv v = pv fun a => X a *ᵥ v a := by
  ext s
  simp only [tens, pv, Matrix.mulVec, dotProduct]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.prod_mul_distrib.symm

theorem star_pv_dotProduct (v w : I → n → ℂ) :
    star (pv v) ⬝ᵥ pv w = ∏ a, star (v a) ⬝ᵥ w a := by
  simp only [pv, dotProduct, Pi.star_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [star_prod, Finset.prod_mul_distrib]

variable [DecidableEq n]

theorem tens_one : tens (fun _ : I => (1 : Matrix n n ℂ)) = 1 := by
  ext s t
  simp only [tens, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst
    simp
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 hst
    rw [ite_eq_right hst]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)

/-- The operator `X` in the factor `a`. -/
def lift (a : I) (X : Matrix n n ℂ) : Matrix (I → n) (I → n) ℂ :=
  tens (Function.update (fun _ => 1) a X)

theorem lift_mul (a : I) (X Y : Matrix n n ℂ) :
    lift a (X * Y) = lift a X * lift a Y := by
  rw [lift, lift, lift, tens_mul]
  congr 1
  funext b
  by_cases hb : b = a
  · subst hb
    simp
  · simp [Function.update_of_ne hb]

theorem lift_one (a : I) : lift a (1 : Matrix n n ℂ) = 1 := by
  rw [lift, Function.update_eq_self_iff.2 rfl, tens_one]

theorem lift_conjTranspose (a : I) (X : Matrix n n ℂ) : (lift a X)ᴴ = lift a Xᴴ := by
  rw [lift, lift, tens_conjTranspose]
  congr 1
  funext b
  by_cases hb : b = a
  · subst hb
    simp
  · simp [Function.update_of_ne hb]

/-- `lift a` as a homomorphism. -/
def liftHom (a : I) : Matrix n n ℂ →ₐ[ℂ] Matrix (I → n) (I → n) ℂ :=
  AlgHom.ofLinearMap
    { toFun := lift a
      map_add' := fun X Y => tens_update_add _ a X Y
      map_smul' := fun z X => tens_update_smul _ a z X }
    (lift_one a) (lift_mul a)

theorem liftHom_apply (a : I) (X : Matrix n n ℂ) : liftHom a X = lift a X := rfl

theorem lift_add (a : I) (X Y : Matrix n n ℂ) : lift a (X + Y) = lift a X + lift a Y :=
  map_add (liftHom a) X Y

theorem lift_sub (a : I) (X Y : Matrix n n ℂ) : lift a (X - Y) = lift a X - lift a Y :=
  map_sub (liftHom a) X Y

theorem lift_smul (a : I) (z : ℂ) (X : Matrix n n ℂ) : lift a (z • X) = z • lift a X :=
  map_smul (liftHom a) z X

theorem lift_zero (a : I) : lift a (0 : Matrix n n ℂ) = 0 := map_zero (liftHom a)

theorem lift_sum {κ : Type*} (s : Finset κ) (a : I) (X : κ → Matrix n n ℂ) :
    lift a (∑ i ∈ s, X i) = ∑ i ∈ s, lift a (X i) := map_sum (liftHom a) X s

theorem lift_commute {a b : I} (hab : a ≠ b) (X Y : Matrix n n ℂ) :
    lift a X * lift b Y = lift b Y * lift a X := by
  rw [lift, lift, tens_mul, tens_mul]
  congr 1
  funext c
  by_cases hca : c = a
  · subst hca
    simp [Function.update_of_ne hab]
  · simp [Function.update_of_ne hca]

theorem lift_mulVec (a : I) (X : Matrix n n ℂ) (v : I → n → ℂ) :
    lift a X *ᵥ pv v = pv (Function.update v a (X *ᵥ v a)) := by
  rw [lift, tens_mulVec]
  congr 1
  funext b
  by_cases hb : b = a
  · subst hb
    simp
  · simp [Function.update_of_ne hb]

end Tens

/-! ### Strings of parities -/

section Strings

variable {I n J : Type*} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
variable (r : I → ℕ) (p : Matrix n n ℂ)

/-- The product of the parities of all factors before `a`. -/
def str (a : I) : Matrix (I → n) (I → n) ℂ := tens fun b => if r b < r a then p else 1

variable {r p}

theorem str_mul_str (hp : p * p = 1) (a : I) : str r p a * str r p a = 1 := by
  rw [str, tens_mul, ← tens_one]
  congr 1
  funext b
  split_ifs
  · exact hp
  · exact Matrix.mul_one 1

theorem str_conjTranspose (hp : pᴴ = p) (a : I) : (str r p a)ᴴ = str r p a := by
  rw [str, tens_conjTranspose]
  congr 1
  funext b
  split_ifs
  · exact hp
  · exact Matrix.conjTranspose_one

theorem str_comm (a b : I) : str r p a * str r p b = str r p b * str r p a := by
  rw [str, str, tens_mul, tens_mul]
  congr 1
  funext c
  split_ifs <;> simp

/-- The string of `a` commutes with the operators in the factor `b` if `b` is not before `a`. -/
theorem str_lift_of_le {a b : I} (hab : r a ≤ r b) (X : Matrix n n ℂ) :
    str r p a * lift b X = lift b X * str r p a := by
  rw [str, lift, tens_mul, tens_mul]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp [hab.not_gt]
  · simp [Function.update_of_ne hc]

/-- The string of `a` anticommutes with the odd operators in the factors before `a`. -/
theorem str_lift_of_lt {a b : I} (hab : r b < r a) {X : Matrix n n ℂ} (hX : p * X = -(X * p)) :
    str r p a * lift b X = -(lift b X * str r p a) := by
  have hneg : -(lift b X * str r p a) = lift b (-X) * str r p a := by
    rw [← Matrix.neg_mul]
    congr 1
    rw [← liftHom_apply, ← liftHom_apply, map_neg]
  rw [hneg, str, lift, lift, tens_mul, tens_mul]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp [hab, hX]
  · simp [Function.update_of_ne hc]

variable (r p)

/-- The operator `x` in the factor `a` with its string. -/
def fer (a : I) (x : Matrix n n ℂ) : Matrix (I → n) (I → n) ℂ := str r p a * lift a x

variable {r p}

theorem fer_conjTranspose (hp : pᴴ = p) (a : I) (x : Matrix n n ℂ) :
    (fer r p a x)ᴴ = fer r p a xᴴ := by
  rw [fer, fer, Matrix.conjTranspose_mul, lift_conjTranspose, str_conjTranspose hp,
    str_lift_of_le le_rfl]

theorem fer_mul_fer (hp : p * p = 1) (a : I) (x y : Matrix n n ℂ) :
    fer r p a x * fer r p a y = lift a (x * y) := by
  rw [fer, fer, str_lift_of_le le_rfl y, Matrix.mul_assoc, ← Matrix.mul_assoc (lift a x),
    ← lift_mul, ← Matrix.mul_assoc, str_lift_of_le le_rfl, Matrix.mul_assoc, str_mul_str hp,
    Matrix.mul_one]

private lemma fer_anti_aux {a b : I} (hab : r a < r b) {x y : Matrix n n ℂ}
    (hx : p * x = -(x * p)) : fer r p a x * fer r p b y = -(fer r p b y * fer r p a x) := by
  have hne : a ≠ b := fun h => by simp [h] at hab
  calc fer r p a x * fer r p b y
      = str r p a * (lift a x * str r p b) * lift b y := by simp only [fer, Matrix.mul_assoc]
    _ = -(str r p a * str r p b * (lift a x * lift b y)) := by
        rw [← neg_eq_iff_eq_neg.2 (str_lift_of_lt hab hx)]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(str r p b * (str r p a * lift b y) * lift a x) := by
        rw [str_comm, lift_commute hne]
        simp only [Matrix.mul_assoc]
    _ = -(fer r p b y * fer r p a x) := by
        rw [str_lift_of_le hab.le]
        simp only [fer, Matrix.mul_assoc]

/-- Odd operators in different factors anticommute. -/
theorem fer_anti (hr : Function.Injective r) {a b : I} (hab : a ≠ b) {x y : Matrix n n ℂ}
    (hx : p * x = -(x * p)) (hy : p * y = -(y * p)) :
    fer r p a x * fer r p b y = -(fer r p b y * fer r p a x) := by
  rcases lt_or_gt_of_ne (fun h => hab (hr h)) with h | h
  · exact fer_anti_aux h hx
  · rw [fer_anti_aux h hy, neg_neg]

/-- The canonical anticommutation relations for all factors. -/
theorem isCar_fer [DecidableEq J] (hr : Function.Injective r) (hp : p * p = 1) (hp' : pᴴ = p)
    {x : J → Matrix n n ℂ} (hx : IsCar x) (hodd : ∀ j, p * x j = -(x j * p)) :
    IsCar fun k : I × J => fer r p k.1 (x k.2) := by
  have hodd' : ∀ j, p * (x j)ᴴ = -((x j)ᴴ * p) := fun j => by
    have key := congrArg Matrix.conjTranspose (hodd j)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hp'] at key
    rw [key, neg_neg]
  constructor
  · rintro ⟨a, i⟩ ⟨b, j⟩
    by_cases hab : a = b
    · subst hab
      simp only
      rw [fer_mul_fer hp, fer_mul_fer hp, ← lift_add, hx.anti, lift_zero]
    · simp only
      rw [fer_anti hr hab (hodd i) (hodd j), neg_add_cancel]
  · rintro ⟨a, i⟩ ⟨b, j⟩
    simp only [fer_conjTranspose hp']
    by_cases hab : a = b
    · subst hab
      rw [fer_mul_fer hp, fer_mul_fer hp, ← lift_add, hx.mixed]
      by_cases hij : i = j
      · subst hij
        simp [lift_one]
      · simp [hij, lift_zero]
    · rw [fer_anti hr hab (hodd i) (hodd' j), neg_add_cancel, ite_eq_right]
      exact fun h => hab (congrArg Prod.fst h)

/-- The action on a product of even vectors. -/
theorem fer_mulVec (a : I) (x : Matrix n n ℂ) (v : I → n → ℂ)
    (hv : ∀ b, r b < r a → p *ᵥ v b = v b) :
    fer r p a x *ᵥ pv v = pv (Function.update v a (x *ᵥ v a)) := by
  rw [fer, ← Matrix.mulVec_mulVec, lift_mulVec, str, tens_mulVec]
  congr 1
  funext b
  by_cases hb : b = a
  · subst hb
    simp
  · rw [Function.update_of_ne hb]
    split_ifs with h
    · exact hv b h
    · exact Matrix.one_mulVec _

/-- The action on a product with one odd vector, at the place `c`. -/
theorem fer_mulVec_odd {a c : I} (hac : a ≠ c) (x : Matrix n n ℂ) (v : I → n → ℂ)
    (hv : ∀ b, b ≠ c → p *ᵥ v b = v b) (hc : p *ᵥ v c = -v c) :
    fer r p a x *ᵥ pv v =
      (if r c < r a then (-1 : ℂ) else 1) • pv (Function.update v a (x *ᵥ v a)) := by
  rw [fer, ← Matrix.mulVec_mulVec, lift_mulVec, str, tens_mulVec]
  have hfun : (fun b => (if r b < r a then p else 1) *ᵥ
      Function.update v a (x *ᵥ v a) b) = Function.update (Function.update v a (x *ᵥ v a)) c
        ((if r c < r a then (-1 : ℂ) else 1) • v c) := by
    funext b
    by_cases hbc : b = c
    · subst hbc
      rw [Function.update_self, Function.update_of_ne (Ne.symm hac)]
      split_ifs
      · rw [hc, neg_one_smul]
      · rw [Matrix.one_mulVec, one_smul]
    · rw [Function.update_of_ne hbc]
      by_cases hba : b = a
      · subst hba
        simp
      · rw [Function.update_of_ne hba]
        split_ifs
        · exact hv b hbc
        · exact Matrix.one_mulVec _
  rw [hfun, pv_update_smul]
  congr 2
  funext b
  by_cases hbc : b = c
  · subst hbc
    rw [Function.update_self, Function.update_of_ne (Ne.symm hac)]
  · rw [Function.update_of_ne hbc]

end Strings

end CellRing

end MeissnerFlux
