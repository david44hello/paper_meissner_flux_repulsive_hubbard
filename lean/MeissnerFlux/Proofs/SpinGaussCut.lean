-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SpinGaussEnergy
public import MeissnerFlux.Proofs.Chess

/-!
# The effective spin model as a system of two equal halves

The Hamiltonian of the spin model with real numbers `h_b` on the bonds, cut by the two planes
perpendicular to `e_j`, has the form `-K(A, C; B, D)` of `SpinGaussEnergy`. This gives
`E(h^L) + E(h^R) ≤ 2 E(h)` for the lowest eigenvalues, where `h^L` and `h^R` are zero on the cut.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

namespace SpinGauss

open scoped Matrix Kronecker
open Matrix

noncomputable section

/-! ### Operators of single spins -/

section Loc

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The matrix `a` on the spin at `x`. -/
def locOp (x : V) (a : Matrix Bool Bool ℂ) : Matrix (V → Bool) (V → Bool) ℂ :=
  fun s t => if ∀ y, y ≠ x → s y = t y then a (s x) (t x) else 0

theorem locOp_neg (x : V) (a : Matrix Bool Bool ℂ) : locOp x (-a) = -locOp x a := by
  ext s t
  simp only [locOp, Matrix.neg_apply]
  split_ifs <;> simp

theorem locOp_map_star (x : V) (a : Matrix Bool Bool ℂ) :
    (locOp x a).map star = locOp x (a.map star) := by
  ext s t
  simp only [locOp, Matrix.map_apply]
  split_ifs <;> simp

theorem locOp_isHermitian (x : V) {a : Matrix Bool Bool ℂ} (ha : a.IsHermitian) :
    (locOp x a).IsHermitian := by
  ext s t
  have h1 : (∀ y, y ≠ x → t y = s y) ↔ ∀ y, y ≠ x → s y = t y :=
    forall_congr' fun y => imp_congr_right fun _ => eq_comm
  simp only [locOp, Matrix.conjTranspose_apply, h1]
  split_ifs
  · exact ha.apply _ _
  · simp

open scoped Classical in
theorem locOp_mul_apply {x y : V} (hxy : x ≠ y) (a b : Matrix Bool Bool ℂ) (s t : V → Bool) :
    (locOp x a * locOp y b) s t =
      if ∀ z, z ≠ x → z ≠ y → s z = t z then a (s x) (t x) * b (s y) (t y) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update s x (t x))]
  · have h1 : ∀ z, z ≠ x → s z = Function.update s x (t x) z := fun z hz => by
      rw [Function.update_of_ne hz]
    have h2 : (∀ z, z ≠ y → Function.update s x (t x) z = t z) ↔
        ∀ z, z ≠ x → z ≠ y → s z = t z := by
      constructor
      · intro h z hz hz'
        rw [← h z hz', Function.update_of_ne hz]
      · intro h z hz
        by_cases hzx : z = x
        · subst hzx
          simp
        · rw [Function.update_of_ne hzx]
          exact h z hzx hz
    simp only [locOp, h2]
    rw [ite_eq_left h1, Function.update_self, Function.update_of_ne hxy.symm]
    split_ifs <;> simp
  · intro u _ hu
    simp only [locOp]
    by_cases h1 : ∀ z, z ≠ x → s z = u z
    · by_cases h2 : ∀ z, z ≠ y → u z = t z
      · refine absurd (funext fun z => ?_) hu
        by_cases hz : z = x
        · subst hz
          rw [Function.update_self, h2 z hxy]
        · rw [Function.update_of_ne hz, h1 z hz]
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem locOp_comm (x y : V) (a : Matrix Bool Bool ℂ) :
    locOp x a * locOp y a = locOp y a * locOp x a := by
  classical
  by_cases hxy : x = y
  · rw [hxy]
  · ext s t
    have h1 : (∀ z, z ≠ y → z ≠ x → s z = t z) ↔ ∀ z, z ≠ x → z ≠ y → s z = t z :=
      forall_congr' fun z => ⟨fun h h1 h2 => h h2 h1, fun h h1 h2 => h h2 h1⟩
    rw [locOp_mul_apply hxy, locOp_mul_apply (Ne.symm hxy)]
    simp only [h1]
    split_ifs
    · ring
    · rfl

theorem pauliX_map : pauliX.map star = pauliX := by
  ext a b
  simp only [pauliX, Matrix.map_apply]
  split_ifs <;> simp

theorem pauliZ_map : pauliZ.map star = pauliZ := by
  ext a b
  simp only [pauliZ, Matrix.map_apply]
  split_ifs <;> simp

theorem pauliY_map : pauliY.map star = -pauliY := by
  ext a b
  simp only [pauliY, Matrix.map_apply, Matrix.neg_apply]
  split_ifs <;> simp [neg_div]

theorem pauliX_isHermitian : pauliX.IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp [pauliX]

theorem pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp [pauliZ]

theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp [pauliY, neg_div]

/-- The interaction of the spins at `x` and `y` with the number `r` in the square of the
`x`-components. -/
def bondTerm (Δ r : ℝ) (x y : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  -(locOp x pauliX * locOp y pauliX - locOp x pauliY * locOp y pauliY +
      (Δ : ℂ) • (locOp x pauliZ * locOp y pauliZ)) +
    (((r ^ 2 / 2 : ℝ) : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) -
      (r : ℂ) • (locOp x pauliX - locOp y pauliX))

theorem bondTerm_swap (Δ r : ℝ) (x y : V) : bondTerm Δ (-r) y x = bondTerm Δ r x y := by
  unfold bondTerm
  rw [locOp_comm y x, locOp_comm y x, locOp_comm y x, neg_sq]
  congr 2
  rw [Complex.ofReal_neg, neg_smul, ← smul_neg, neg_sub]

theorem isHermitian_mul_of_comm {n : Type*} [Fintype n] {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h : A * B = B * A) : (A * B).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, hA.eq, hB.eq, h]

theorem bondTerm_isHermitian (Δ r : ℝ) (x y : V) : (bondTerm Δ r x y).IsHermitian := by
  have hX := fun z : V => locOp_isHermitian z pauliX_isHermitian
  have hY := fun z : V => locOp_isHermitian z pauliY_isHermitian
  have hZ := fun z : V => locOp_isHermitian z pauliZ_isHermitian
  unfold bondTerm
  refine Matrix.IsHermitian.add (Matrix.IsHermitian.neg (Matrix.IsHermitian.add ?_ ?_))
    (Matrix.IsHermitian.sub ?_ ?_)
  · exact (isHermitian_mul_of_comm (hX x) (hX y) (locOp_comm _ _ _)).sub
      (isHermitian_mul_of_comm (hY x) (hY y) (locOp_comm _ _ _))
  · exact IsHermitian.real_smul_complex
      (isHermitian_mul_of_comm (hZ x) (hZ y) (locOp_comm _ _ _)) Δ
  · exact IsHermitian.real_smul_complex Matrix.isHermitian_one _
  · exact IsHermitian.real_smul_complex ((hX x).sub (hX y)) r

end Loc

/-! ### The two factors of the tensor product -/

section Factors

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Operators of the left factor. -/
def lf : Matrix m m ℂ →+ Matrix (m × m) (m × m) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix m m ℂ)
  map_zero' := Matrix.zero_kronecker _
  map_add' _ _ := Matrix.add_kronecker _ _ _

/-- The complex conjugates of operators of the right factor. -/
def rt : Matrix m m ℂ →+ Matrix (m × m) (m × m) ℂ where
  toFun B := (1 : Matrix m m ℂ) ⊗ₖ (B.map star)
  map_zero' := by rw [Matrix.map_zero _ (star_zero _), Matrix.kronecker_zero]
  map_add' A B := by rw [Matrix.map_add _ star_add, Matrix.kronecker_add]

theorem map_star_mul (A B : Matrix m m ℂ) : (A * B).map star = A.map star * B.map star := by
  ext i k
  simp [Matrix.mul_apply]

theorem lf_mul (A B : Matrix m m ℂ) : lf (A * B) = lf A * lf B := by
  change (A * B) ⊗ₖ (1 : Matrix m m ℂ) = (A ⊗ₖ 1) * (B ⊗ₖ 1)
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem rt_mul (A B : Matrix m m ℂ) : rt (A * B) = rt A * rt B := by
  change (1 : Matrix m m ℂ) ⊗ₖ ((A * B).map star) = (1 ⊗ₖ A.map star) * (1 ⊗ₖ B.map star)
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, map_star_mul]

theorem lf_mul_rt (A B : Matrix m m ℂ) : lf A * rt B = A ⊗ₖ B.map star := by
  change (A ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ B.map star) = _
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem rt_mul_lf (A B : Matrix m m ℂ) : rt B * lf A = lf A * rt B := by
  rw [lf_mul_rt]
  change ((1 : Matrix m m ℂ) ⊗ₖ B.map star) * (A ⊗ₖ (1 : Matrix m m ℂ)) = _
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem lf_smul (z : ℂ) (A : Matrix m m ℂ) : lf (z • A) = z • lf A :=
  Matrix.smul_kronecker _ _ _

theorem rt_smul (r : ℝ) (A : Matrix m m ℂ) : rt ((r : ℂ) • A) = (r : ℂ) • rt A := by
  change (1 : Matrix m m ℂ) ⊗ₖ (((r : ℂ) • A).map star) = (r : ℂ) • (1 ⊗ₖ A.map star)
  rw [← Matrix.kronecker_smul]
  congr 1
  ext i k
  simp

theorem lf_one : lf (1 : Matrix m m ℂ) = 1 := Matrix.one_kronecker_one

theorem rt_one : rt (1 : Matrix m m ℂ) = 1 := by
  change (1 : Matrix m m ℂ) ⊗ₖ ((1 : Matrix m m ℂ).map star) = 1
  rw [Matrix.map_one _ (star_zero _) (star_one _), Matrix.one_kronecker_one]

theorem twoHalves_eq {ι : Type*} [Fintype ι] (c : ι → ℝ) (A : Matrix m m ℂ)
    (C : ι → Matrix m m ℂ) (B : Matrix m m ℂ) (D : ι → Matrix m m ℂ) :
    twoHalves c A C B D = lf A + rt B + ∑ i, (c i : ℂ) • (lf (C i) * rt (D i)) := by
  simp only [lf_mul_rt]
  rfl

end Factors

/-! ### The Hamiltonian -/

variable {d L : ℕ} [NeZero d] [NeZero L]

/-- The Hamiltonian of the spin model with real numbers `h_b` on the bonds. -/
def spinGen (Δ ζ : ℝ) (h : Bond d L → ℝ) : SpinOp d L :=
  ∑ b : Bond d L, bondTerm Δ (h b) b.1 (bondEnd b) - (ζ : ℂ) • ∑ x : Torus d L, locOp x pauliZ

theorem spinGen_isHermitian (Δ ζ : ℝ) (h : Bond d L → ℝ) : (spinGen Δ ζ h).IsHermitian := by
  unfold spinGen
  exact (isHermitian_finset_sum _ _ fun b _ => bondTerm_isHermitian _ _ _ _).sub
    (IsHermitian.real_smul_complex (isHermitian_finset_sum _ _ fun x _ =>
      locOp_isHermitian x pauliZ_isHermitian) ζ)

theorem siteOp_eq (x : Torus d L) (a : Matrix Bool Bool ℂ) : siteOp x a = locOp x a := by
  ext s t
  unfold siteOp locOp
  split_ifs <;> rfl

theorem spinHam_add_eq (Δ ζ : ℝ) (h : Torus d L → Fin d → ℝ) :
    spinHam d L Δ ζ + ∑ x : Torus d L, ∑ j : Fin d,
        (((h x j ^ 2 / 2 : ℝ) : ℂ) • (1 : SpinOp d L) -
          (h x j : ℂ) • (spinX x - spinX (x + unitVec j))) =
      spinGen Δ ζ fun b => h b.1 b.2 := by
  unfold spinHam spinGen spinX spinY spinZ
  simp only [siteOp_eq]
  rw [Fintype.sum_prod_type]
  simp only [bondTerm, bondEnd, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

theorem spinHam_eq (Δ ζ : ℝ) : spinHam d L Δ ζ = spinGen Δ ζ (0 : Bond d L → ℝ) := by
  have h := spinHam_add_eq (d := d) (L := L) Δ ζ fun _ _ => 0
  have h0 : (fun _ => 0 : Bond d L → ℝ) = 0 := rfl
  rw [← h0, ← h]
  simp

/-! ### The halves -/

/-- The cells of the left half. -/
abbrev Half (j : Fin d) (a : ZMod L) : Type := {x : Torus d L // x ∈ leftHalf j a}

instance (j : Fin d) (a : ZMod L) : Fintype (Half j a) := Fintype.ofFinite _

variable (hL : Even L) (j : Fin d) (a : ZMod L)

open scoped Classical in
/-- The torus folded to its left half. -/
def toHalf (x : Torus d L) : Half j a :=
  if hx : x ∈ leftHalf j a then ⟨x, hx⟩ else ⟨refl j a x, (refl_mem_leftHalf_iff hL j a x).2 hx⟩

theorem toHalf_of_mem (u : Half j a) : toHalf hL j a u.1 = u := by
  unfold toHalf
  rw [dite_eq_left u.2]

theorem toHalf_refl (x : Torus d L) : toHalf hL j a (refl j a x) = toHalf hL j a x := by
  have h1 := refl_mem_leftHalf_iff hL j a x
  unfold toHalf
  by_cases hx : x ∈ leftHalf j a
  · rw [dite_eq_right (fun h => h1.1 h hx), dite_eq_left hx]
    exact Subtype.ext (refl_refl j a x)
  · rw [dite_eq_left (h1.2 hx), dite_eq_right hx]

open scoped Classical in
/-- A pair of configurations of the left half as a configuration of the torus. The second one is
reflected. -/
def glue : (Half j a → Bool) × (Half j a → Bool) ≃ (Torus d L → Bool) where
  toFun p x := if x ∈ leftHalf j a then p.1 (toHalf hL j a x) else p.2 (toHalf hL j a x)
  invFun s := (fun u => s u.1, fun u => s (refl j a u.1))
  left_inv p := by
    refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
    · simp only
      rw [ite_eq_left u.2, toHalf_of_mem]
    · simp only
      rw [ite_eq_right (fun h => (refl_mem_leftHalf_iff hL j a u.1).1 h u.2), toHalf_refl,
        toHalf_of_mem]
  right_inv s := by
    funext x
    simp only [toHalf]
    split_ifs with hx
    · rfl
    · simp only [refl_refl]

/-- Operators of the torus as operators of two copies of the left half. -/
def cutAlg : SpinOp d L ≃ₐ[ℂ] Matrix ((Half j a → Bool) × (Half j a → Bool))
    ((Half j a → Bool) × (Half j a → Bool)) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (glue hL j a).symm

theorem groundEnergy_cutAlg (M : SpinOp d L) :
    groundEnergy (cutAlg hL j a M) = groundEnergy M := by
  have h : cutAlg hL j a M = M.submatrix (glue hL j a) (glue hL j a) := rfl
  rw [h, groundEnergy_reindex]

theorem glue_left {x : Torus d L} (hx : x ∈ leftHalf j a)
    (p : (Half j a → Bool) × (Half j a → Bool)) : glue hL j a p x = p.1 (toHalf hL j a x) :=
  ite_eq_left hx

theorem glue_right {x : Torus d L} (hx : x ∉ leftHalf j a)
    (p : (Half j a → Bool) × (Half j a → Bool)) : glue hL j a p x = p.2 (toHalf hL j a x) :=
  ite_eq_right hx

theorem toHalf_left_inj {x y : Torus d L} (hx : x ∈ leftHalf j a) (hy : y ∈ leftHalf j a)
    (h : toHalf hL j a x = toHalf hL j a y) : x = y := by
  unfold toHalf at h
  rw [dite_eq_left hx, dite_eq_left hy] at h
  exact congrArg Subtype.val h

theorem toHalf_right_inj {x y : Torus d L} (hx : x ∉ leftHalf j a) (hy : y ∉ leftHalf j a)
    (h : toHalf hL j a x = toHalf hL j a y) : x = y := by
  unfold toHalf at h
  rw [dite_eq_right hx, dite_eq_right hy] at h
  have h1 := congrArg (refl j a) (congrArg Subtype.val h)
  simpa only [refl_refl] using h1

include hL in
theorem refl_notMem (u : Half j a) : refl j a u.1 ∉ leftHalf j a := fun h =>
  (refl_mem_leftHalf_iff hL j a u.1).1 h u.2

theorem cutAlg_locOp_left {x : Torus d L} (hx : x ∈ leftHalf j a) (b : Matrix Bool Bool ℂ) :
    cutAlg hL j a (locOp x b) = lf (locOp (toHalf hL j a x) b) := by
  classical
  ext ⟨s, t⟩ ⟨s', t'⟩
  change locOp x b (glue hL j a (s, t)) (glue hL j a (s', t')) =
    locOp (toHalf hL j a x) b s s' * (1 : Matrix (Half j a → Bool) (Half j a → Bool) ℂ) t t'
  have hiff : (∀ y, y ≠ x → glue hL j a (s, t) y = glue hL j a (s', t') y) ↔
      (∀ u, u ≠ toHalf hL j a x → s u = s' u) ∧ t = t' := by
    constructor
    · refine fun h => ⟨fun u hu => ?_, funext fun u => ?_⟩
      · have h1 := h u.1 fun hux => hu (by rw [← hux, toHalf_of_mem])
        rwa [glue_left hL j a u.2, glue_left hL j a u.2, toHalf_of_mem] at h1
      · have hn := refl_notMem hL j a u
        have h1 := h (refl j a u.1) fun hux => hn (hux ▸ hx)
        rwa [glue_right hL j a hn, glue_right hL j a hn, toHalf_refl, toHalf_of_mem] at h1
    · rintro ⟨h1, h2⟩ y hy
      by_cases hyP : y ∈ leftHalf j a
      · rw [glue_left hL j a hyP, glue_left hL j a hyP]
        exact h1 _ fun h => hy (toHalf_left_inj hL j a hyP hx h)
      · rw [glue_right hL j a hyP, glue_right hL j a hyP]
        exact congrFun h2 _
  simp only [locOp, hiff, glue_left hL j a hx, Matrix.one_apply]
  by_cases h1 : ∀ u, u ≠ toHalf hL j a x → s u = s' u <;> by_cases h2 : t = t' <;>
    simp only [h1, h2, and_true, and_false, ite_true, ite_false, mul_one, mul_zero]

theorem cutAlg_locOp_right {x : Torus d L} (hx : x ∉ leftHalf j a) (b : Matrix Bool Bool ℂ) :
    cutAlg hL j a (locOp x b) = rt (locOp (toHalf hL j a x) (b.map star)) := by
  classical
  ext ⟨s, t⟩ ⟨s', t'⟩
  have hb : (b.map star).map star = b := by
    ext i k
    simp
  change locOp x b (glue hL j a (s, t)) (glue hL j a (s', t')) =
    (1 : Matrix (Half j a → Bool) (Half j a → Bool) ℂ) s s' *
      ((locOp (toHalf hL j a x) (b.map star)).map star) t t'
  rw [locOp_map_star, hb]
  have hiff : (∀ y, y ≠ x → glue hL j a (s, t) y = glue hL j a (s', t') y) ↔
      s = s' ∧ (∀ u, u ≠ toHalf hL j a x → t u = t' u) := by
    constructor
    · refine fun h => ⟨funext fun u => ?_, fun u hu => ?_⟩
      · have h1 := h u.1 fun hux => hx (hux ▸ u.2)
        rwa [glue_left hL j a u.2, glue_left hL j a u.2, toHalf_of_mem] at h1
      · have hn := refl_notMem hL j a u
        have h1 := h (refl j a u.1) fun hux => hu (by rw [← hux, toHalf_refl, toHalf_of_mem])
        rwa [glue_right hL j a hn, glue_right hL j a hn, toHalf_refl, toHalf_of_mem] at h1
    · rintro ⟨h1, h2⟩ y hy
      by_cases hyP : y ∈ leftHalf j a
      · rw [glue_left hL j a hyP, glue_left hL j a hyP]
        exact congrFun h1 _
      · rw [glue_right hL j a hyP, glue_right hL j a hyP]
        exact h2 _ fun h => hy (toHalf_right_inj hL j a hyP hx h)
  simp only [locOp, hiff, glue_right hL j a hx, Matrix.one_apply]
  by_cases h1 : s = s' <;> by_cases h2 : ∀ u, u ≠ toHalf hL j a x → t u = t' u <;>
    simp only [h1, h2, true_and, false_and, ite_true, ite_false, one_mul, zero_mul]

open scoped Classical in
/-- The part of the Hamiltonian inside of the left half. -/
def inner (Δ ζ : ℝ) (h : Bond d L → ℝ) : Matrix (Half j a → Bool) (Half j a → Bool) ℂ :=
  ∑ b : Bond d L, (if b.1 ∈ leftHalf j a ∧ bondEnd b ∈ leftHalf j a then
      bondTerm Δ (h b) (toHalf hL j a b.1) (toHalf hL j a (bondEnd b)) else 0) -
    (ζ : ℂ) • ∑ x : Torus d L, if x ∈ leftHalf j a then locOp (toHalf hL j a x) pauliZ else 0

open scoped Classical in
/-- The part of the Hamiltonian inside of the right half, folded to the left half. -/
def outer (Δ ζ : ℝ) (h : Bond d L → ℝ) : Matrix (Half j a → Bool) (Half j a → Bool) ℂ :=
  ∑ b : Bond d L, (if b.1 ∉ leftHalf j a ∧ bondEnd b ∉ leftHalf j a then
      bondTerm Δ (h b) (toHalf hL j a b.1) (toHalf hL j a (bondEnd b)) else 0) -
    (ζ : ℂ) • ∑ x : Torus d L, if x ∉ leftHalf j a then locOp (toHalf hL j a x) pauliZ else 0

open scoped Classical in
/-- The numbers on the cut bonds, with the orientation from the left to the right half. -/
def cutVal (h : Bond d L → ℝ) (b : Bond d L) : ℝ :=
  if IsCut j a b then cutOrient j a b * h b else 0

open scoped Classical in
/-- The terms of the cut bonds that act on the left half only. -/
def cutSum (v : Bond d L → ℝ) : Matrix (Half j a → Bool) (Half j a → Bool) ℂ :=
  ∑ b : Bond d L, if IsCut j a b then
    ((v b ^ 2 / 2 : ℝ) : ℂ) • (1 : Matrix (Half j a → Bool) (Half j a → Bool) ℂ) -
      (v b : ℂ) • locOp (toHalf hL j a b.1) pauliX else 0

open scoped Classical in
/-- The weights of the products through the cut. -/
def cutWeight (Δ : ℝ) (i : Bond d L × Fin 3) : ℝ :=
  if IsCut j a i.1 then ![1, 1, Δ] i.2 else 0

/-- The operators of the products through the cut. -/
def cutOps (v : Bond d L → ℝ) (i : Bond d L × Fin 3) :
    Matrix (Half j a → Bool) (Half j a → Bool) ℂ :=
  ![locOp (toHalf hL j a i.1.1) pauliX - (v i.1 : ℂ) • 1, locOp (toHalf hL j a i.1.1) pauliY,
    locOp (toHalf hL j a i.1.1) pauliZ] i.2

theorem inner_isHermitian (Δ ζ : ℝ) (h : Bond d L → ℝ) :
    (inner hL j a Δ ζ h).IsHermitian := by
  classical
  unfold inner
  refine (isHermitian_finset_sum _ _ fun b _ => ?_).sub
    (IsHermitian.real_smul_complex (isHermitian_finset_sum _ _ fun x _ => ?_) ζ)
  · split_ifs
    · exact bondTerm_isHermitian _ _ _ _
    · exact Matrix.isHermitian_zero
  · split_ifs
    · exact locOp_isHermitian _ pauliZ_isHermitian
    · exact Matrix.isHermitian_zero

theorem outer_isHermitian (Δ ζ : ℝ) (h : Bond d L → ℝ) :
    (outer hL j a Δ ζ h).IsHermitian := by
  classical
  unfold outer
  refine (isHermitian_finset_sum _ _ fun b _ => ?_).sub
    (IsHermitian.real_smul_complex (isHermitian_finset_sum _ _ fun x _ => ?_) ζ)
  · split_ifs
    · exact bondTerm_isHermitian _ _ _ _
    · exact Matrix.isHermitian_zero
  · by_cases hx : x ∉ leftHalf j a
    · rw [ite_eq_left hx]
      exact locOp_isHermitian _ pauliZ_isHermitian
    · rw [ite_eq_right hx]
      exact Matrix.isHermitian_zero

theorem cutSum_isHermitian (v : Bond d L → ℝ) : (cutSum hL j a v).IsHermitian := by
  classical
  unfold cutSum
  refine isHermitian_finset_sum _ _ fun b _ => ?_
  split_ifs
  · exact (IsHermitian.real_smul_complex Matrix.isHermitian_one _).sub
      (IsHermitian.real_smul_complex (locOp_isHermitian _ pauliX_isHermitian) _)
  · exact Matrix.isHermitian_zero

theorem toHalf_cut (hL4 : 4 ≤ L) {b : Bond d L} (hb : IsCut j a b) :
    toHalf hL j a (bondEnd b) = toHalf hL j a b.1 := by
  obtain ⟨h1, h2⟩ := isCut_cases hL hL4 hb
  have h3 := refl_eq_add_unitVec hL j a b.1 (h2.imp And.right And.right)
  rw [bondEnd, h1, ← h3, toHalf_refl]

open scoped Classical in
theorem cutAlg_site (x : Torus d L) :
    cutAlg hL j a (locOp x pauliZ) =
      lf (if x ∈ leftHalf j a then locOp (toHalf hL j a x) pauliZ else 0) +
        rt (if x ∉ leftHalf j a then locOp (toHalf hL j a x) pauliZ else 0) := by
  by_cases hx : x ∈ leftHalf j a
  · rw [ite_eq_left hx, ite_eq_right (not_not.2 hx), map_zero, add_zero,
      cutAlg_locOp_left hL j a hx]
  · rw [ite_eq_right hx, ite_eq_left hx, map_zero, zero_add, cutAlg_locOp_right hL j a hx,
      pauliZ_map]

open scoped Classical in
/-- One bond as an operator of two halves. -/
theorem cutAlg_bond (hL4 : 4 ≤ L) (Δ : ℝ) (h : Bond d L → ℝ) (b : Bond d L) :
    cutAlg hL j a (bondTerm Δ (h b) b.1 (bondEnd b)) =
      lf (if b.1 ∈ leftHalf j a ∧ bondEnd b ∈ leftHalf j a then
        bondTerm Δ (h b) (toHalf hL j a b.1) (toHalf hL j a (bondEnd b)) else 0) +
      lf (if IsCut j a b then ((cutVal j a h b ^ 2 / 2 : ℝ) : ℂ) •
          (1 : Matrix (Half j a → Bool) (Half j a → Bool) ℂ) -
        (cutVal j a h b : ℂ) • locOp (toHalf hL j a b.1) pauliX else 0) +
      rt (if b.1 ∉ leftHalf j a ∧ bondEnd b ∉ leftHalf j a then
        bondTerm Δ (h b) (toHalf hL j a b.1) (toHalf hL j a (bondEnd b)) else 0) -
      ∑ i : Fin 3, (cutWeight j a Δ (b, i) : ℂ) •
        (lf (cutOps hL j a (cutVal j a h) (b, i)) * rt (cutOps hL j a 0 (b, i))) := by
  by_cases h1 : b.1 ∈ leftHalf j a ∧ bondEnd b ∈ leftHalf j a
  · have hc : ¬IsCut j a b := fun hc => hc.1 h1
    have h2 : ¬(b.1 ∉ leftHalf j a ∧ bondEnd b ∉ leftHalf j a) := fun h2 => h2.1 h1.1
    simp only [cutWeight, ite_eq_left h1, ite_eq_right h2, ite_eq_right hc, map_zero, add_zero,
      Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, sub_zero]
    simp only [bondTerm, map_add, map_sub, map_neg, map_mul, map_smul, map_one, lf_mul, lf_smul,
      lf_one, cutAlg_locOp_left hL j a h1.1, cutAlg_locOp_left hL j a h1.2]
  by_cases h2 : b.1 ∉ leftHalf j a ∧ bondEnd b ∉ leftHalf j a
  · have hc : ¬IsCut j a b := fun hc => hc.2 h2
    simp only [cutWeight, ite_eq_right h1, ite_eq_left h2, ite_eq_right hc, map_zero, zero_add,
      Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, sub_zero]
    simp only [bondTerm, map_add, map_sub, map_neg, map_mul, map_smul, map_one, rt_mul, rt_smul,
      rt_one, cutAlg_locOp_right hL j a h2.1, cutAlg_locOp_right hL j a h2.2, pauliX_map,
      pauliY_map, pauliZ_map, locOp_neg, neg_mul_neg]
  have hc : IsCut j a b := ⟨h1, h2⟩
  have hhalf := toHalf_cut hL j a hL4 hc
  simp only [cutWeight, ite_eq_right h1, ite_eq_right h2, ite_eq_left hc, map_zero, zero_add,
    add_zero, Fin.sum_univ_three, cutOps, cutVal, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.zero_apply, Complex.ofReal_zero, zero_smul, sub_zero, map_sub, lf_smul,
    lf_one, sub_mul, smul_mul_assoc, one_mul, Complex.ofReal_one, one_smul]
  by_cases hx : b.1 ∈ leftHalf j a
  · have hy : bondEnd b ∉ leftHalf j a := fun hy => h1 ⟨hx, hy⟩
    simp only [bondTerm, map_add, map_sub, map_neg, map_mul, map_smul, map_one,
      cutAlg_locOp_left hL j a hx, cutAlg_locOp_right hL j a hy, pauliX_map, pauliY_map,
      pauliZ_map, locOp_neg, hhalf, cutOrient, ite_eq_left hx, one_mul, mul_neg]
    module
  · have hy : bondEnd b ∈ leftHalf j a := by
      by_contra hy
      exact h2 ⟨hx, hy⟩
    simp only [bondTerm, map_add, map_sub, map_neg, map_mul, map_smul, map_one,
      cutAlg_locOp_right hL j a hx, cutAlg_locOp_left hL j a hy, pauliX_map, pauliY_map,
      pauliZ_map, locOp_neg, hhalf, cutOrient, ite_eq_right hx, neg_mul, rt_mul_lf, one_mul,
      neg_sq, Complex.ofReal_neg]
    module

/-- The cut Hamiltonian as a system of two halves. -/
theorem cutAlg_spinGen (hL4 : 4 ≤ L) (Δ ζ : ℝ) (h : Bond d L → ℝ) :
    cutAlg hL j a (spinGen Δ ζ h) =
      -twoHalves (cutWeight j a Δ) (-(inner hL j a Δ ζ h + cutSum hL j a (cutVal j a h)))
        (cutOps hL j a (cutVal j a h)) (-(outer hL j a Δ ζ h)) (cutOps hL j a 0) := by
  classical
  rw [twoHalves_eq, Fintype.sum_prod_type]
  unfold spinGen inner outer cutSum
  simp only [map_sub, map_sum, map_smul, map_neg, map_add, lf_smul, rt_smul,
    cutAlg_bond hL j a hL4, cutAlg_site hL j a, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    smul_add]
  abel

/-- If the numbers on the cut are the same for both halves they can be removed. -/
theorem twoHalves_cutSum (Δ : ℝ) (v : Bond d L → ℝ)
    (A : Matrix (Half j a → Bool) (Half j a → Bool) ℂ) :
    twoHalves (cutWeight j a Δ) (-(A + cutSum hL j a v)) (cutOps hL j a v)
        (-(A + cutSum hL j a v)) (cutOps hL j a v) =
      twoHalves (cutWeight j a Δ) (-A) (cutOps hL j a 0) (-A) (cutOps hL j a 0) := by
  classical
  have key : ∑ b : Bond d L, ∑ i : Fin 3, (cutWeight j a Δ (b, i) : ℂ) •
        (lf (cutOps hL j a v (b, i)) * rt (cutOps hL j a v (b, i))) =
      ∑ b : Bond d L, ∑ i : Fin 3, (cutWeight j a Δ (b, i) : ℂ) •
        (lf (cutOps hL j a 0 (b, i)) * rt (cutOps hL j a 0 (b, i))) +
      (lf (cutSum hL j a v) + rt (cutSum hL j a v)) := by
    unfold cutSum
    rw [map_sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hc : IsCut j a b
    · simp only [cutWeight, ite_eq_left hc, Fin.sum_univ_three, cutOps, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, Complex.ofReal_zero, zero_smul,
        sub_zero, map_sub, lf_smul, rt_smul, lf_one, rt_one, sub_mul, mul_sub, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one, Complex.ofReal_one, one_smul]
      push_cast
      module
    · simp only [cutWeight, ite_eq_right hc, Complex.ofReal_zero, zero_smul,
        Finset.sum_const_zero, map_zero, add_zero]
  have hprod := fun g : Bond d L × Fin 3 → Matrix ((Half j a → Bool) × (Half j a → Bool))
    ((Half j a → Bool) × (Half j a → Bool)) ℂ => Fintype.sum_prod_type g
  rw [twoHalves_eq, twoHalves_eq, hprod, hprod, key]
  simp only [map_neg, map_add]
  abel

theorem outer_eq_inner (Δ ζ : ℝ) {h h' : Bond d L → ℝ}
    (hh : ∀ b : Bond d L, b.1 ∈ leftHalf j a → bondEnd b ∈ leftHalf j a →
      h' (reflBond j a b) = bondFlip j b.2 * h b) :
    outer hL j a Δ ζ h' = inner hL j a Δ ζ h := by
  classical
  have hrefl : Function.Involutive (refl (d := d) j a) := refl_refl j a
  have hbond : Function.Involutive (reflBond (d := d) j a) := reflBond_reflBond j a
  unfold outer inner
  congr 1
  · rw [← Equiv.sum_comp hbond.toPerm]
    refine Finset.sum_congr rfl fun b _ => ?_
    change (if (reflBond j a b).1 ∉ leftHalf j a ∧ bondEnd (reflBond j a b) ∉ leftHalf j a then
      bondTerm Δ (h' (reflBond j a b)) (toHalf hL j a (reflBond j a b).1)
        (toHalf hL j a (bondEnd (reflBond j a b))) else 0) = _
    by_cases hb : b.1 ∈ leftHalf j a ∧ bondEnd b ∈ leftHalf j a
    · rw [ite_eq_left ((reflBond_notMem_iff hL j a b).2 hb), ite_eq_left hb, hh b hb.1 hb.2]
      obtain ⟨x, l⟩ := b
      by_cases hl : l = j
      · subst hl
        simp only [reflBond, bondEnd, ite_true, reflBond_end, toHalf_refl, bondFlip, neg_mul,
          one_mul, bondTerm_swap]
      · simp only [reflBond, bondEnd, hl, ite_false, ← refl_add_unitVec_of_ne hl, toHalf_refl,
          bondFlip, one_mul]
    · rw [ite_eq_right (fun h1 => hb ((reflBond_notMem_iff hL j a b).1 h1)), ite_eq_right hb]
  · congr 1
    rw [← Equiv.sum_comp hrefl.toPerm]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (if refl j a x ∉ leftHalf j a then locOp (toHalf hL j a (refl j a x)) pauliZ else 0) = _
    simp only [refl_mem_leftHalf_iff hL, not_not, toHalf_refl]

theorem cutVal_foldL (h : Bond d L → ℝ) : cutVal j a (foldL j a h) = 0 := by
  classical
  funext b
  unfold cutVal
  split_ifs with hb
  · rw [foldL_cut j a h hb, mul_zero, Pi.zero_apply]
  · rfl

theorem cutVal_foldR (h : Bond d L → ℝ) : cutVal j a (foldR j a h) = 0 := by
  classical
  funext b
  unfold cutVal
  split_ifs with hb
  · rw [foldR_cut j a h hb, mul_zero, Pi.zero_apply]
  · rfl

theorem cutSum_zero : cutSum hL j a (0 : Bond d L → ℝ) = 0 := by
  classical
  unfold cutSum
  exact Finset.sum_eq_zero fun b _ => by simp

theorem inner_foldL (Δ ζ : ℝ) (h : Bond d L → ℝ) :
    inner hL j a Δ ζ (foldL j a h) = inner hL j a Δ ζ h := by
  classical
  unfold inner
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hb
  · rw [foldL_left j a h hb.1 hb.2]
  · rfl

theorem outer_foldR (Δ ζ : ℝ) (h : Bond d L → ℝ) :
    outer hL j a Δ ζ (foldR j a h) = outer hL j a Δ ζ h := by
  classical
  unfold outer
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hb
  · rw [foldR_right j a h hb.1 hb.2]
  · rfl

theorem outer_foldL (Δ ζ : ℝ) (h : Bond d L → ℝ) :
    outer hL j a Δ ζ (foldL j a h) = inner hL j a Δ ζ h := by
  refine outer_eq_inner hL j a Δ ζ fun b h1 h2 => ?_
  have h3 := (reflBond_notMem_iff hL j a b).2 ⟨h1, h2⟩
  unfold foldL
  rw [ite_eq_right (fun h4 => h3.1 h4.1), ite_eq_left h3, reflBond_reflBond, reflBond_snd]

theorem inner_foldR (Δ ζ : ℝ) (h : Bond d L → ℝ) :
    inner hL j a Δ ζ (foldR j a h) = outer hL j a Δ ζ h := by
  refine (outer_eq_inner hL j a Δ ζ fun b h1 h2 => ?_).symm
  unfold foldR
  rw [ite_eq_right (fun h4 => h4.1 h1), ite_eq_left ⟨h1, h2⟩, bondFlip_sq]

include hL in
/-- **Reflection positivity.** The lowest eigenvalue does not become larger on average if the
numbers on the bonds are replaced by their reflections at the planes. -/
theorem groundEnergy_fold (hL4 : 4 ≤ L) {Δ : ℝ} (hΔ : 0 ≤ Δ) (ζ : ℝ) (h : Bond d L → ℝ) :
    groundEnergy (spinGen Δ ζ (foldL j a h)) + groundEnergy (spinGen Δ ζ (foldR j a h)) ≤
      2 * groundEnergy (spinGen Δ ζ h) := by
  classical
  have hc : ∀ i, 0 ≤ cutWeight (d := d) (L := L) j a Δ i := by
    rintro ⟨b, i⟩
    unfold cutWeight
    split_ifs
    · fin_cases i <;> simp [hΔ]
    · exact le_rfl
  have key := groundEnergy_twoHalves_ge (cutWeight j a Δ) hc
    (-(inner hL j a Δ ζ h + cutSum hL j a (cutVal j a h))) (-(outer hL j a Δ ζ h))
    ((inner_isHermitian hL j a Δ ζ h).add (cutSum_isHermitian hL j a _)).neg
    (outer_isHermitian hL j a Δ ζ h).neg (cutOps hL j a (cutVal j a h)) (cutOps hL j a 0)
  rw [twoHalves_cutSum, ← cutAlg_spinGen hL j a hL4] at key
  have h1 := cutAlg_spinGen hL j a hL4 Δ ζ (foldL j a h)
  have h2 := cutAlg_spinGen hL j a hL4 Δ ζ (foldR j a h)
  rw [cutVal_foldL, cutSum_zero, add_zero, inner_foldL, outer_foldL] at h1
  rw [cutVal_foldR, cutSum_zero, add_zero, inner_foldR, outer_foldR] at h2
  rw [← h1, ← h2] at key
  simpa only [groundEnergy_cutAlg] using key

end

end SpinGauss

end MeissnerFlux
