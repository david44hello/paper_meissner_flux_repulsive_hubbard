-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Spin
public import MeissnerFlux.Proofs.SpinOrderSigns

/-!
# The spin operators in the basis in which `S^x` is diagonal
-/

@[expose] public section

namespace MeissnerFlux.SpinOrder

open scoped Matrix ComplexOrder

set_option linter.unusedSectionVars false

/-! ### Positive matrices -/

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem re_trace_mul_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.star_eq_conjTranspose] at hX
  rw [hX, Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact (Complex.le_def.1 (hB.mul_mul_conjTranspose_same X).trace_nonneg).1

theorem posSemidef_sub_of_le_sInf {A : Matrix n n ℂ} (hA : A.IsHermitian) {E : ℝ}
    (hE : E ≤ sInf (spectrum ℝ A)) : (A - (E : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  have h1 : (A - (E : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
    refine hA.sub ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  rw [h1.posSemidef_iff_eigenvalues_nonneg]
  intro i
  have h2 := h1.eigenvalues_mem_spectrum_real i
  obtain ⟨e, he⟩ : ∃ e, e = h1.eigenvalues i := ⟨_, rfl⟩
  rw [← he] at h2 ⊢
  have h3 : A - (E : ℂ) • (1 : Matrix n n ℂ) = A - algebraMap ℝ (Matrix n n ℂ) E := by
    rw [Algebra.algebraMap_eq_smul_one]
    congr 1
  rw [h3, ← spectrum.sub_singleton_eq, Set.mem_sub] at h2
  obtain ⟨a, ha, b, hb, hab⟩ := h2
  rw [Set.mem_singleton_iff] at hb
  have h4 := csInf_le (Matrix.finite_real_spectrum (A := A)).bddBelow ha
  simp only [Pi.zero_apply]
  linarith

end General

/-! ### Products over the cells -/

section Prod

variable {d L : ℕ} [NeZero L]

/-- The product of one matrix for each cell. -/
def prodOp (a : Torus d L → Matrix Bool Bool ℂ) : SpinOp d L := fun s t => ∏ x, a x (s x) (t x)

theorem prodOp_mul (a b : Torus d L → Matrix Bool Bool ℂ) :
    prodOp a * prodOp b = prodOp fun x => a x * b x := by
  ext s t
  simp only [prodOp, Matrix.mul_apply]
  rw [Fintype.prod_sum fun x c => a x (s x) c * b x c (t x)]
  simp only [Finset.prod_mul_distrib]

theorem prodOp_one : prodOp (fun _ : Torus d L => 1) = 1 := by
  ext s t
  rw [prodOp, Matrix.one_apply]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ x) (Matrix.one_apply_ne hx)

theorem siteOp_eq_prodOp (x : Torus d L) (a : Matrix Bool Bool ℂ) :
    siteOp x a = prodOp fun y => if y = x then a else 1 := by
  ext s t
  rw [siteOp, prodOp]
  split_ifs with h
  · rw [Finset.prod_eq_single x]
    · simp
    · intro y _ hy
      rw [ite_eq_right hy, h y hy, Matrix.one_apply_eq]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  · push Not at h
    obtain ⟨y, hy, hne⟩ := h
    refine (Finset.prod_eq_zero (Finset.mem_univ y) ?_).symm
    simp [hy, hne]

theorem siteOp_mul_siteOp_apply {x y : Torus d L} (hxy : x ≠ y) (a b : Matrix Bool Bool ℂ)
    (s t : Torus d L → Bool) [Decidable (∀ w, w ≠ x → w ≠ y → s w = t w)] :
    (siteOp x a * siteOp y b) s t =
      if ∀ w, w ≠ x → w ≠ y → s w = t w then a (s x) (t x) * b (s y) (t y) else 0 := by
  rw [siteOp_eq_prodOp, siteOp_eq_prodOp, prodOp_mul, prodOp]
  split_ifs with h
  · rw [Finset.prod_eq_mul x y hxy]
    · simp [hxy, hxy.symm]
    · intro w _ hw
      simp [hw.1, hw.2, h w hw.1 hw.2]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
    · intro hx
      exact absurd (Finset.mem_univ y) hx
  · push Not at h
    obtain ⟨w, hx, hy, hne⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
    simp [hx, hy, hne]

theorem siteOp_conjTranspose (x : Torus d L) {a : Matrix Bool Bool ℂ} (ha : aᴴ = a) :
    (siteOp x a)ᴴ = siteOp x a := by
  ext s t
  rw [Matrix.conjTranspose_apply, siteOp, siteOp]
  have h : (∀ y, y ≠ x → t y = s y) ↔ ∀ y, y ≠ x → s y = t y :=
    ⟨fun h y hy => (h y hy).symm, fun h y hy => (h y hy).symm⟩
  by_cases h1 : ∀ y, y ≠ x → s y = t y
  · rw [ite_eq_left (h.2 h1), ite_eq_left h1, ← Matrix.conjTranspose_apply, ha]
  · rw [ite_eq_right fun h2 => h1 (h.1 h2), ite_eq_right h1, star_zero]

theorem siteOp_mul_comm (x y : Torus d L) (a : Matrix Bool Bool ℂ) :
    siteOp x a * siteOp y a = siteOp y a * siteOp x a := by
  rw [siteOp_eq_prodOp, siteOp_eq_prodOp, prodOp_mul, prodOp_mul]
  congr 1
  funext w
  split_ifs <;> simp

theorem siteOp_mul_isHermitian (x y : Torus d L) {a : Matrix Bool Bool ℂ} (ha : aᴴ = a) :
    (siteOp x a * siteOp y a).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, siteOp_conjTranspose x ha,
    siteOp_conjTranspose y ha, siteOp_mul_comm]

/-! ### The Hadamard matrix -/

/-- The matrix with the entries `±r`. -/
def hadGen (r : ℂ) : Matrix Bool Bool ℂ := fun a b => if a = false ∧ b = false then -r else r

theorem hadGen_mul_self {r : ℂ} (hr : r * r = 1 / 2) : hadGen r * hadGen r = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases a <;> cases b <;> simp [hadGen] <;> linear_combination 2 * hr

theorem hadGen_pauliX {r : ℂ} (hr : r * r = 1 / 2) : hadGen r * pauliX * hadGen r = pauliZ := by
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_bool]
  cases a <;> cases b <;> simp [hadGen, pauliX, pauliZ] <;>
    first | linear_combination hr | linear_combination -hr

theorem hadGen_pauliZ {r : ℂ} (hr : r * r = 1 / 2) : hadGen r * pauliZ * hadGen r = pauliX := by
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_bool]
  cases a <;> cases b <;> simp [hadGen, pauliX, pauliZ] <;>
    linear_combination hr

theorem hadGen_pauliY {r : ℂ} (hr : r * r = 1 / 2) : hadGen r * pauliY * hadGen r = -pauliY := by
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.neg_apply]
  cases a <;> cases b <;> simp [hadGen, pauliY] <;>
    first | linear_combination Complex.I * hr | linear_combination -Complex.I * hr

theorem hadGen_conjTranspose (r : ℝ) : (hadGen (r : ℂ))ᴴ = hadGen (r : ℂ) := by
  ext a b
  cases a <;> cases b <;> simp [hadGen, Matrix.conjTranspose_apply]

theorem sqrt_two_inv_mulC : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, sqrt_two_inv_mul]
  norm_num

variable (d L) in
/-- The unitary operator that exchanges `S^x` and `S^z`. -/
noncomputable def hadOp : SpinOp d L := prodOp fun _ => hadGen (((√2)⁻¹ : ℝ) : ℂ)

theorem hadOp_mul_self : hadOp d L * hadOp d L = 1 := by
  rw [hadOp, prodOp_mul, ← prodOp_one]
  congr 1
  funext x
  exact hadGen_mul_self sqrt_two_inv_mulC

theorem hadOp_conjTranspose : (hadOp d L)ᴴ = hadOp d L := by
  ext s t
  rw [Matrix.conjTranspose_apply, hadOp, prodOp, prodOp, star_prod]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Matrix.conjTranspose_apply, hadGen_conjTranspose]

/-- The operator `K` in the basis in which `S^x` is diagonal. -/
noncomputable def rot (K : SpinOp d L) : SpinOp d L := hadOp d L * K * hadOp d L

theorem rot_mul (K K' : SpinOp d L) : rot (K * K') = rot K * rot K' := by
  simp only [rot]
  rw [show hadOp d L * K * hadOp d L * (hadOp d L * K' * hadOp d L) =
    hadOp d L * K * (hadOp d L * hadOp d L) * K' * hadOp d L by simp only [Matrix.mul_assoc],
    hadOp_mul_self, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

theorem rot_rot (K : SpinOp d L) : rot (rot K) = K := by
  simp only [rot]
  rw [show hadOp d L * (hadOp d L * K * hadOp d L) * hadOp d L =
    (hadOp d L * hadOp d L) * K * (hadOp d L * hadOp d L) by simp only [Matrix.mul_assoc],
    hadOp_mul_self, Matrix.mul_one, Matrix.one_mul]

theorem rot_one : rot (1 : SpinOp d L) = 1 := by
  rw [rot, Matrix.mul_one, hadOp_mul_self]

theorem rot_posSemidef {K : SpinOp d L} (hK : K.PosSemidef) : (rot K).PosSemidef := by
  have := hK.mul_mul_conjTranspose_same (hadOp d L)
  rwa [hadOp_conjTranspose] at this

theorem trace_rot_mul (D K : SpinOp d L) : (rot D * K).trace = (D * rot K).trace := by
  simp only [rot]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm D]

theorem trace_rot (D : SpinOp d L) : (rot D).trace = D.trace := by
  have := trace_rot_mul D 1
  rwa [rot_one, Matrix.mul_one, Matrix.mul_one] at this

theorem rot_siteOp (x : Torus d L) (a : Matrix Bool Bool ℂ) :
    rot (siteOp x a) =
      siteOp x (hadGen (((√2)⁻¹ : ℝ) : ℂ) * a * hadGen (((√2)⁻¹ : ℝ) : ℂ)) := by
  rw [rot, siteOp_eq_prodOp, siteOp_eq_prodOp, hadOp, prodOp_mul, prodOp_mul]
  congr 1
  funext y
  split_ifs
  · rfl
  · rw [Matrix.mul_one, hadGen_mul_self sqrt_two_inv_mulC]

end Prod

section Spin

variable {d L : ℕ} [NeZero d] [NeZero L]

theorem siteOp_neg (x : Torus d L) (a : Matrix Bool Bool ℂ) : siteOp x (-a) = -siteOp x a := by
  ext s t
  simp only [siteOp, Matrix.neg_apply]
  split_ifs <;> simp

theorem rot_spinX (x : Torus d L) : rot (spinX x) = spinZ x := by
  rw [spinX, rot_siteOp, hadGen_pauliX sqrt_two_inv_mulC, spinZ]

theorem rot_spinZ (x : Torus d L) : rot (spinZ x) = spinX x := by
  rw [spinZ, rot_siteOp, hadGen_pauliZ sqrt_two_inv_mulC, spinX]

theorem rot_spinY (x : Torus d L) : rot (spinY x) = -spinY x := by
  rw [spinY, rot_siteOp, hadGen_pauliY sqrt_two_inv_mulC, siteOp_neg]

theorem rot_spinY_mul (x y : Torus d L) : rot (spinY x * spinY y) = spinY x * spinY y := by
  rw [rot_mul, rot_spinY, rot_spinY, neg_mul_neg]

/-- The value `±1/2` of a spin. -/
noncomputable def spinVal (a : Bool) : ℝ := if a then 1 / 2 else -(1 / 2)

theorem abs_spinVal (a : Bool) : |spinVal a| = 1 / 2 := by
  cases a
  · simp only [spinVal, Bool.false_eq_true, ite_false, abs_neg]
    norm_num
  · simp only [spinVal, ite_true]
    norm_num

theorem spinZ_eq_diagonal (x : Torus d L) :
    spinZ x = Matrix.diagonal fun s : Torus d L → Bool => (spinVal (s x) : ℂ) := by
  ext s t
  rw [spinZ, siteOp, Matrix.diagonal_apply]
  by_cases hst : s = t
  · subst hst
    simp only [implies_true, ite_true, pauliZ, spinVal]
    cases s x <;> simp
  · rw [ite_eq_right hst]
    split_ifs with h
    · have hx : s x ≠ t x := by
        intro hx
        apply hst
        funext y
        by_cases hy : y = x
        · rw [hy, hx]
        · exact h y hy
      simp [pauliZ, hx]
    · rfl

theorem pauliX_conjTranspose : (pauliX)ᴴ = pauliX := by
  ext a b
  cases a <;> cases b <;> simp [pauliX, Matrix.conjTranspose_apply]

theorem pauliY_conjTranspose : (pauliY)ᴴ = pauliY := by
  ext a b
  cases a <;> cases b <;> simp [pauliY, Matrix.conjTranspose_apply] <;> ring

theorem pauliZ_conjTranspose : (pauliZ)ᴴ = pauliZ := by
  ext a b
  cases a <;> cases b <;> simp [pauliZ, Matrix.conjTranspose_apply]

theorem isHermitian_real_smul' {n : Type*} {A : Matrix n n ℂ} (hA : A.IsHermitian) (r : ℝ) :
    ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]
  simp

theorem isHermitian_sum' {n ι : Type*} (s : Finset ι) {A : ι → Matrix n n ℂ}
    (hA : ∀ i ∈ s, (A i).IsHermitian) : (∑ i ∈ s, A i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => (hA i hi).eq

theorem spinHam_isHermitian (Δ f : ℝ) : (spinHam d L Δ f).IsHermitian := by
  refine Matrix.IsHermitian.sub (Matrix.IsHermitian.neg ?_) (isHermitian_real_smul' ?_ f)
  · refine isHermitian_sum' _ fun x _ => isHermitian_sum' _ fun j _ => ?_
    exact ((siteOp_mul_isHermitian _ _ pauliX_conjTranspose).sub
      (siteOp_mul_isHermitian _ _ pauliY_conjTranspose)).add
      (isHermitian_real_smul' (siteOp_mul_isHermitian _ _ pauliZ_conjTranspose) Δ)
  · exact isHermitian_sum' _ fun x _ => siteOp_conjTranspose x pauliZ_conjTranspose

/-! ### Neighbours -/

theorem ne_add_unitVec (hL : 2 ≤ L) (x : Torus d L) (j : Fin d) : x ≠ x + unitVec j := by
  intro h
  have h1 := congrFun h j
  have : Fact (1 < L) := ⟨hL⟩
  simp [unitVec] at h1

theorem neg_one_pow_mod (hL : Even L) (n : ℕ) : ((-1) ^ (n % L) : ℤˣ) = (-1) ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n L, pow_add, pow_mul, hL.neg_one_pow, one_pow, one_mul]

theorem eps_add_unitVec (hL : Even L) (hL2 : 2 ≤ L) (x : Torus d L) (j : Fin d) :
    eps (x + unitVec j) = -eps x := by
  have : Fact (1 < L) := ⟨hL2⟩
  have h : ∀ l, ((-1) ^ ((x + unitVec j : Torus d L) l).val : ℤˣ) =
      (-1) ^ (x l).val * if l = j then -1 else 1 := by
    intro l
    rw [Pi.add_apply]
    split_ifs with hl
    · subst hl
      rw [unitVec, Pi.single_eq_same, ZMod.val_add, neg_one_pow_mod hL, pow_add, ZMod.val_one,
        pow_one]
    · rw [unitVec, Pi.single_eq_of_ne hl, add_zero, mul_one]
  rw [eps, eps, ← Finset.prod_pow_eq_pow_sum, Finset.prod_congr rfl fun l _ => h l,
    Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j fun _ => (-1 : ℤˣ),
    ite_eq_left (Finset.mem_univ j), Finset.prod_pow_eq_pow_sum]
  simp

/-! ### Correlations -/

/-- The probability of the values `s` of all `S^z` in the state `D`. -/
noncomputable def probZ (D : SpinOp d L) (s : Torus d L → Bool) : ℝ := (D s s).re

theorem probZ_nonneg {D : SpinOp d L} (hD : D.PosSemidef) (s : Torus d L → Bool) :
    0 ≤ probZ D s := (Complex.le_def.1 hD.diag_nonneg).1

theorem sum_probZ {D : SpinOp d L} (hD : D.trace = 1) : ∑ s, probZ D s = 1 := by
  have := congrArg Complex.re hD
  rwa [Matrix.trace, Complex.re_sum, Complex.one_re] at this

theorem re_trace_mul_diagonal (D : SpinOp d L) (w : (Torus d L → Bool) → ℝ) :
    (D * Matrix.diagonal fun s => (w s : ℂ)).trace.re = ∑ s, probZ D s * w s := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_mul_ofReal]
  rfl

/-- The correlations of the `z` components. -/
noncomputable def corrZ (D : SpinOp d L) (x y : Torus d L) : ℝ :=
  ∑ s, probZ D s * (spinVal (s x) * spinVal (s y))

/-- The mean of the `z` component. -/
noncomputable def meanZ (D : SpinOp d L) (x : Torus d L) : ℝ := ∑ s, probZ D s * spinVal (s x)

/-- The correlations of the `x` components. -/
noncomputable def corrX (D : SpinOp d L) (x y : Torus d L) : ℝ := corrZ (rot D) x y

theorem corrX_comm (D : SpinOp d L) (x y : Torus d L) : corrX D x y = corrX D y x := by
  rw [corrX, corrX, corrZ, corrZ]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem re_trace_spinZ_mul (D : SpinOp d L) (x y : Torus d L) :
    (D * (spinZ x * spinZ y)).trace.re = corrZ D x y := by
  rw [corrZ, ← re_trace_mul_diagonal, spinZ_eq_diagonal, spinZ_eq_diagonal,
    Matrix.diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

theorem re_trace_spinZ (D : SpinOp d L) (x : Torus d L) :
    (D * spinZ x).trace.re = meanZ D x := by
  rw [meanZ, ← re_trace_mul_diagonal, spinZ_eq_diagonal]

theorem re_trace_spinX_mul (D : SpinOp d L) (x y : Torus d L) :
    (D * (spinX x * spinX y)).trace.re = corrX D x y := by
  rw [← rot_spinZ, ← rot_spinZ, ← rot_mul, ← trace_rot_mul, re_trace_spinZ_mul, corrX]

theorem abs_corrZ_le {D : SpinOp d L} (hD : D.PosSemidef) (hD1 : D.trace = 1) (x y : Torus d L) :
    |corrZ D x y| ≤ 1 / 4 := by
  rw [corrZ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [show (1 / 4 : ℝ) = ∑ s, probZ D s * (1 / 4) by rw [← Finset.sum_mul, sum_probZ hD1, one_mul]]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [abs_mul, abs_mul, abs_spinVal, abs_spinVal, abs_of_nonneg (probZ_nonneg hD s)]
  norm_num

theorem abs_corrX_le {D : SpinOp d L} (hD : D.PosSemidef) (hD1 : D.trace = 1) (x y : Torus d L) :
    |corrX D x y| ≤ 1 / 4 :=
  abs_corrZ_le (rot_posSemidef hD) (by rw [trace_rot, hD1]) x y

theorem abs_meanZ_le {D : SpinOp d L} (hD : D.PosSemidef) (hD1 : D.trace = 1) (x : Torus d L) :
    |meanZ D x| ≤ 1 / 2 := by
  rw [meanZ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [show (1 / 2 : ℝ) = ∑ s, probZ D s * (1 / 2) by rw [← Finset.sum_mul, sum_probZ hD1, one_mul]]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [abs_mul, abs_spinVal, abs_of_nonneg (probZ_nonneg hD s)]

theorem corrX_self {D : SpinOp d L} (hD1 : D.trace = 1) (x : Torus d L) :
    corrX D x x = 1 / 4 := by
  rw [corrX, corrZ, show (1 / 4 : ℝ) = ∑ s, probZ (rot D) s * (1 / 4) by
    rw [← Finset.sum_mul, sum_probZ (by rw [trace_rot, hD1]), one_mul]]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← abs_mul_abs_self, abs_spinVal]
  norm_num

/-- `S^x S^x + S^y S^y` on a bond has the mean zero in a state that is invariant under the staggered
rotations. -/
theorem trace_spinY_mul {D : SpinOp d L} (hL : Even L) (hL2 : 2 ≤ L)
    (hD : Commute D (stagZ d L)) (x : Torus d L) (j : Fin d) :
    (D * (spinX x * spinX (x + unitVec j) + spinY x * spinY (x + unitVec j))).trace = 0 := by
  classical
  have h1 : stagZ d L = Matrix.diagonal fun s : Torus d L → Bool =>
      ∑ z : Torus d L, (((eps z : ℤ) : ℂ) * (spinVal (s z) : ℂ)) := by
    rw [stagZ]
    ext s t
    rw [Matrix.sum_apply, Matrix.diagonal_apply]
    simp only [Matrix.smul_apply, spinZ_eq_diagonal, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs
    · rfl
    · simp
  have hxy := ne_add_unitVec hL2 x j
  have he := eps_add_unitVec hL hL2 x j
  set y := x + unitVec j with hy
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  have h2 : D s t * ∑ z : Torus d L, (((eps z : ℤ) : ℂ) * ((spinVal (t z) : ℂ) - spinVal (s z))) = 0 := by
    have h3 := congrFun (congrFun hD.eq s) t
    rw [h1, Matrix.mul_diagonal, Matrix.diagonal_mul] at h3
    simp only [mul_sub, Finset.sum_sub_distrib]
    linear_combination h3
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rw [h3, zero_mul]
  · rw [Matrix.add_apply, spinX, spinX, spinY, spinY, siteOp_mul_siteOp_apply hxy,
      siteOp_mul_siteOp_apply hxy]
    split_ifs with h4
    · have h5 : ∑ z : Torus d L, (((eps z : ℤ) : ℂ) * ((spinVal (t z) : ℂ) - spinVal (s z))) =
          ((eps x : ℤ) : ℂ) * ((spinVal (t x) : ℂ) - spinVal (s x)) +
            ((eps y : ℤ) : ℂ) * ((spinVal (t y) : ℂ) - spinVal (s y)) := by
        refine Finset.sum_eq_add x y hxy ?_ ?_ ?_
        · intro w _ hw
          rw [h4 w hw.1 hw.2, sub_self, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ x) h
        · intro h
          exact absurd (Finset.mem_univ y) h
      rw [h5, he] at h3
      have h6 : ((eps x : ℤ) : ℂ) ≠ 0 := by
        rcases Int.units_eq_one_or (eps x) with h | h <;> simp [h]
      have h7 : ((spinVal (t x) : ℂ) - spinVal (s x)) - ((spinVal (t y) : ℂ) - spinVal (s y)) = 0 := by
        apply (mul_eq_zero.1 _).resolve_left h6
        push_cast at h3
        linear_combination h3
      have h8 : pauliX (t x) (s x) * pauliX (t y) (s y) + pauliY (t x) (s x) * pauliY (t y) (s y) = 0 := by
        revert h7
        cases t x <;> cases s x <;> cases t y <;> cases s y <;>
          simp [spinVal, pauliX, pauliY] <;> norm_num [Complex.ext_iff]
      rw [h8, mul_zero]
    · simp

theorem re_trace_spinY_mul {D : SpinOp d L} (hL : Even L) (hL2 : 2 ≤ L)
    (hD : Commute D (stagZ d L)) (x : Torus d L) (j : Fin d) :
    (D * (spinY x * spinY (x + unitVec j))).trace.re = -corrX D x (x + unitVec j) := by
  have h := congrArg Complex.re (trace_spinY_mul hL hL2 hD x j)
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, re_trace_spinX_mul, Complex.zero_re] at h
  linarith

end Spin

end MeissnerFlux.SpinOrder
