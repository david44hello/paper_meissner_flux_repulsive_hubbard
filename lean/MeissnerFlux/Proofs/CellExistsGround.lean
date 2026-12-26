-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.CellExistsVec
public import MeissnerFlux.Proofs.CellExistsHeat

/-!
# The two ground states for a weak hopping between the rings

Two sectors of the number of particles are given, and in each of them a lower and an upper bound of
third order for the lowest eigenvalue. Then a shift of the energy of the sites makes the two lowest
eigenvalues equal, and the two eigenvectors are close to the limit vectors.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace CellRing

section Real

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real vector as a complex vector. -/
def cv (v : n → ℝ) : n → ℂ := fun s => (v s : ℂ)

theorem star_cv (v : n → ℝ) : star (cv v) = cv v := by
  funext s
  simp [cv]

theorem cv_dot_self (v : n → ℝ) : star (cv v) ⬝ᵥ cv v = ((∑ s, v s ^ 2 : ℝ) : ℂ) := by
  rw [star_dot_self]
  simp [cv]

theorem mulVec_star {A : Matrix n n ℂ} (hA : A.map (starRingEnd ℂ) = A) (x : n → ℂ) :
    A *ᵥ star x = star (A *ᵥ x) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (starRingEnd ℂ) (A i j) = A i j := congrFun (congrFun hA i) j
  rw [star_mul', Complex.star_def, h]

/-- Two commuting equations with real matrices that have a nonzero complex solution have a real
solution that is a unit vector. -/
theorem exists_real_unit {A B : Matrix n n ℂ} (hA : A.map (starRingEnd ℂ) = A)
    (hB : B.map (starRingEnd ℂ) = B) {e k : ℝ} {x : n → ℂ} (hx : x ≠ 0)
    (hAx : A *ᵥ x = (e : ℂ) • x) (hBx : B *ᵥ x = (k : ℂ) • x) :
    ∃ v : n → ℝ, ∑ s, v s ^ 2 = 1 ∧ A *ᵥ cv v = (e : ℂ) • cv v ∧ B *ᵥ cv v = (k : ℂ) • cv v := by
  -- a real solution that is not zero
  obtain ⟨w, hw, hAw, hBw⟩ : ∃ w : n → ℝ, w ≠ 0 ∧ A *ᵥ cv w = (e : ℂ) • cv w ∧
      B *ᵥ cv w = (k : ℂ) • cv w := by
    have hstar : ∀ {A : Matrix n n ℂ}, A.map (starRingEnd ℂ) = A → ∀ {e : ℝ},
        A *ᵥ x = (e : ℂ) • x → A *ᵥ star x = (e : ℂ) • star x := by
      intro A hA e hAx
      rw [mulVec_star hA, hAx, star_smul]
      simp
    have hre : cv (fun s => (x s).re) = (1 / 2 : ℂ) • (x + star x) := by
      funext s
      simp only [cv, Pi.smul_apply, Pi.add_apply, Pi.star_apply, smul_eq_mul, Complex.star_def,
        Complex.add_conj]
      push_cast
      ring
    have him : cv (fun s => (x s).im) = (-Complex.I / 2 : ℂ) • (x - star x) := by
      funext s
      simp only [cv, Pi.smul_apply, Pi.sub_apply, Pi.star_apply, smul_eq_mul, Complex.star_def,
        Complex.sub_conj]
      push_cast
      linear_combination ((x s).im : ℂ) * Complex.I_sq
    by_cases h0 : (fun s => (x s).re) = 0
    · refine ⟨fun s => (x s).im, fun h1 => hx ?_, ?_, ?_⟩
      · funext s
        exact Complex.ext (congrFun h0 s) (congrFun h1 s)
      · rw [him, Matrix.mulVec_smul, Matrix.mulVec_sub, hAx, hstar hA hAx]
        module
      · rw [him, Matrix.mulVec_smul, Matrix.mulVec_sub, hBx, hstar hB hBx]
        module
    · refine ⟨fun s => (x s).re, h0, ?_, ?_⟩
      · rw [hre, Matrix.mulVec_smul, Matrix.mulVec_add, hAx, hstar hA hAx]
        module
      · rw [hre, Matrix.mulVec_smul, Matrix.mulVec_add, hBx, hstar hB hBx]
        module
  have hpos : 0 < ∑ s, w s ^ 2 := by
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hw
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨s, Finset.mem_univ s, sq_pos_iff.2 hs⟩
  set r : ℝ := (√(∑ s, w s ^ 2))⁻¹ with hr
  have hcv : cv (fun s => r * w s) = (r : ℂ) • cv w := by
    funext s
    simp [cv]
  refine ⟨fun s => r * w s, ?_, ?_, ?_⟩
  · simp only [mul_pow]
    rw [← Finset.mul_sum, hr, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [hcv, Matrix.mulVec_smul, hAw, smul_comm]
  · rw [hcv, Matrix.mulVec_smul, hBw, smul_comm]

end Real

section Sector

variable {n : Type*} [Fintype n] [DecidableEq n] (num : n → ℕ)

/-- The number operator, which is diagonal. -/
def numOp : Matrix n n ℂ := Matrix.diagonal fun s => (num s : ℂ)

variable {num}

theorem numOp_mulVec_iff {k : ℕ} {x : n → ℂ} :
    numOp num *ᵥ x = (k : ℂ) • x ↔ ∀ s, num s ≠ k → x s = 0 := by
  constructor
  · intro h s hs
    have h1 := congrFun h s
    rw [numOp, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ((num s : ℂ) - k) * x s = 0 := by rw [sub_mul, h1, sub_self]
    refine (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 ?_)
    exact_mod_cast hs
  · intro h
    funext s
    rw [numOp, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hs : num s = k
    · rw [hs]
    · rw [h s hs, mul_zero, mul_zero]

/-- A matrix that commutes with the number operator joins only states with equal numbers. -/
theorem apply_eq_zero_of_commute {A : Matrix n n ℂ} (hA : A * numOp num = numOp num * A) {s t : n}
    (hst : num s ≠ num t) : A s t = 0 := by
  have h1 := congrFun (congrFun hA s) t
  rw [numOp, Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
  have h2 : ((num s : ℂ) - num t) * A s t = 0 := by rw [sub_mul, ← h1]; ring
  refine (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 ?_)
  exact_mod_cast hst

/-- The lowest eigenvalue in a sector of the number operator, with a real unit eigenvector. -/
theorem exists_sector_min {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hreal : A.map (starRingEnd ℂ) = A) (hcomm : A * numOp num = numOp num * A) {k : ℕ}
    (hk : ∃ s, num s = k) :
    ∃ (e : ℝ) (v : n → ℝ), ∑ s, v s ^ 2 = 1 ∧ numOp num *ᵥ cv v = (k : ℂ) • cv v ∧
      A *ᵥ cv v = (e : ℂ) • cv v ∧ ∀ x : n → ℂ, numOp num *ᵥ x = (k : ℂ) • x →
        e * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (A *ᵥ x)).re := by
  classical
  -- the block of the sector
  let ι := {s // num s = k}
  have : Nonempty ι := let ⟨s, hs⟩ := hk; ⟨⟨s, hs⟩⟩
  set B : Matrix ι ι ℂ := A.submatrix (fun s => s.1) (fun s => s.1) with hB
  have hBh : B.IsHermitian := hA.submatrix _
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min hBh.eigenvalues
  set e : ℝ := hBh.eigenvalues i₀ with he
  -- sums over the sector
  have hsum : ∀ f : n → ℂ, (∀ s, num s ≠ k → f s = 0) → ∑ s, f s = ∑ s : ι, f s.1 := by
    intro f hf
    have h1 : ∑ s with num s = k, f s = ∑ s, f s :=
      Finset.sum_filter_of_ne fun s _ h => by_contra fun hs => h (hf s hs)
    rw [← h1]
    exact Finset.sum_subtype _ (by simp) f
  have hmul : ∀ (x : n → ℂ) (s : ι), (∀ s, num s ≠ k → x s = 0) →
      (A *ᵥ x) s.1 = (B *ᵥ fun t : ι => x t.1) s := by
    intro x s hx
    simp only [Matrix.mulVec, dotProduct]
    rw [hsum _ fun t ht => by rw [hx t ht, mul_zero]]
    rfl
  have hmul0 : ∀ (x : n → ℂ), (∀ s, num s ≠ k → x s = 0) → ∀ s, num s ≠ k → (A *ᵥ x) s = 0 := by
    intro x hx s hs
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : num t = k
    · rw [apply_eq_zero_of_commute hcomm (by rw [ht]; exact hs), zero_mul]
    · rw [hx t ht, mul_zero]
  -- the lower bound
  have hpsd : ∀ y : ι → ℂ, e * (star y ⬝ᵥ y).re ≤ (star y ⬝ᵥ (B *ᵥ y)).re := by
    intro y
    have hle : e • (1 : Matrix ι ι ℂ) ≤ B := by
      have hsa : IsSelfAdjoint B := hBh
      have h1 := (algebraMap_le_iff_le_spectrum (R := ℝ) (r := e) hsa).2 ?_
      · rwa [Algebra.algebraMap_eq_smul_one] at h1
      · intro x hx
        rw [hBh.spectrum_real_eq_range_eigenvalues] at hx
        obtain ⟨i, rfl⟩ := hx
        exact hi₀ i
    have h2 := (Matrix.le_iff.1 hle).re_dotProduct_nonneg y
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul] at h2
    simp only [RCLike.re_to_complex, Complex.sub_re, Complex.smul_re, smul_eq_mul] at h2
    linarith
  have hlow : ∀ x : n → ℂ, numOp num *ᵥ x = (k : ℂ) • x →
      e * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (A *ᵥ x)).re := by
    intro x hx
    rw [numOp_mulVec_iff] at hx
    have h1 := hpsd fun t : ι => x t.1
    have h2 : star x ⬝ᵥ x = star (fun t : ι => x t.1) ⬝ᵥ fun t : ι => x t.1 := by
      simp only [dotProduct]
      rw [hsum _ fun s hs => by rw [hx s hs, mul_zero]]
      rfl
    have h3 : star x ⬝ᵥ (A *ᵥ x) =
        star (fun t : ι => x t.1) ⬝ᵥ (B *ᵥ fun t : ι => x t.1) := by
      simp only [dotProduct]
      rw [hsum _ fun s hs => by rw [hmul0 x hx s hs, mul_zero]]
      exact Finset.sum_congr rfl fun s _ => by rw [hmul x s hx]; rfl
    rwa [h2, h3]
  -- the eigenvector
  let y : ι → ℂ := ⇑(hBh.eigenvectorBasis i₀)
  have hy : B *ᵥ y = (e : ℂ) • y := by
    rw [hBh.mulVec_eigenvectorBasis i₀]
    rfl
  have hy0 : y ≠ 0 := by
    intro h
    have h1 := hBh.eigenvectorBasis.orthonormal.ne_zero i₀
    exact h1 (by ext i; exact congrFun h i)
  let x : n → ℂ := fun s => if hs : num s = k then y ⟨s, hs⟩ else 0
  have hxk : ∀ s, num s ≠ k → x s = 0 := fun s hs => dite_eq_right hs
  have hxy : (fun t : ι => x t.1) = y := by
    funext t
    exact dite_eq_left t.2
  have hx0 : x ≠ 0 := by
    intro h
    exact hy0 (by rw [← hxy, h]; rfl)
  have hAx : A *ᵥ x = (e : ℂ) • x := by
    funext s
    by_cases hs : num s = k
    · have h1 := hmul x ⟨s, hs⟩ hxk
      rw [hxy, hy] at h1
      rw [h1, Pi.smul_apply, Pi.smul_apply, ← hxy]
    · rw [hmul0 x hxk s hs, Pi.smul_apply, hxk s hs, smul_zero]
  have hNreal : (numOp num).map (starRingEnd ℂ) = numOp num := by
    rw [numOp, Matrix.diagonal_map (map_zero _)]
    congr 1
    funext s
    simp
  have hNx : numOp num *ᵥ x = (((k : ℕ) : ℝ) : ℂ) • x := by
    rw [Complex.ofReal_natCast]
    exact numOp_mulVec_iff.2 hxk
  obtain ⟨v, hv1, hv2, hv3⟩ := exists_real_unit hreal hNreal hx0 hAx hNx
  rw [Complex.ofReal_natCast] at hv3
  exact ⟨e, v, hv1, hv3, hv2, hlow⟩

theorem numOp_isHermitian : (numOp num).IsHermitian := by
  rw [Matrix.IsHermitian, numOp, Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  simp

/-- Vectors with different numbers are orthogonal. -/
theorem dot_eq_zero_of_num {k k' : ℕ} (hk : k ≠ k') {x y : n → ℂ}
    (hx : numOp num *ᵥ x = (k : ℂ) • x) (hy : numOp num *ᵥ y = (k' : ℂ) • y) :
    star x ⬝ᵥ y = 0 := by
  rw [numOp_mulVec_iff] at hx hy
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : num s = k
  · rw [hy s (by rw [hs]; exact hk), mul_zero]
  · rw [Pi.star_apply, hx s hs, star_zero, zero_mul]

/-- The quadratic form of a projection on a vector. -/
theorem dot_proj1 (a x : n → ℂ) :
    (star x ⬝ᵥ (proj1 a *ᵥ x)).re = ‖star a ⬝ᵥ x‖ ^ 2 := by
  rw [proj1_mulVec, dotProduct_smul, smul_eq_mul, star_dot_comm a x, Complex.star_def,
    Complex.mul_conj']
  norm_cast

/-- The lowest state of one sector: its energy is of third order, and it is close to the limit
vector `φ`. -/
theorem exists_sector_state {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hreal : A.map (starRingEnd ℂ) = A) (hcomm : A * numOp num = numOp num * A) {k k' : ℕ}
    (hkk : k ≠ k') {φ φ' : n → ℂ} (hφ : star φ ⬝ᵥ φ = 1)
    (hφk : numOp num *ᵥ φ = (k : ℂ) • φ) (hφk' : numOp num *ᵥ φ' = (k' : ℂ) • φ')
    {δ C C' t : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hC' : 0 < C') (ht : 0 < t)
    (hlow : (δ * t ^ 2) • (1 - (proj1 φ + proj1 φ')) - (C * t ^ 3) • (1 : Matrix n n ℂ) ≤ A)
    {ψ : n → ℂ} (hψk : numOp num *ᵥ ψ = (k : ℂ) • ψ) (hψ1 : 1 / 2 ≤ (star ψ ⬝ᵥ ψ).re)
    (hψ : (star ψ ⬝ᵥ (A *ᵥ ψ)).re ≤ C' * t ^ 3) :
    ∃ (e : ℝ) (v : n → ℝ), ∑ s, v s ^ 2 = 1 ∧ numOp num *ᵥ cv v = (k : ℂ) • cv v ∧
      A *ᵥ cv v = (e : ℂ) • cv v ∧ |e| ≤ (C + 2 * C') * t ^ 3 ∧
      ‖proj1 (cv v) - proj1 φ‖ ^ 2 ≤ 2 * ((C + 2 * C') * 2 / δ) * t := by
  have hk : ∃ s, num s = k := by
    by_contra h
    push Not at h
    have : φ = 0 := funext fun s => numOp_mulVec_iff.1 hφk s (h s)
    rw [this] at hφ
    simp at hφ
  obtain ⟨e, v, hv1, hv2, hv3, hmin⟩ := exists_sector_min hA hreal hcomm hk
  have hvv : star (cv v) ⬝ᵥ cv v = 1 := by rw [cv_dot_self, hv1, Complex.ofReal_one]
  have ht3 : 0 < t ^ 3 := by positivity
  have hup : e ≤ 2 * C' * t ^ 3 := by
    have h1 := (hmin ψ hψk).trans hψ
    by_contra hlt
    push Not at hlt
    have h2 : 0 < e := lt_trans (by positivity) hlt
    nlinarith
  have horth : star φ' ⬝ᵥ cv v = 0 := dot_eq_zero_of_num (Ne.symm hkk) hφk' hv2
  have hquad := (Matrix.le_iff.1 hlow).re_dotProduct_nonneg (cv v)
  have hval : (star (cv v) ⬝ᵥ ((A - ((δ * t ^ 2) • (1 - (proj1 φ + proj1 φ')) -
      (C * t ^ 3) • (1 : Matrix n n ℂ))) *ᵥ cv v)).re =
      e - (δ * t ^ 2 * (1 - ‖star φ ⬝ᵥ cv v‖ ^ 2) - C * t ^ 3) := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.add_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_add, Complex.sub_re, Complex.smul_re,
      Complex.add_re, dot_proj1, hv3, hvv, horth, Complex.one_re, smul_eq_mul, mul_one,
      Complex.ofReal_re, norm_zero]
    ring
  rw [RCLike.re_to_complex, hval] at hquad
  have hbessel : ‖star φ ⬝ᵥ cv v‖ ^ 2 ≤ 1 := by
    have h1 := norm_proj1_sub_sq_le hφ hvv
    have h2 : 0 ≤ ‖proj1 φ - proj1 (cv v)‖ ^ 2 := by positivity
    linarith
  have hδt : 0 < δ * t ^ 2 := by positivity
  have hge : -(C * t ^ 3) ≤ e := by
    have h1 : 0 ≤ δ * t ^ 2 * (1 - ‖star φ ⬝ᵥ cv v‖ ^ 2) := mul_nonneg hδt.le (by linarith)
    linarith
  refine ⟨e, v, hv1, hv2, hv3, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> nlinarith
  · have h1 : δ * t ^ 2 * (1 - ‖star φ ⬝ᵥ cv v‖ ^ 2) ≤ (C + 2 * C') * t ^ 3 := by nlinarith
    have h2 : 1 - ‖star φ ⬝ᵥ cv v‖ ^ 2 ≤ (C + 2 * C') / δ * t := by
      have h3 : δ * t ^ 2 * (1 - ‖star φ ⬝ᵥ cv v‖ ^ 2) ≤
          δ * t ^ 2 * ((C + 2 * C') / δ * t) := by
        refine h1.trans (le_of_eq ?_)
        field_simp
      exact le_of_mul_le_mul_left h3 hδt
    have h4 := norm_proj1_sub_sq_le hφ hvv
    rw [norm_sub_rev] at h4
    refine h4.trans ?_
    have h5 : 0 ≤ (C + 2 * C') / δ * t := by positivity
    have h6 : 2 * ((C + 2 * C') * 2 / δ) * t = 4 * ((C + 2 * C') / δ * t) := by ring
    rw [h6]
    linarith

/-- **The two ground states.** -/
theorem exists_two_ground {A : ℝ → Matrix n n ℂ} (hA : ∀ t, (A t).IsHermitian)
    (hreal : ∀ t, (A t).map (starRingEnd ℂ) = A t)
    (hcomm : ∀ t, A t * numOp num = numOp num * A t) {ko kp : ℕ} (hk : ko ≠ kp) {φo φp : n → ℂ}
    (hφo : star φo ⬝ᵥ φo = 1) (hφp : star φp ⬝ᵥ φp = 1)
    (hφok : numOp num *ᵥ φo = (ko : ℂ) • φo) (hφpk : numOp num *ᵥ φp = (kp : ℂ) • φp)
    {δ C C' t₀ : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hC' : 0 < C') (ht₀ : 0 < t₀)
    (hlow : ∀ t, 0 < t → t ≤ t₀ →
      (δ * t ^ 2) • (1 - (proj1 φo + proj1 φp)) - (C * t ^ 3) • (1 : Matrix n n ℂ) ≤ A t)
    (hupo : ∀ t, 0 < t → t ≤ t₀ → ∃ ψ : n → ℂ, numOp num *ᵥ ψ = (ko : ℂ) • ψ ∧
      1 / 2 ≤ (star ψ ⬝ᵥ ψ).re ∧ (star ψ ⬝ᵥ (A t *ᵥ ψ)).re ≤ C' * t ^ 3)
    (hupp : ∀ t, 0 < t → t ≤ t₀ → ∃ ψ : n → ℂ, numOp num *ᵥ ψ = (kp : ℂ) • ψ ∧
      1 / 2 ≤ (star ψ ⬝ᵥ ψ).re ∧ (star ψ ⬝ᵥ (A t *ᵥ ψ)).re ≤ C' * t ^ 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t ≤ ε ∧ ∃ (o p : n → ℝ) (E μ g : ℝ), 0 < g ∧ ∑ s, o s ^ 2 = 1 ∧
      ∑ s, p s ^ 2 = 1 ∧ numOp num *ᵥ cv o = (ko : ℂ) • cv o ∧
      numOp num *ᵥ cv p = (kp : ℂ) • cv p ∧
      (A t + μ • (numOp num - (ko : ℂ) • 1)) *ᵥ cv o = (E : ℂ) • cv o ∧
      (A t + μ • (numOp num - (ko : ℂ) • 1)) *ᵥ cv p = (E : ℂ) • cv p ∧
      g • (1 - (proj1 (cv o) + proj1 (cv p))) ≤
        A t + μ • (numOp num - (ko : ℂ) • 1) - E • (1 : Matrix n n ℂ) ∧
      ‖proj1 (cv o) - proj1 φo‖ ≤ ε ∧ ‖proj1 (cv p) - proj1 φp‖ ≤ ε ∧ |E| ≤ ε ∧ |μ| ≤ ε := by
  set K : ℝ := C + 2 * C' with hK
  have hKpos : 0 < K := by positivity
  set B : Matrix n n ℂ := numOp num - (ko : ℂ) • 1 with hB
  set C₄ : ℝ := C + K + 2 * K * ‖B‖ with hC₄
  have hC₄pos : 0 < C₄ := by positivity
  set M : ℝ := 2 * (K * 2 / δ) with hM
  have hMpos : 0 < M := by positivity
  set ε' : ℝ := min ε (1 / 4) with hε'
  have hε'pos : 0 < ε' := by positivity
  -- the choice of `t`
  obtain ⟨t, ht, htt₀, htε, htM, htK, ht1, htC⟩ : ∃ t, 0 < t ∧ t ≤ t₀ ∧ t ≤ ε ∧ M * t ≤ ε' ^ 2 ∧
      2 * K * t ≤ ε ∧ t ≤ 1 ∧ C₄ * t ≤ δ / 4 := by
    refine ⟨min (min t₀ ε) (min (ε' ^ 2 / M) (min (ε / (2 * K)) (min 1 (δ / 4 / C₄)))),
      by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · rw [mul_comm, ← le_div_iff₀ hMpos]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [mul_comm, ← le_div_iff₀ (by positivity)]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))
    · rw [mul_comm, ← le_div_iff₀ hC₄pos]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))
  have ht3 : t ^ 3 ≤ t := by nlinarith [mul_pos ht ht]
  have ht3pos : 0 < t ^ 3 := by positivity
  obtain ⟨ψo, h1o, h2o, h3o⟩ := hupo t ht htt₀
  obtain ⟨ψp, h1p, h2p, h3p⟩ := hupp t ht htt₀
  obtain ⟨eo, o, ho1, ho2, ho3, ho4, ho5⟩ := exists_sector_state (hA t) (hreal t) (hcomm t) hk hφo
    hφok hφpk hδ hC hC' ht (hlow t ht htt₀) h1o h2o h3o
  obtain ⟨ep, p, hp1, hp2, hp3, hp4, hp5⟩ := exists_sector_state (hA t) (hreal t) (hcomm t)
    hk.symm hφp hφpk hφok hδ hC hC' ht (by rw [add_comm (proj1 φp)]; exact hlow t ht htt₀)
    h1p h2p h3p
  have hd : 1 ≤ |((kp : ℝ) - ko)| := by
    have h1 : (kp : ℤ) - ko ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hk.symm)
    have h2 := Int.one_le_abs h1
    exact_mod_cast h2
  have hd0 : ((kp : ℝ) - ko) ≠ 0 := by
    intro h
    rw [h, abs_zero] at hd
    linarith
  set μ : ℝ := (eo - ep) / ((kp : ℝ) - ko) with hμ
  have hμle : |μ| ≤ 2 * K * t ^ 3 := by
    rw [hμ, abs_div]
    refine (div_le_self (abs_nonneg _) hd).trans ?_
    have h1 := abs_sub eo ep
    linarith
  have hμd : ep + μ * ((kp : ℝ) - ko) = eo := by
    rw [hμ]
    field_simp
    ring
  have hoo : star (cv o) ⬝ᵥ cv o = 1 := by rw [cv_dot_self, ho1, Complex.ofReal_one]
  have hpp : star (cv p) ⬝ᵥ cv p = 1 := by rw [cv_dot_self, hp1, Complex.ofReal_one]
  have hop : star (cv o) ⬝ᵥ cv p = 0 := dot_eq_zero_of_num hk ho2 hp2
  have hBo : B *ᵥ cv o = 0 := by
    rw [hB, Matrix.sub_mulVec, ho2, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have hBp : B *ᵥ cv p = (((kp : ℝ) - ko : ℝ) : ℂ) • cv p := by
    rw [hB, Matrix.sub_mulVec, hp2, Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul]
    push_cast
    rfl
  have heigo : (A t + μ • B) *ᵥ cv o = (eo : ℂ) • cv o := by
    rw [Matrix.add_mulVec, ho3, Matrix.smul_mulVec, hBo, smul_zero, add_zero]
  have heigp : (A t + μ • B) *ᵥ cv p = (eo : ℂ) • cv p := by
    rw [Matrix.add_mulVec, hp3, Matrix.smul_mulVec, hBp, ← hμd, ← Complex.coe_smul, smul_smul,
      ← add_smul]
    push_cast
    rfl
  have hnormo : ‖proj1 (cv o) - proj1 φo‖ ≤ ε' := by
    refine le_of_sq_le_sq ?_ hε'pos.le
    exact ho5.trans htM
  have hnormp : ‖proj1 (cv p) - proj1 φp‖ ≤ ε' := by
    refine le_of_sq_le_sq ?_ hε'pos.le
    exact hp5.trans htM
  refine ⟨t, ht, htε, o, p, eo, μ, δ * t ^ 2 / 4, by positivity, ho1, hp1, ho2, hp2, heigo, heigp,
    ?_, hnormo.trans (min_le_left _ _), hnormp.trans (min_le_left _ _), ?_, ?_⟩
  · -- the gap
    set P : Matrix n n ℂ := proj1 φo + proj1 φp with hP
    set Pt : Matrix n n ℂ := proj1 (cv o) + proj1 (cv p) with hPt
    set Q : Matrix n n ℂ := 1 - Pt with hQ
    set X : Matrix n n ℂ := A t + μ • B - eo • (1 : Matrix n n ℂ) with hX
    have hPtPt : Pt * Pt = Pt := two_mul_two hoo hpp hop
    have hPth : Ptᴴ = Pt := two_isHermitian _ _
    have hBh : B.IsHermitian := by
      rw [Matrix.IsHermitian, hB, Matrix.conjTranspose_sub, numOp_isHermitian.eq,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      simp
    have hμBh : IsSelfAdjoint (μ • B) := by
      rw [IsSelfAdjoint, star_smul, star_trivial]
      congr 1
    have hXh : Xᴴ = X := by
      rw [hX, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, (hA t).eq, hBh.eq, star_trivial,
        star_trivial]
    have hXo : X *ᵥ cv o = 0 := by
      rw [hX, Matrix.sub_mulVec, heigo, Matrix.smul_mulVec, Matrix.one_mulVec, Complex.coe_smul,
        sub_self]
    have hXp : X *ᵥ cv p = 0 := by
      rw [hX, Matrix.sub_mulVec, heigp, Matrix.smul_mulVec, Matrix.one_mulVec, Complex.coe_smul,
        sub_self]
    have hXPt : X * Pt = 0 := by
      rw [hPt, Matrix.mul_add, mul_proj1 _ _ hXo, mul_proj1 _ _ hXp, add_zero]
    have hPtX : Pt * X = 0 := by
      have h1 := congrArg Matrix.conjTranspose hXPt
      rwa [Matrix.conjTranspose_mul, hXh, hPth, Matrix.conjTranspose_zero] at h1
    have hQs : star Q = Q := by
      rw [Matrix.star_eq_conjTranspose, hQ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        hPth]
    have hQQ : Q * Q = Q := by
      rw [hQ, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hPtPt]
      simp
    have hQ0 : 0 ≤ Q := by
      have : Q = star Q * Q := by rw [hQs, hQQ]
      rw [this]
      exact star_mul_self_nonneg Q
    have hQXQ : star Q * X * Q = X := by
      rw [hQs, hQ, Matrix.sub_mul, Matrix.one_mul, hPtX, sub_zero, Matrix.mul_sub, Matrix.mul_one,
        hXPt, sub_zero]
    -- the lower bound for `X`
    have hXlow : (δ * t ^ 2) • (1 - P) - (C₄ * t ^ 3) • (1 : Matrix n n ℂ) ≤ X := by
      have h1 := hlow t ht htt₀
      have h2 := hμBh.neg_algebraMap_norm_le_self
      rw [Algebra.algebraMap_eq_smul_one, norm_smul, Real.norm_eq_abs] at h2
      have h3 : 0 ≤ (C₄ * t ^ 3 - C * t ^ 3 - |μ| * ‖B‖ - eo) • (1 : Matrix n n ℂ) := by
        refine smul_nonneg ?_ zero_le_one
        have h4 : |μ| * ‖B‖ ≤ 2 * K * t ^ 3 * ‖B‖ :=
          mul_le_mul_of_nonneg_right hμle (norm_nonneg _)
        have h5 := (le_abs_self eo).trans ho4
        have h6 : C₄ * t ^ 3 = C * t ^ 3 + K * t ^ 3 + 2 * K * t ^ 3 * ‖B‖ := by rw [hC₄]; ring
        linarith
      rw [← sub_nonneg] at h1 h2 ⊢
      refine (add_nonneg (add_nonneg h1 h2) h3).trans_eq ?_
      rw [hX]
      module
    -- the difference of the projections
    have hdiff : Q * P * Q ≤ (1 / 2 : ℝ) • Q := by
      have h1 : Q * P * Q = star Q * (P - Pt) * Q := by
        have h2 : Q * Pt = 0 := by
          rw [hQ, Matrix.sub_mul, Matrix.one_mul, hPtPt, sub_self]
        rw [hQs, Matrix.mul_sub Q P Pt, h2, sub_zero]
      have hsa : IsSelfAdjoint (P - Pt) := by
        rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub, hPth,
          (two_isHermitian φo φp).eq]
      have hn : ‖P - Pt‖ ≤ 1 / 2 := by
        have h2 : P - Pt = -((proj1 (cv o) - proj1 φo) + (proj1 (cv p) - proj1 φp)) := by
          rw [hP, hPt]
          abel
        rw [h2, norm_neg]
        refine (norm_add_le _ _).trans ?_
        have h3 : ε' ≤ 1 / 4 := min_le_right _ _
        linarith
      have h3 : P - Pt ≤ (1 / 2 : ℝ) • 1 := by
        have h4 := hsa.le_algebraMap_norm_self
        rw [Algebra.algebraMap_eq_smul_one] at h4
        exact h4.trans (smul_le_smul_of_nonneg_right hn zero_le_one)
      rw [h1]
      refine (star_left_conjugate_le_conjugate h3 Q).trans_eq ?_
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQs, hQQ]
    have hconj := star_left_conjugate_le_conjugate hXlow Q
    rw [hQXQ] at hconj
    have hexp : star Q * ((δ * t ^ 2) • (1 - P) - (C₄ * t ^ 3) • (1 : Matrix n n ℂ)) * Q =
        (δ * t ^ 2) • (Q - Q * P * Q) - (C₄ * t ^ 3) • Q := by
      rw [hQs]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hQQ]
    rw [hexp] at hconj
    refine le_trans ?_ hconj
    have h4 : 0 ≤ (δ * t ^ 2) • ((1 / 2 : ℝ) • Q - Q * P * Q) :=
      smul_nonneg (by positivity) (sub_nonneg.2 hdiff)
    have h5 : 0 ≤ (δ * t ^ 2 / 4 - C₄ * t ^ 3) • Q := by
      refine smul_nonneg ?_ hQ0
      have h6 : C₄ * t * t ^ 2 ≤ δ / 4 * t ^ 2 :=
        mul_le_mul_of_nonneg_right htC (by positivity)
      nlinarith
    rw [← sub_nonneg]
    refine (add_nonneg h4 h5).trans_eq ?_
    module
  · have h1 : K * t ^ 3 ≤ K * t := mul_le_mul_of_nonneg_left ht3 hKpos.le
    have h2 : 0 < K * t := by positivity
    linarith
  · have h1 : 2 * K * t ^ 3 ≤ 2 * K * t := mul_le_mul_of_nonneg_left ht3 (by positivity)
    linarith

end Sector

end CellRing

end MeissnerFlux
