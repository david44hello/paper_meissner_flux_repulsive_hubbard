-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Integrals of products of two correlation functions

For a real symmetric matrix `K` and two families `X`, `Y` of vectors the integral over `τ > 0` of
`∑ ⟨X a', e^{-τK} X a⟩ ⟨Y a', e^{-τK} Y a⟩` is estimated from above and from below.
-/

@[expose] public section

namespace MeissnerFlux.RingModel

open scoped Matrix
open MeasureTheory

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- The matrix `e^{-τK}`. -/
noncomputable def rheat (K : Matrix n n ℝ) (τ : ℝ) : Matrix n n ℝ := NormedSpace.exp ((-τ) • K)

/-- The sum over `a`, `a'` of the products of the matrix elements of `A` and `B`. -/
def gramSum (A B : Matrix n n ℝ) (X Y : ι → n → ℝ) : ℝ :=
  ∑ a, ∑ a', (X a' ⬝ᵥ A *ᵥ X a) * (Y a' ⬝ᵥ B *ᵥ Y a)

/-! ### Diagonalization -/

theorem exists_diag {K : Matrix n n ℝ} (hK : Kᵀ = K) : ∃ (Q : Matrix n n ℝ) (ε : n → ℝ),
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ K = Q * Matrix.diagonal ε * Qᵀ := by
  have hH : K.IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hK]
  refine ⟨(hH.eigenvectorUnitary : Matrix n n ℝ), hH.eigenvalues, ?_, ?_, ?_⟩
  · have key := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at key
  · have key := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at key
    exact mul_eq_one_comm.1 key
  · have key := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at key
    exact key

theorem rheat_diag {K Q : Matrix n n ℝ} {ε : n → ℝ} (hQ : Q * Qᵀ = 1)
    (hK : K = Q * Matrix.diagonal ε * Qᵀ) (τ : ℝ) :
    rheat K τ = Q * Matrix.diagonal (fun j => Real.exp (-(ε j * τ))) * Qᵀ := by
  have hinv : Q⁻¹ = Qᵀ := Matrix.inv_eq_right_inv hQ
  have hunit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).2 (Matrix.isUnit_det_of_right_inverse hQ)
  have hsmul : (-τ) • K = Q * Matrix.diagonal (fun j => -(ε j * τ)) * Q⁻¹ := by
    have hdiag : Matrix.diagonal (fun j => -(ε j * τ)) = (-τ) • Matrix.diagonal ε := by
      rw [← Matrix.diagonal_smul]
      congr 1
      funext j
      simp [mul_comm]
    rw [hK, hinv, hdiag, Matrix.mul_smul, Matrix.smul_mul]
  rw [rheat, hsmul, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hinv]
  congr 3
  funext j
  rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]

theorem dot_diag (Q : Matrix n n ℝ) (d : n → ℝ) (x y : n → ℝ) :
    x ⬝ᵥ (Q * Matrix.diagonal d * Qᵀ) *ᵥ y = ∑ j, d j * ((Qᵀ *ᵥ x) j * (Qᵀ *ᵥ y) j) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- The weights of the pairs of eigenvectors. -/
def weight (Q : Matrix n n ℝ) (X Y : ι → n → ℝ) (jk : n × n) : ℝ :=
  (∑ a, (Qᵀ *ᵥ X a) jk.1 * (Qᵀ *ᵥ Y a) jk.2) ^ 2

theorem gramSum_diag (Q : Matrix n n ℝ) (d e : n → ℝ) (X Y : ι → n → ℝ) :
    gramSum (Q * Matrix.diagonal d * Qᵀ) (Q * Matrix.diagonal e * Qᵀ) X Y =
      ∑ jk : n × n, weight Q X Y jk * (d jk.1 * e jk.2) := by
  unfold gramSum weight
  simp only [dot_diag]
  have hright : ∀ jk : n × n, (∑ a, (Qᵀ *ᵥ X a) jk.1 * (Qᵀ *ᵥ Y a) jk.2) ^ 2 * (d jk.1 * e jk.2) =
      ∑ a, ∑ a', (d jk.1 * ((Qᵀ *ᵥ X a') jk.1 * (Qᵀ *ᵥ X a) jk.1)) *
        (e jk.2 * ((Qᵀ *ᵥ Y a') jk.2 * (Qᵀ *ᵥ Y a) jk.2)) := by
    intro jk
    rw [pow_two, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a' _ => by ring
  simp only [hright]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]

/-! ### Sums of exponentials -/

section Exponentials

variable {κ : Type*} [Fintype κ] {w e : κ → ℝ} {c : ℝ}

omit [Fintype κ] in
theorem integrable_term (hc : 0 < c) (he : ∀ i, w i ≠ 0 → c ≤ e i) (i : κ) :
    IntegrableOn (fun τ : ℝ => w i * Real.exp (-(e i * τ))) (Set.Ioi 0) := by
  by_cases hi : w i = 0
  · simp [hi]
  · have hpos : 0 < e i := hc.trans_le (he i hi)
    have key := (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hpos) 0).const_mul (w i)
    simpa [IntegrableOn, neg_mul] using key

omit [Fintype κ] in
theorem integral_term (hc : 0 < c) (he : ∀ i, w i ≠ 0 → c ≤ e i) (i : κ) :
    ∫ τ in Set.Ioi (0 : ℝ), w i * Real.exp (-(e i * τ)) = w i / e i := by
  by_cases hi : w i = 0
  · simp [hi]
  · have hpos : 0 < e i := hc.trans_le (he i hi)
    rw [integral_const_mul]
    have key := integral_exp_mul_Ioi (neg_lt_zero.2 hpos) 0
    simp only [neg_mul, mul_zero, Real.exp_zero, neg_div_neg_eq] at key
    rw [key, mul_one_div]

theorem integral_expSum (hc : 0 < c) (he : ∀ i, w i ≠ 0 → c ≤ e i) :
    ∫ τ in Set.Ioi (0 : ℝ), ∑ i, w i * Real.exp (-(e i * τ)) = ∑ i, w i / e i := by
  rw [integral_finsetSum _ fun i _ => integrable_term hc he i]
  exact Finset.sum_congr rfl fun i _ => integral_term hc he i

theorem integrable_expSum (hc : 0 < c) (he : ∀ i, w i ≠ 0 → c ≤ e i) :
    IntegrableOn (fun τ : ℝ => ∑ i, w i * Real.exp (-(e i * τ))) (Set.Ioi 0) :=
  integrable_finsetSum _ fun i _ => integrable_term hc he i

theorem expSum_le (hw : ∀ i, 0 ≤ w i) (hc : 0 < c) (he : ∀ i, w i ≠ 0 → c ≤ e i) :
    ∑ i, w i / e i ≤ (∑ i, w i) / c := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  · exact div_le_div_of_nonneg_left (hw i) hc (he i hi)

theorem le_expSum (hw : ∀ i, 0 ≤ w i) (hc : 0 < c) (he : ∀ i, w i ≠ 0 → c ≤ e i) {m : ℝ}
    (hm : 0 < m) : 2 / m * ∑ i, w i - (∑ i, w i * e i) / m ^ 2 ≤ ∑ i, w i / e i := by
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  · have hpos : 0 < e i := hc.trans_le (he i hi)
    have key : w i / e i - (2 / m * w i - w i * e i / m ^ 2) =
        w i * (m - e i) ^ 2 / (e i * m ^ 2) := by
      field_simp
      ring
    have hnonneg : 0 ≤ w i * (m - e i) ^ 2 / (e i * m ^ 2) := by
      have := hw i
      positivity
    linarith

end Exponentials

/-! ### Lower bounds for the eigenvalues that occur -/

/-- The vector `x` has only components with `num s = k`. -/
def Supp (num : n → ℕ) (k : ℕ) (x : n → ℝ) : Prop := ∀ s, num s ≠ k → x s = 0

theorem le_eigenvalue {K Q : Matrix n n ℝ} {ε : n → ℝ} {num : n → ℕ} {k : ℕ} {c : ℝ}
    (hQ : Qᵀ * Q = 1) (hK : K = Q * Matrix.diagonal ε * Qᵀ)
    (hnum : ∀ s t, num s ≠ num t → K s t = 0)
    (hlow : ∀ z, Supp num k z → c * (z ⬝ᵥ z) ≤ z ⬝ᵥ K *ᵥ z)
    {x : n → ℝ} (hx : Supp num k x) {j : n} (hj : (Qᵀ *ᵥ x) j ≠ 0) : c ≤ ε j := by
  have hKQ : K * Q = Q * Matrix.diagonal ε := by
    rw [hK, Matrix.mul_assoc, hQ, Matrix.mul_one]
  let z : n → ℝ := fun s => if num s = k then Q s j else 0
  have hz : Supp num k z := fun s hs => ite_eq_right hs
  have hKz : K *ᵥ z = ε j • z := by
    funext s
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    by_cases hs : num s = k
    · have hentry := congrFun (congrFun hKQ s) j
      rw [Matrix.mul_apply, Matrix.mul_diagonal] at hentry
      have hzs : z s = Q s j := ite_eq_left hs
      rw [hzs, mul_comm, ← hentry]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : num t = k
      · rw [show z t = Q t j from ite_eq_left ht]
      · rw [hnum s t fun h => ht (h ▸ hs), zero_mul, zero_mul]
    · rw [hz s hs, mul_zero]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases ht : num t = k
      · rw [hnum s t fun h => hs (h.trans ht), zero_mul]
      · rw [hz t ht, mul_zero]
  have hoverlap : (Qᵀ *ᵥ x) j = ∑ s, x s * z s := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : num s = k
    · rw [show z s = Q s j from ite_eq_left hs, Matrix.transpose_apply, mul_comm]
    · rw [hx s hs, mul_zero, zero_mul]
  have hzpos : 0 < z ⬝ᵥ z := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun s _ => mul_self_nonneg (z s)) fun hzero => hj ?_
    have hz0 : z = 0 := dotProduct_self_eq_zero.1 hzero.symm
    rw [hoverlap, hz0]
    simp
  have key := hlow z hz
  rw [hKz, dotProduct_smul, smul_eq_mul] at key
  exact le_of_mul_le_mul_right key hzpos

/-! ### The estimates -/

variable {K : Matrix n n ℝ} {X Y : ι → n → ℝ} {num : n → ℕ} {k l : ℕ} {c c' : ℝ}

/-- The integral of the correlation functions, for families of vectors in two sectors with
known lower bounds `c`, `c'` of the energies. -/
theorem integral_gramSum (hK : Kᵀ = K) (hnum : ∀ s t, num s ≠ num t → K s t = 0)
    (hX : ∀ a, Supp num k (X a)) (hY : ∀ a, Supp num l (Y a))
    (hlow : ∀ z, Supp num k z → c * (z ⬝ᵥ z) ≤ z ⬝ᵥ K *ᵥ z)
    (hlow' : ∀ z, Supp num l z → c' * (z ⬝ᵥ z) ≤ z ⬝ᵥ K *ᵥ z) (hc : 0 < c + c') :
    IntegrableOn (fun τ => gramSum (rheat K τ) (rheat K τ) X Y) (Set.Ioi 0) ∧
    ∫ τ in Set.Ioi (0 : ℝ), gramSum (rheat K τ) (rheat K τ) X Y ≤ gramSum 1 1 X Y / (c + c') ∧
    ∀ m, 0 < m → 2 / m * gramSum 1 1 X Y - (gramSum K 1 X Y + gramSum 1 K X Y) / m ^ 2 ≤
      ∫ τ in Set.Ioi (0 : ℝ), gramSum (rheat K τ) (rheat K τ) X Y := by
  obtain ⟨Q, ε, hQ, hQ', hdiag⟩ := exists_diag hK
  have hone : (1 : Matrix n n ℝ) = Q * Matrix.diagonal (fun _ => 1) * Qᵀ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hQ']
  let en : n × n → ℝ := fun jk => ε jk.1 + ε jk.2
  have hheat : (fun τ => gramSum (rheat K τ) (rheat K τ) X Y) =
      fun τ => ∑ jk, weight Q X Y jk * Real.exp (-(en jk * τ)) := by
    funext τ
    rw [rheat_diag hQ' hdiag, gramSum_diag]
    refine Finset.sum_congr rfl fun jk _ => ?_
    rw [← Real.exp_add]
    congr 2
    ring
  have hzero : gramSum 1 1 X Y = ∑ jk, weight Q X Y jk := by
    rw [hone, gramSum_diag]
    simp
  have hfirst : gramSum K 1 X Y + gramSum 1 K X Y = ∑ jk, weight Q X Y jk * en jk := by
    rw [hone, hdiag, gramSum_diag, gramSum_diag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun jk _ => ?_
    ring
  have hw : ∀ jk, 0 ≤ weight Q X Y jk := fun jk => sq_nonneg _
  have hen : ∀ jk, weight Q X Y jk ≠ 0 → c + c' ≤ en jk := by
    intro jk hjk
    have hsum : ∑ a, (Qᵀ *ᵥ X a) jk.1 * (Qᵀ *ᵥ Y a) jk.2 ≠ 0 := fun h => hjk (by
      rw [weight, h]
      norm_num)
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact add_le_add (le_eigenvalue hQ hdiag hnum hlow (hX a) (left_ne_zero_of_mul ha))
      (le_eigenvalue hQ hdiag hnum hlow' (hY a) (right_ne_zero_of_mul ha))
  rw [hheat, hzero, hfirst]
  refine ⟨integrable_expSum hc hen, ?_, fun m hm => ?_⟩
  · rw [integral_expSum hc hen]
    exact expSum_le hw hc hen
  · rw [integral_expSum hc hen]
    exact le_expSum hw hc hen hm

end MeissnerFlux.RingModel
