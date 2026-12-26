-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.OneScaleCell

/-!
# The spectral decomposition of one cell, and the couplings as finite sums
-/

@[expose] public section

namespace MeissnerFlux.OneScale

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

/-! ### Exponentials -/

/-- The exponential of a matrix on eigenvectors. -/
theorem exp_mul_of_eigen {n : Type*} [Fintype n] [DecidableEq n] {A P : Matrix n n ℂ} {z : ℂ}
    (h : A * P = z • P) : NormedSpace.exp A * P = Complex.exp z • P := by
  have hpow : ∀ k : ℕ, A ^ k * P = z ^ k • P := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, h, Matrix.mul_smul, ih, smul_smul, pow_succ,
        mul_comm]
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mul_right P
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const P
  rw [← Complex.exp_eq_exp_ℂ] at h2
  refine h1.unique ?_
  convert h2 using 2 with k
  rw [Matrix.smul_mul, hpow, smul_assoc]

/-- The integral of a product of two sums of decaying exponentials. -/
theorem integral_pair {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {x y : ι → ℂ}
    (hx : ∀ i, lam i = 0 → x i = 0) (hy : ∀ i, lam i = 0 → y i = 0) :
    MeasureTheory.IntegrableOn (fun τ : ℝ => (∑ i, ((Real.exp (-τ * lam i) : ℝ) : ℂ) * x i) *
        ∑ i, ((Real.exp (-τ * lam i) : ℝ) : ℂ) * y i) (Set.Ioi 0) ∧
      ∫ τ in Set.Ioi (0 : ℝ), (∑ i, ((Real.exp (-τ * lam i) : ℝ) : ℂ) * x i) *
        ∑ i, ((Real.exp (-τ * lam i) : ℝ) : ℂ) * y i =
          ∑ i, ∑ k, (((lam i + lam k)⁻¹ : ℝ) : ℂ) * (x i * y k) := by
  have hfun : ∀ τ : ℝ, (∑ i, ((Real.exp (-τ * lam i) : ℝ) : ℂ) * x i) *
      ∑ i, ((Real.exp (-τ * lam i) : ℝ) : ℂ) * y i =
        ∑ i, ∑ k, ((Real.exp (-(lam i + lam k) * τ) : ℝ) : ℂ) * (x i * y k) := by
    intro τ
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    have h1 : Real.exp (-(lam i + lam k) * τ) = Real.exp (-τ * lam i) * Real.exp (-τ * lam k) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h1]
    push_cast
    ring
  have hterm : ∀ i k, MeasureTheory.IntegrableOn (fun τ : ℝ =>
      ((Real.exp (-(lam i + lam k) * τ) : ℝ) : ℂ) * (x i * y k)) (Set.Ioi 0) ∧
      ∫ τ in Set.Ioi (0 : ℝ), ((Real.exp (-(lam i + lam k) * τ) : ℝ) : ℂ) * (x i * y k) =
        (((lam i + lam k)⁻¹ : ℝ) : ℂ) * (x i * y k) := by
    intro i k
    by_cases h0 : lam i = 0 ∨ lam k = 0
    · have hz : x i * y k = 0 := by
        rcases h0 with h0 | h0
        · rw [hx i h0, zero_mul]
        · rw [hy k h0, mul_zero]
      simp [hz]
    · push Not at h0
      have hneg : -(lam i + lam k) < 0 := by
        have h1 := lt_of_le_of_ne (hlam i) (Ne.symm h0.1)
        have h2 := hlam k
        linarith
      have h1 : MeasureTheory.IntegrableOn
          (fun τ : ℝ => ((Real.exp (-(lam i + lam k) * τ) : ℝ) : ℂ)) (Set.Ioi 0) :=
        (integrableOn_exp_mul_Ioi hneg 0).ofReal
      refine ⟨h1.mul_const _, ?_⟩
      have h2 : ∫ τ in Set.Ioi (0 : ℝ), ((Real.exp (-(lam i + lam k) * τ) : ℝ) : ℂ) =
          ((∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(lam i + lam k) * τ) : ℝ) : ℂ) :=
        integral_complex_ofReal
      rw [MeasureTheory.integral_mul_const, h2, integral_exp_mul_Ioi hneg 0]
      congr 2
      rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  simp only [hfun]
  refine ⟨MeasureTheory.integrable_finsetSum _ fun i _ =>
    MeasureTheory.integrable_finsetSum _ fun k _ => (hterm i k).1, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ fun i _ =>
    MeasureTheory.integrable_finsetSum _ fun k _ => (hterm i k).1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun k _ => (hterm i k).1]
  exact Finset.sum_congr rfl fun k _ => (hterm i k).2

variable {C : Type} [Fintype C] {S : CellData C} (G : GoodCell S)

/-! ### The spectral decomposition -/

private lemma eq_proj_mul {P : CellOp C} (h : G.h₀ * P = 0) : G.proj * P = P := by
  have h1 := (h₀_gap G).conjTranspose_mul_mul_same P
  have h2 : Pᴴ * (G.h₀ - (G.g₀ : ℂ) • (1 - G.proj)) * P =
      -((G.g₀ : ℂ) • (((1 - G.proj) * P)ᴴ * ((1 - G.proj) * P))) := by
    have h3 : ((1 - G.proj) * P)ᴴ * ((1 - G.proj) * P) = Pᴴ * ((1 - G.proj) * P) := by
      rw [Matrix.conjTranspose_mul, one_sub_proj_adjoint, Matrix.mul_assoc,
        ← Matrix.mul_assoc (1 - G.proj) (1 - G.proj), one_sub_proj_sq]
    rw [h3, Matrix.mul_assoc, Matrix.sub_mul, h, zero_sub, Matrix.smul_mul, Matrix.mul_neg,
      Matrix.mul_smul]
  rw [h2] at h1
  have h4 := h1.trace_nonneg
  rw [Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul] at h4
  have h5 := (Matrix.posSemidef_conjTranspose_mul_self ((1 - G.proj) * P)).trace_nonneg
  have hg : (0 : ℂ) < (G.g₀ : ℂ) := by exact_mod_cast G.g₀_pos
  have h6 : (((1 - G.proj) * P)ᴴ * ((1 - G.proj) * P)).trace = 0 := by
    have h7 : (G.g₀ : ℂ) * (((1 - G.proj) * P)ᴴ * ((1 - G.proj) * P)).trace = 0 :=
      le_antisymm (neg_nonneg.1 h4) (mul_nonneg hg.le h5)
    exact (mul_eq_zero.1 h7).resolve_left hg.ne'
  have h8 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h6
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h8
  exact h8.symm

theorem exists_spectral : ∃ (lam : Finset (Mode 0 1 C) → ℝ) (P : Finset (Mode 0 1 C) → CellOp C),
    (∀ i, 0 ≤ lam i) ∧ ∑ i, P i = 1 ∧ (∀ i, G.h₀ * P i = (lam i : ℂ) • P i) ∧
      ∀ i, IsEvenOp (P i) := by
  have hH := h₀_isHermitian G
  let U : CellOp C := (hH.eigenvectorUnitary : CellOp C)
  have hU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2)
  have hU' : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff.1 hH.eigenvectorUnitary.2)
  have hspec : G.h₀ = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Mode 0 1 C) → CellOp C,
      ∀ i, Q i = U * Matrix.single i i 1 * Uᴴ := ⟨_, fun _ => rfl⟩
  have hQ1 : ∑ i, Q i = 1 := by
    have h1 : ∑ i, Matrix.single i i (1 : ℂ) = (1 : CellOp C) := by
      ext s t
      rw [Matrix.sum_apply]
      by_cases hst : s = t
      · subst hst
        simp [Matrix.single_apply]
      · rw [Matrix.one_apply_ne hst]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Matrix.single_apply, ite_eq_right]
        rintro ⟨rfl, rfl⟩
        exact hst rfl
    simp only [hQ]
    rw [← Finset.sum_mul, ← Finset.mul_sum, h1, Matrix.mul_one, hU']
  have hQ2 : ∀ i, G.h₀ * Q i = (hH.eigenvalues i : ℂ) • Q i := by
    intro i
    have h1 : Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Matrix.single i i (1 : ℂ) =
        (hH.eigenvalues i : ℂ) • Matrix.single i i (1 : ℂ) := by
      ext s t
      rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      by_cases hs : i = s
      · subst hs
        rfl
      · simp [hs]
    calc G.h₀ * Q i = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) *
          Matrix.single i i 1 * Uᴴ := by
            conv_lhs => rw [hspec]
            simp only [hQ, Matrix.mul_assoc]
      _ = _ := by
            rw [hQ, hU, Matrix.mul_one, Matrix.mul_assoc U, h1, Matrix.mul_smul, Matrix.smul_mul]
  have hpar := h₀_even G
  have hcomm : G.h₀ * parity _ = parity _ * G.h₀ := by
    calc G.h₀ * parity _ = parity _ * G.h₀ * parity _ * parity _ := by rw [hpar]
      _ = parity _ * G.h₀ := by rw [Matrix.mul_assoc, parity_mul_parity, Matrix.mul_one]
  refine ⟨hH.eigenvalues, fun i => (1 / 2 : ℂ) • (Q i + parity _ * Q i * parity _),
    fun i => (h₀_posSemidef G).eigenvalues_nonneg i, ?_, fun i => ?_, fun i => ?_⟩
  · rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hQ1,
      Matrix.mul_one, parity_mul_parity, ← two_smul ℂ, smul_smul]
    norm_num
  · rw [Matrix.mul_smul, Matrix.mul_add, hQ2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm,
      Matrix.mul_assoc (parity _) G.h₀, hQ2, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
      smul_comm]
  · refine IsEvenOp.smul _ ?_
    unfold IsEvenOp
    rw [Matrix.mul_add, Matrix.add_mul]
    have h1 : parity _ * (parity _ * Q i * parity _) * parity _ = Q i := by
      calc _ = (parity _ * parity _) * Q i * (parity _ * parity _) := by
            simp only [Matrix.mul_assoc]
        _ = Q i := by rw [parity_mul_parity, Matrix.one_mul, Matrix.mul_one]
    rw [h1, add_comm]

/-- The eigenvalues of `𝔥 - E₀`. -/
noncomputable def lam : Finset (Mode 0 1 C) → ℝ := (exists_spectral G).choose

/-- The spectral projections (their even parts). -/
noncomputable def spec : Finset (Mode 0 1 C) → CellOp C := (exists_spectral G).choose_spec.choose

theorem lam_nonneg (i) : 0 ≤ lam G i := (exists_spectral G).choose_spec.choose_spec.1 i

theorem sum_spec : ∑ i, spec G i = 1 := (exists_spectral G).choose_spec.choose_spec.2.1

theorem h₀_mul_spec (i) : G.h₀ * spec G i = (lam G i : ℂ) • spec G i :=
  (exists_spectral G).choose_spec.choose_spec.2.2.1 i

theorem spec_even (i) : IsEvenOp (spec G i) := (exists_spectral G).choose_spec.choose_spec.2.2.2 i

theorem spec_of_lam_zero {i} (h : lam G i = 0) : G.proj * spec G i = spec G i := by
  refine eq_proj_mul G ?_
  rw [h₀_mul_spec, h]
  simp

theorem heat_eq (τ : ℝ) :
    heat G.h₀ τ = ∑ i, ((Real.exp (-τ * lam G i) : ℝ) : ℂ) • spec G i := by
  have h1 : ∀ i, heat G.h₀ τ * spec G i = ((Real.exp (-τ * lam G i) : ℝ) : ℂ) • spec G i := by
    intro i
    unfold heat
    rw [exp_mul_of_eigen (z := (-τ : ℂ) * lam G i)]
    · push_cast
      rfl
    · rw [Matrix.smul_mul, h₀_mul_spec, smul_smul]
  calc heat G.h₀ τ = heat G.h₀ τ * ∑ i, spec G i := by rw [sum_spec, Matrix.mul_one]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => h1 i

/-! ### The letters -/

/-- The index of a creation operator (`true`) or an annihilation operator (`false`). -/
abbrev LIdx (C : Type) : Type := Mode 0 1 C × Bool

/-- The operator of an index. -/
noncomputable def lett (q : LIdx C) : CellOp C := if q.2 then cre q.1 else ann q.1

/-- The sign `+1` of a creation operator, `-1` of an annihilation operator. -/
def lsg (q : LIdx C) : ℂ := if q.2 then 1 else -1

theorem lett_odd (q : LIdx C) : IsOddOp (lett q) := by
  unfold lett
  split_ifs
  · exact isOddOp_cre _
  · exact isOddOp_ann _

theorem num_comm_lett (q : LIdx C) :
    cellNum C * lett q = lett q * cellNum C + lsg q • lett q := by
  unfold lett lsg
  split_ifs
  · exact num_comm_cre _
  · exact num_comm_ann _

theorem lett_map_conj (q : LIdx C) : (lett q).map (starRingEnd ℂ) = lett q := by
  unfold lett
  split_ifs
  · have h := Matrix.conjTranspose_map (A := ann q.1) (starRingEnd ℂ) fun z => rfl
    rw [ann_map_conj] at h
    exact h
  · exact ann_map_conj _

theorem cellNum_commute_heat (τ : ℝ) : Commute (cellNum C) (heat G.h₀ τ) := by
  unfold heat
  exact ((cellNum_commute_h₀ G).smul_right _).exp_right

theorem h₀_map_conj : (G.h₀).map (starRingEnd ℂ) = G.h₀ := by
  let F : CellOp C →+* CellOp C := (starRingEnd ℂ).mapMatrix
  have hF : ∀ X : CellOp C, F X = X.map (starRingEnd ℂ) := fun _ => rfl
  have hsm : ∀ (r : ℝ) (X : CellOp C), F ((r : ℂ) • X) = (r : ℂ) • F X := by
    intro r X
    ext s t
    simp [hF]
  have hl : ∀ l : Letter C, F (singleCell l) = singleCell l := by
    intro l
    exact lett_map_conj ((⟨0, l.1, l.2.1⟩, l.2.2) : LIdx C)
  have hham : F (cellMatrix S) = cellMatrix S := by
    unfold cellMatrix CellPoly.eval Finsupp.sum
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    change F (S.ham w • (w.map singleCell).prod) = S.ham w • (w.map singleCell).prod
    rw [real_smul_op, hsm, map_list_prod, List.map_map]
    congr 3
    funext l
    exact hl l
  rw [← hF]
  unfold GoodCell.h₀
  rw [map_sub, hham, hsm, map_one]

theorem heat_map_conj (τ : ℝ) : (heat G.h₀ τ).map (starRingEnd ℂ) = heat G.h₀ τ := by
  let _ : NormedAlgebra ℚ (CellOp C) := NormedAlgebra.restrictScalars ℚ ℂ _
  let F : CellOp C →+* CellOp C := (starRingEnd ℂ).mapMatrix
  have hF : Continuous F := by
    refine continuous_matrix fun s t => ?_
    exact Complex.continuous_conj.comp (continuous_id.matrix_elem s t)
  have h1 : F ((-τ : ℂ) • G.h₀) = (-τ : ℂ) • G.h₀ := by
    have h2 := h₀_map_conj G
    ext s t
    have h3 := congrFun (congrFun h2 s) t
    simp only [Matrix.map_apply] at h3
    simp [F, h3]
  unfold heat
  have h4 := NormedSpace.map_exp F hF ((-τ : ℂ) • G.h₀)
  rw [h1] at h4
  exact h4

theorem heat_adjoint (τ : ℝ) : (heat G.h₀ τ)ᴴ = heat G.h₀ τ := by
  unfold heat
  have h := (IsHermitian.real_smul_complex (h₀_isHermitian G) (-τ)).exp
  rw [Complex.ofReal_neg] at h
  exact h.eq

/-- The matrix element of `ℓ' e^{-τh} ℓ`. -/
noncomputable def fs (q' q : LIdx C) (r s : Bool) (τ : ℝ) : ℂ :=
  matElt (vec G r) (lett q' * heat G.h₀ τ * lett q) (vec G s)

/-- The matrix element of `ℓ' P_i ℓ`. -/
noncomputable def sp (q' q : LIdx C) (r s : Bool) (i : Finset (Mode 0 1 C)) : ℂ :=
  matElt (vec G r) (lett q' * spec G i * lett q) (vec G s)

theorem fs_eq (q' q : LIdx C) (r s : Bool) (τ : ℝ) :
    fs G q' q r s τ = ∑ i, ((Real.exp (-τ * lam G i) : ℝ) : ℂ) * sp G q' q r s i := by
  unfold fs sp
  simp only [matElt_mul_munit, heat_eq, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem sp_eq_zero (q' q : LIdx C) (r s : Bool) (i : Finset (Mode 0 1 C)) (h : lam G i = 0) :
    sp G q' q r s i = 0 := by
  unfold sp
  rw [matElt_mul_munit, ← spec_of_lam_zero G h, ← munit_mul_proj]
  have h1 : munit G s r * G.proj * (lett q' * (G.proj * spec G i) * lett q) =
      munit G s r * (G.proj * lett q' * G.proj) * (spec G i * lett q) := by
    simp only [Matrix.mul_assoc]
  rw [h1, proj_odd_proj G (lett_odd q')]
  simp

/-- The sum over the spectrum that belongs to a pair of letters. -/
noncomputable def wsum (q' q : LIdx C) (r s r' s' : Bool) : ℂ :=
  ∑ i, ∑ k, (((lam G i + lam G k)⁻¹ : ℝ) : ℂ) * (sp G q' q r s i * sp G q' q r' s' k)

theorem fs_integrable (q' q : LIdx C) (r s r' s' : Bool) :
    MeasureTheory.IntegrableOn (fun τ : ℝ => fs G q' q r s τ * fs G q' q r' s' τ) (Set.Ioi 0) := by
  simp only [fs_eq]
  exact (integral_pair (lam_nonneg G) (sp_eq_zero G q' q r s) (sp_eq_zero G q' q r' s')).1

theorem wsum_eq (q' q : LIdx C) (r s r' s' : Bool) :
    wsum G q' q r s r' s' = ∫ τ in Set.Ioi (0 : ℝ), fs G q' q r s τ * fs G q' q r' s' τ := by
  simp only [fs_eq]
  exact (integral_pair (lam_nonneg G) (sp_eq_zero G q' q r s) (sp_eq_zero G q' q r' s')).2.symm

theorem fs_real (q' q : LIdx C) (r s : Bool) (τ : ℝ) :
    fs G q' q r s τ = ((fs G q' q r s τ).re : ℂ) := by
  have h1 : (lett q' * heat G.h₀ τ * lett q).map (starRingEnd ℂ) =
      lett q' * heat G.h₀ τ * lett q := by
    rw [Matrix.map_mul, Matrix.map_mul, lett_map_conj, lett_map_conj, heat_map_conj]
  refine (Complex.conj_eq_iff_re.1 ?_).symm
  unfold fs matElt
  rw [dotProduct, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, Matrix.mulVec, dotProduct, map_sum]
  congr 1
  · exact Complex.conj_ofReal _
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul]
    congr 1
    · exact congrFun (congrFun h1 a) b
    · exact Complex.conj_ofReal _

/-- The adjoint exchanges the letters. -/
theorem fs_swap (a' a : Mode 0 1 C) (b' b r s : Bool) (τ : ℝ) :
    fs G (a', b') (a, b) r s τ = fs G (a, !b) (a', !b') s r τ := by
  have hl : ∀ (a : Mode 0 1 C) (b : Bool), (lett (a, b))ᴴ = lett (a, !b) := by
    intro a b
    cases b
    · rfl
    · exact Matrix.conjTranspose_conjTranspose _
  have h1 : star (fs G (a', b') (a, b) r s τ) = fs G (a, !b) (a', !b') s r τ := by
    unfold fs
    rw [matElt_mul_munit, matElt_mul_munit, ← Matrix.trace_conjTranspose,
      Matrix.conjTranspose_mul, munit_adjoint, Matrix.trace_mul_comm, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hl, hl, heat_adjoint, Matrix.mul_assoc (lett (a, !b))]
  rw [← h1, fs_real]
  exact (Complex.conj_ofReal _).symm

theorem fs_select (q' q : LIdx C) {r s : Bool} (h : num C r - num C s ≠ lsg q' + lsg q) (τ : ℝ) :
    fs G q' q r s τ = 0 := by
  refine matElt_eq_zero G ?_ h
  have h1 : cellNum C * heat G.h₀ τ = heat G.h₀ τ * cellNum C := cellNum_commute_heat G τ
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, num_comm_lett, Matrix.add_mul, Matrix.add_mul,
    Matrix.mul_assoc (lett q') (cellNum C), h1, Matrix.mul_assoc (lett q') (heat _ _ * _),
    Matrix.mul_assoc (heat _ _) (cellNum C), num_comm_lett]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  module

/-- The change of the number of electrons, for a matrix unit and for a letter. -/
def dnum (r s : Bool) : ℤ := (if r then 2 else 0) - if s then 2 else 0

/-- The sign of a letter. -/
def bsg (b : Bool) : ℤ := if b then 1 else -1

private lemma num_sub (r s : Bool) : num C r - num C s = ((dnum r s : ℤ) : ℂ) := by
  cases r <;> cases s <;> simp [num, dnum]

private lemma lsg_eq (q : LIdx C) : lsg q = ((bsg q.2 : ℤ) : ℂ) := by
  unfold lsg bsg
  split_ifs <;> simp

theorem wsum_eq_zero (a' a : Mode 0 1 C) {b' b r s r' s' : Bool}
    (h : dnum r s ≠ bsg b' + bsg b ∨ dnum r' s' ≠ bsg b' + bsg b) :
    wsum G (a', b') (a, b) r s r' s' = 0 := by
  have key : ∀ {r s : Bool}, dnum r s ≠ bsg b' + bsg b → ∀ τ, fs G (a', b') (a, b) r s τ = 0 := by
    intro r s h τ
    refine fs_select G _ _ ?_ τ
    rw [num_sub, lsg_eq, lsg_eq]
    exact_mod_cast h
  rw [wsum_eq]
  rcases h with h | h <;> simp [key h]

theorem wsum_swap (a' a : Mode 0 1 C) (b' b r s r' s' : Bool) :
    wsum G (a', b') (a, b) r s r' s' = wsum G (a, !b) (a', !b') s r s' r' := by
  rw [wsum_eq, wsum_eq]
  simp only [fs_swap G a' a]

theorem u_eq : (G.u : ℂ) =
    ∑ a : Mode 0 1 C, ∑ a' : Mode 0 1 C, wsum G (a', false) (a, false) false true false true := by
  have h1 : G.u = ∫ τ in Set.Ioi (0 : ℝ), ∑ a : Mode 0 1 C, ∑ a' : Mode 0 1 C,
      (fs G (a', false) (a, false) false true τ).re ^ 2 := rfl
  have h2 : ∀ (a a' : Mode 0 1 C) (τ : ℝ),
      (((fs G (a', false) (a, false) false true τ).re ^ 2 : ℝ) : ℂ) =
        fs G (a', false) (a, false) false true τ * fs G (a', false) (a, false) false true τ := by
    intro a a' τ
    conv_rhs => rw [fs_real]
    push_cast
    ring
  rw [h1, ← integral_complex_ofReal]
  simp only [Complex.ofReal_sum, h2, wsum_eq]
  rw [MeasureTheory.integral_finsetSum _ fun a _ =>
    MeasureTheory.integrable_finsetSum _ fun a' _ => fs_integrable G _ _ _ _ _ _]
  exact Finset.sum_congr rfl fun a _ =>
    MeasureTheory.integral_finsetSum _ fun a' _ => fs_integrable G _ _ _ _ _ _

theorem coupK_eq (r s : Bool) : (coupK G.h₀ (vec G r) (vec G s) : ℂ) =
    ∑ a : Mode 0 1 C, ∑ a' : Mode 0 1 C, (wsum G (a', true) (a, false) r r s s +
      wsum G (a', false) (a, true) r r s s) := by
  have h1 : coupK G.h₀ (vec G r) (vec G s) = ∫ τ in Set.Ioi (0 : ℝ),
      ∑ a : Mode 0 1 C, ∑ a' : Mode 0 1 C,
        ((fs G (a', true) (a, false) r r τ).re * (fs G (a', true) (a, false) s s τ).re +
          (fs G (a', false) (a, true) r r τ).re * (fs G (a', false) (a, true) s s τ).re) := rfl
  have h2 : ∀ (q' q : LIdx C) (τ : ℝ),
      ((fs G q' q r r τ).re : ℂ) * ((fs G q' q s s τ).re : ℂ) =
        fs G q' q r r τ * fs G q' q s s τ := by
    intro q' q τ
    rw [← fs_real, ← fs_real]
  have h3 : ∀ a a' : Mode 0 1 C, MeasureTheory.IntegrableOn (fun τ : ℝ =>
      fs G (a', true) (a, false) r r τ * fs G (a', true) (a, false) s s τ +
        fs G (a', false) (a, true) r r τ * fs G (a', false) (a, true) s s τ) (Set.Ioi 0) :=
    fun a a' => (fs_integrable G _ _ _ _ _ _).add (fs_integrable G _ _ _ _ _ _)
  rw [h1, ← integral_complex_ofReal]
  simp only [Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul, h2, wsum_eq]
  rw [MeasureTheory.integral_finsetSum _ fun a _ =>
    MeasureTheory.integrable_finsetSum _ fun a' _ => h3 a a']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun a' _ => h3 a a']
  exact Finset.sum_congr rfl fun a' _ =>
    MeasureTheory.integral_add (fs_integrable G _ _ _ _ _ _) (fs_integrable G _ _ _ _ _ _)

/-- The coefficients of the effective interaction. -/
noncomputable def cpl (r s r' s' : Bool) : ℂ :=
  if r = s then (if r' = s' then -(coupK G.h₀ (vec G r) (vec G r') : ℂ) else 0)
  else if r' = r ∧ s' = s then (G.u : ℂ) else 0

theorem coup_sum (r s r' s' : Bool) :
    ∑ q' : LIdx C, ∑ q : LIdx C, lsg q' * lsg q * wsum G q' q r s r' s' = cpl G r s r' s' := by
  have expand : ∀ F : LIdx C → LIdx C → ℂ, ∑ q' : LIdx C, ∑ q : LIdx C, F q' q =
      ∑ a : Mode 0 1 C, ∑ a' : Mode 0 1 C, (F (a', true) (a, true) + F (a', true) (a, false) +
        F (a', false) (a, true) + F (a', false) (a, false)) := by
    intro F
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    ring
  have ht : ∀ a : Mode 0 1 C, lsg (a, true) = 1 := fun _ => rfl
  have hf : ∀ a : Mode 0 1 C, lsg (a, false) = -1 := fun _ => rfl
  have hu : ∑ a : Mode 0 1 C, ∑ a' : Mode 0 1 C, wsum G (a', true) (a, true) true false true false =
      G.u := by
    rw [u_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    exact wsum_swap G a a' true true true false true false
  rw [expand]
  simp only [ht, hf]
  cases r <;> cases s <;> cases r' <;> cases s' <;>
    simp +decide only [wsum_eq_zero, cpl, coupK_eq, ne_eq, mul_zero, zero_add, add_zero,
      ite_true, ite_false, Finset.sum_const_zero, one_mul, mul_one, mul_neg, neg_mul, neg_neg,
      ← Finset.sum_neg_distrib, neg_add, and_true, and_false]
  · exact (u_eq G).symm
  · exact hu

end MeissnerFlux.OneScale
