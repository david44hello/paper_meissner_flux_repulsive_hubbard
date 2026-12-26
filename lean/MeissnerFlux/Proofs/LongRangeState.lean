-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.PairNumber

/-!
# Means over the cells of even local operators (Section 9)
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

/-! ### The seminorm `⟨X† X⟩^{1/2}` of a state -/

section Seminorm

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {H : Matrix n n ℂ}

/-- `⟨X† X⟩^{1/2}`. -/
noncomputable def stateNorm (T : ℝ) (H X : Matrix n n ℂ) : ℝ := Real.sqrt (thermal T H (Xᴴ * X)).re

theorem stateNorm_nonneg (T : ℝ) (H X : Matrix n n ℂ) : 0 ≤ stateNorm T H X := Real.sqrt_nonneg _

theorem stateNorm_sq (hH : H.IsHermitian) (T : ℝ) (X : Matrix n n ℂ) :
    stateNorm T H X ^ 2 = (thermal T H (Xᴴ * X)).re :=
  Real.sq_sqrt (Exc.thermal_re_nonneg hH T (Matrix.posSemidef_conjTranspose_mul_self X))

theorem stateNorm_add_le (hH : H.IsHermitian) (T : ℝ) (X Y : Matrix n n ℂ) :
    stateNorm T H (X + Y) ≤ stateNorm T H X + stateNorm T H Y := by
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (stateNorm_nonneg _ _ _) (stateNorm_nonneg _ _ _), ?_⟩
  have h1 : thermal T H ((X + Y)ᴴ * (X + Y)) = thermal T H (Xᴴ * X) + thermal T H (Yᴴ * Y) +
      (thermal T H (Xᴴ * Y) + starRingEnd ℂ (thermal T H (Xᴴ * Y))) := by
    rw [← Exc.thermal_adjoint hH, ← Exc.thermal_add, ← Exc.thermal_add, ← Exc.thermal_add]
    congr 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_add]
    noncomm_ring
  have h2 := Exc.thermal_cauchy hH T X Y
  rw [← stateNorm_sq hH, ← stateNorm_sq hH, ← mul_pow] at h2
  have h3 := (Complex.re_le_norm _).trans (le_of_sq_le_sq h2
    (mul_nonneg (stateNorm_nonneg T H X) (stateNorm_nonneg T H Y)))
  rw [h1, Complex.add_re, Complex.add_re, Complex.add_re, Complex.conj_re, ← stateNorm_sq hH,
    ← stateNorm_sq hH]
  nlinarith

theorem stateNorm_smul (T : ℝ) (H X : Matrix n n ℂ) (z : ℂ) :
    stateNorm T H (z • X) = ‖z‖ * stateNorm T H X := by
  have h1 : (z • X)ᴴ * (z • X) = ((‖z‖ ^ 2 : ℝ) : ℂ) • (Xᴴ * X) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, RCLike.star_def,
      Complex.conj_mul', Complex.ofReal_pow]
  rw [stateNorm, h1, Exc.thermal_smul, Complex.re_ofReal_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem stateNorm_zero (T : ℝ) (H : Matrix n n ℂ) : stateNorm T H 0 = 0 := by
  have := stateNorm_smul T H 0 0
  simpa using this

theorem stateNorm_sum_le {ι : Type*} (hH : H.IsHermitian) (T : ℝ) (s : Finset ι)
    (X : ι → Matrix n n ℂ) : stateNorm T H (∑ i ∈ s, X i) ≤ ∑ i ∈ s, stateNorm T H (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stateNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (stateNorm_add_le hH T _ _).trans (add_le_add le_rfl ih)

open scoped MatrixOrder in
theorem stateNorm_mul_le (hH : H.IsHermitian) (T : ℝ) (A X : Matrix n n ℂ) :
    stateNorm T H (A * X) ≤ ‖A‖ * stateNorm T H X := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (norm_nonneg _) (stateNorm_nonneg _ _ _), ?_⟩
  rw [mul_pow, stateNorm_sq hH]
  have h1 : (((‖A‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Aᴴ * A).PosSemidef := by
    have h2 : star A * A ≤ algebraMap ℝ (Matrix n n ℂ) (‖A‖ ^ 2) :=
      CStarAlgebra.star_mul_le_algebraMap_norm_sq A
    rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one] at h2
    convert h2 using 2
  have h3 := Exc.thermal_re_nonneg hH T (h1.conjTranspose_mul_mul_same X)
  have h4 : Xᴴ * (((‖A‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Aᴴ * A) * X =
      ((‖A‖ ^ 2 : ℝ) : ℂ) • (Xᴴ * X) - (A * X)ᴴ * (A * X) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  rw [h4, Exc.thermal_sub, Exc.thermal_smul, Complex.sub_re, Complex.re_ofReal_mul] at h3
  linarith

end Seminorm

/-! ### Means over the cells -/

section Means

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- The mean `N⁻¹ ∑_x ε_x W_x` of operators of the cells. -/
noncomputable def cellMean (S : CellData C) (d L : ℕ) [NeZero d] [NeZero L]
    (W : Torus d L → CellOp C) : Op (Mode d L C) :=
  ((((L : ℝ) ^ d)⁻¹ : ℝ) : ℂ) • ∑ x, ((eps x : ℤ) : ℂ) • cellMap S x (W x)

theorem cellMap_adjoint (S : CellData C) (x : Torus d L) (X : CellOp C) :
    cellMap S x Xᴴ = (cellMap S x X)ᴴ := map_star (cellMap S x) X

theorem conj_eps (x : Torus d L) : starRingEnd ℂ ((eps x : ℤ) : ℂ) = ((eps x : ℤ) : ℂ) := by simp

theorem cellMean_adjoint (S : CellData C) (W : Torus d L → CellOp C) :
    (cellMean S d L W)ᴴ = cellMean S d L fun x => (W x)ᴴ := by
  unfold cellMean
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, RCLike.star_def, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_smul, RCLike.star_def, conj_eps, cellMap_adjoint]

theorem cellMean_add (S : CellData C) (W W' : Torus d L → CellOp C) :
    cellMean S d L (fun x => W x + W' x) = cellMean S d L W + cellMean S d L W' := by
  unfold cellMean
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_add, smul_add]

theorem volume_pos (d L : ℕ) [NeZero L] : (0 : ℝ) < (L : ℝ) ^ d :=
  pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d

/-- The mean of operators with a small seminorm. -/
theorem stateNorm_cellMean_le (S : CellData C) {H : Op (Mode d L C)} (hH : H.IsHermitian) (T : ℝ)
    (W : Torus d L → CellOp C) {b : ℝ} (hb : ∀ x, stateNorm T H (cellMap S x (W x)) ≤ b) :
    stateNorm T H (cellMean S d L W) ≤ b := by
  have hN := volume_pos d L
  unfold cellMean
  rw [stateNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_mul_le_iff₀ hN]
  refine (stateNorm_sum_le hH T _ _).trans ?_
  calc ∑ x, stateNorm T H (((eps x : ℤ) : ℂ) • cellMap S x (W x)) ≤ ∑ _x : Torus d L, b := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [stateNorm_smul, Exc.norm_unit, one_mul]
        exact hb x
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_torus]

/-- The mean of even operators of the cells nearly commutes with its adjoint. -/
theorem norm_cellMean_comm_le (S : CellData C) (W : Torus d L → CellOp C)
    (hW : ∀ x, IsEvenOp (W x)) {b : ℝ} (hb : ∀ x, ‖W x‖ ≤ b) :
    ‖(cellMean S d L W)ᴴ * cellMean S d L W - cellMean S d L W * (cellMean S d L W)ᴴ‖ ≤
      2 * b ^ 2 / (L : ℝ) ^ d := by
  have hN := volume_pos d L
  set N : ℝ := (L : ℝ) ^ d with hNdef
  set Z : Torus d L → Op (Mode d L C) := fun x => ((eps x : ℤ) : ℂ) • cellMap S x (W x) with hZ
  have hZa : ∀ x, (Z x)ᴴ = ((eps x : ℤ) : ℂ) • cellMap S x (W x)ᴴ := fun x => by
    rw [hZ, Matrix.conjTranspose_smul, RCLike.star_def, conj_eps, cellMap_adjoint]
  have hZn : ∀ x, ‖Z x‖ ≤ b := fun x => by
    rw [hZ, norm_smul, Exc.norm_unit, one_mul, norm_cellMap]
    exact hb x
  have hcomm : ∀ x y, x ≠ y → (Z x)ᴴ * Z y = Z y * (Z x)ᴴ := by
    intro x y hxy
    rw [hZa]
    exact ((cellMap_commute S (hW x).adjoint (P := {y}) (by simpa using hxy)
      (Subalgebra.smul_mem _ (cellMap_mem S y (W y)) _)).smul_left _)
  have hsum : (∑ x, Z x)ᴴ * ∑ x, Z x - (∑ x, Z x) * (∑ x, Z x)ᴴ =
      ∑ x, ((Z x)ᴴ * Z x - Z x * (Z x)ᴴ) := by
    rw [Matrix.conjTranspose_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm
      (f := fun x y => Z x * (Z y)ᴴ), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x]
    · intro y _ hy
      rw [hcomm x y (Ne.symm hy), sub_self]
    · intro h
      exact absurd (Finset.mem_univ x) h
  have e : (cellMean S d L W)ᴴ * cellMean S d L W - cellMean S d L W * (cellMean S d L W)ᴴ =
      ((N⁻¹ * N⁻¹ : ℝ) : ℂ) • ((∑ x, Z x)ᴴ * ∑ x, Z x - (∑ x, Z x) * (∑ x, Z x)ᴴ) := by
    unfold cellMean
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub, hZ, hNdef]
  have hterm : ∀ x, ‖(Z x)ᴴ * Z x - Z x * (Z x)ᴴ‖ ≤ 2 * b ^ 2 := by
    intro x
    have hb0 : 0 ≤ b := (norm_nonneg _).trans (hZn x)
    have h1 : ‖(Z x)ᴴ‖ ≤ b := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact hZn x
    calc _ ≤ ‖(Z x)ᴴ * Z x‖ + ‖Z x * (Z x)ᴴ‖ := norm_sub_le _ _
      _ ≤ ‖(Z x)ᴴ‖ * ‖Z x‖ + ‖Z x‖ * ‖(Z x)ᴴ‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ b * b + b * b := by
        have h2 := hZn x
        gcongr
      _ = _ := by ring
  rw [e, hsum, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc N⁻¹ * N⁻¹ * ‖∑ x, ((Z x)ᴴ * Z x - Z x * (Z x)ᴴ)‖ ≤ N⁻¹ * N⁻¹ * (N * (2 * b ^ 2)) := by
        gcongr
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hterm x).trans (le_of_eq ?_))
        rw [Finset.sum_const, nsmul_eq_mul, card_torus]
    _ = _ := by
      field_simp

/-- The seminorms of the mean and of its adjoint are nearly the same. -/
theorem stateNorm_sq_cellMean_le (S : CellData C) {H : Op (Mode d L C)} (hH : H.IsHermitian)
    (T : ℝ) (W : Torus d L → CellOp C) (hW : ∀ x, IsEvenOp (W x)) {b : ℝ} (hb : ∀ x, ‖W x‖ ≤ b) :
    stateNorm T H (cellMean S d L W) ^ 2 ≤
      stateNorm T H (cellMean S d L W)ᴴ ^ 2 + 2 * b ^ 2 / (L : ℝ) ^ d := by
  have h1 := (Complex.re_le_norm _).trans ((norm_thermal_le hH _ T).trans
    (norm_cellMean_comm_le S W hW hb))
  rw [Exc.thermal_sub, Complex.sub_re] at h1
  rw [stateNorm_sq hH, stateNorm_sq hH, Matrix.conjTranspose_conjTranspose]
  linarith

/-! ### The pair operators as means -/

/-- The operator of one cell that gives `Δ_x`. -/
noncomputable def pairCell (S : CellData C) (x : Torus d L) : CellOp C :=
  if eps x = 1 then cellPair S else (cellPair S)ᴴ

theorem cellMap_pairCell (S : CellData C) (x : Torus d L) :
    cellMap S x (pairCell S x) = pairOp S x := by
  unfold pairCell
  split_ifs with h
  · exact cellMap_pair_of_even S h
  · rw [cellMap_adjoint, cellMap_pair_of_odd S h, Matrix.conjTranspose_conjTranspose]

theorem isEvenOp_pairCell (S : CellData C) (x : Torus d L) : IsEvenOp (pairCell S x) := by
  unfold pairCell
  split_ifs
  · exact isEvenOp_cellPair S
  · exact (isEvenOp_cellPair S).adjoint

theorem norm_pairCell (S : CellData C) (x : Torus d L) : ‖pairCell S x‖ = ‖cellPair S‖ := by
  unfold pairCell
  split_ifs
  · rfl
  · rw [Matrix.l2_opNorm_conjTranspose]

theorem meanField_eq_add (S : CellData C) :
    meanField S d L = cellMean S d L (pairCell S) + (cellMean S d L (pairCell S))ᴴ := by
  rw [cellMean_adjoint, ← cellMean_add, meanField, cellMean, cellCount, Complex.ofReal_inv]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_add, cellMap_adjoint, cellMap_pairCell, pairField_eq_pairOp]

theorem meanField_eq_cellMean (S : CellData C) :
    meanField S d L = cellMean S d L fun _ => cellPair S + (cellPair S)ᴴ := by
  rw [meanField, cellMean, cellCount, Complex.ofReal_inv]
  congr 1
  exact Finset.sum_congr rfl fun x _ => pairField_eq_cellMap S x

/-- `Ω_L = ⟨A† A⟩` with the mean `A = N⁻¹ ∑ ε_x Δ_x`. -/
theorem longRangeOrder_eq (S : CellData C) (T t' : ℝ) : longRangeOrder S d L T t' =
    stateNorm T (hamiltonian S t' 0 (0 : Torus d L → ℝ)) (cellMean S d L (pairCell S)) ^ 2 := by
  have hH : (hamiltonian S t' 0 (0 : Torus d L → ℝ)).IsHermitian := by
    rw [show hamiltonian S t' 0 (0 : Torus d L → ℝ) = hamGen S t' 0 (twist d L 0) from
      (hamGen_twist S t' 0 0).symm]
    exact hamGen_isHermitian S t' 0 _
  rw [stateNorm_sq hH]
  have e : (cellMean S d L (pairCell S))ᴴ * cellMean S d L (pairCell S) =
      ((((L : ℝ) ^ d ^ 1 * (L : ℝ) ^ d)⁻¹ : ℝ) : ℂ) • ∑ x : Torus d L, ∑ y : Torus d L,
        ((((eps x * eps y : ℤˣ) : ℤ) : ℝ) : ℂ) • ((pairOp S x)ᴴ * pairOp S y) := by
    unfold cellMean
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, ← mul_inv, Matrix.conjTranspose_sum,
      Finset.sum_mul_sum, pow_one]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [cellMap_pairCell, cellMap_pairCell, Matrix.conjTranspose_smul, RCLike.star_def, conj_eps,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    push_cast
    rfl
  rw [e, Exc.thermal_smul, Complex.re_ofReal_mul, longRangeOrder, cellCount, pow_one, sq]
  congr 1
  rw [Exc.thermal_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Exc.thermal_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Exc.thermal_smul, Complex.re_ofReal_mul]

end Means

end MeissnerFlux
