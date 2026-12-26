-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.ExcitedShift

/-!
# The hopping changes the parity of a cell, and the energy estimate of Lemma 6.2
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace Exc

section Norm

variable {M : Type*} [Fintype M] [LinearOrder M]

theorem norm_ann_le (m : M) : ‖(ann m : Op M)‖ ≤ 1 := by
  have h1 : (ann m * ann m : Op M) = 0 := by
    have h := (isCar_ann (M := M)).anti m m
    rw [← two_smul ℂ] at h
    exact (smul_eq_zero.1 h).resolve_left two_ne_zero
  have h2 : (ann m * (ann m)ᴴ + (ann m)ᴴ * ann m : Op M) = 1 := by
    simpa using (isCar_ann (M := M)).mixed m m
  have h3 : ((ann m)ᴴ * ann m * ((ann m)ᴴ * ann m) : Op M) = (ann m)ᴴ * ann m := by
    have h4 : (ann m * (ann m)ᴴ : Op M) = 1 - (ann m)ᴴ * ann m := eq_sub_of_add_eq h2
    calc ((ann m)ᴴ * ann m * ((ann m)ᴴ * ann m) : Op M)
        = (ann m)ᴴ * (ann m * (ann m)ᴴ) * ann m := by simp only [Matrix.mul_assoc]
      _ = (ann m)ᴴ * ann m - (ann m)ᴴ * (ann m)ᴴ * (ann m * ann m) := by
          rw [h4]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.mul_zero, sub_zero]
  have h5 := norm_proj_le (Matrix.isHermitian_conjTranspose_mul_self (ann m : Op M)) h3
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at h5
  nlinarith [norm_nonneg (ann m : Op M)]

theorem norm_cre_le (m : M) : ‖(cre m : Op M)‖ ≤ 1 := by
  unfold cre
  rw [Matrix.l2_opNorm_conjTranspose]
  exact norm_ann_le m

theorem norm_unit (u : ℤˣ) : ‖((u : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem norm_cre_mul_ann_le (m n : M) : ‖(cre m * ann n : Op M)‖ ≤ 1 := by
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  nlinarith [norm_cre_le m, norm_ann_le n, norm_nonneg (cre m : Op M), norm_nonneg (ann n : Op M)]

end Norm

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] {S : CellData C}

theorem norm_hop_le (S : CellData C) (x : Torus d L) (l : Fin d) (A : ℝ) :
    ‖hop S x l A‖ ≤ 4 * Fintype.card C := by
  have e1 : ‖Complex.exp (Complex.I * A)‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I A
  have e2 : ‖Complex.exp (-(Complex.I * A))‖ = 1 := by
    have := Complex.norm_exp_ofReal_mul_I (-A)
    rwa [show ((-A : ℝ) : ℂ) * Complex.I = -(Complex.I * A) by push_cast; ring] at this
  have hterm : ∀ (i : C) (σ : Spin), ‖Complex.exp (Complex.I * A) • (cd x i σ * c (x + unitVec l) i σ) +
      Complex.exp (-(Complex.I * A)) • (cd (x + unitVec l) i σ * c x i σ)‖ ≤ 2 := by
    intro i σ
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, e1, e2]
    have h1 := norm_cre_mul_ann_le (⟨x, i, σ⟩ : Mode d L C) ⟨x + unitVec l, i, σ⟩
    have h2 := norm_cre_mul_ann_le (⟨x + unitVec l, i, σ⟩ : Mode d L C) ⟨x, i, σ⟩
    simp only [c, cd]
    linarith
  unfold hop
  rw [norm_smul, norm_unit, one_mul]
  refine (norm_sum_le _ _).trans ?_
  have hi : ∀ i ∈ (Finset.univ : Finset C), ‖((S.kappa i : ℤ) : ℂ) • ∑ σ : Spin,
      (Complex.exp (Complex.I * A) • (cd x i σ * c (x + unitVec l) i σ) +
      Complex.exp (-(Complex.I * A)) • (cd (x + unitVec l) i σ * c x i σ))‖ ≤ 4 := by
    intro i _
    rw [norm_smul, norm_unit, one_mul, spin_sum]
    refine (norm_add_le _ _).trans ?_
    linarith [hterm i Spin.up, hterm i Spin.down]
  refine (Finset.sum_le_sum hi).trans ?_
  simp [mul_comm]

/-! ### The parity of a cell -/

/-- The parity of the number of electrons in the cell `x`. -/
noncomputable def cellPar (S : CellData C) (x : Torus d L) : Op (Mode d L C) :=
  cellMap S x (parity (Mode 0 1 C))

theorem cellPar_sq (S : CellData C) (x : Torus d L) : cellPar S x * cellPar S x = 1 := by
  unfold cellPar
  rw [← map_mul, parity_mul_parity, map_one]

theorem cellPar_conj_mul (S : CellData C) (x : Torus d L) (X Y : Op (Mode d L C)) :
    cellPar S x * (X * Y) * cellPar S x =
      (cellPar S x * X * cellPar S x) * (cellPar S x * Y * cellPar S x) := by
  calc cellPar S x * (X * Y) * cellPar S x
      = cellPar S x * X * 1 * Y * cellPar S x := by simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by rw [← cellPar_sq S x]; simp only [Matrix.mul_assoc]

theorem cellPar_letter (S : CellData C) (x : Torus d L) (l : Letter C) :
    cellPar S x * cellLetter S x l * cellPar S x = -cellLetter S x l := by
  unfold cellPar
  rw [← cellMap_letter, ← map_mul, ← map_mul, isOddOp_singleCell l, map_neg]

theorem cellPar_ann_self (S : CellData C) (x : Torus d L) (i : C) (σ : Spin) :
    cellPar S x * ann ⟨x, i, σ⟩ * cellPar S x = -ann ⟨x, i, σ⟩ := by
  have hk := unit_sq (S.kappa i)
  by_cases he : eps x = 1
  · simpa [cellLetter, he] using cellPar_letter S x (i, σ, false)
  · have h := congrArg (((S.kappa i : ℤ) : ℂ) • ·) (cellPar_letter S x (i, σ, true))
    simpa [cellLetter, he, smul_smul, hk] using h

theorem cellPar_cre_self (S : CellData C) (x : Torus d L) (i : C) (σ : Spin) :
    cellPar S x * cre ⟨x, i, σ⟩ * cellPar S x = -cre ⟨x, i, σ⟩ := by
  have hk := unit_sq (S.kappa i)
  by_cases he : eps x = 1
  · simpa [cellLetter, he] using cellPar_letter S x (i, σ, true)
  · have h := congrArg (((S.kappa i : ℤ) : ℂ) • ·) (cellPar_letter S x (i, σ, false))
    simpa [cellLetter, he, smul_smul, hk] using h

theorem cellPar_other (S : CellData C) {x y : Torus d L} (hxy : x ≠ y) {Y : Op (Mode d L C)}
    (hY : Y ∈ modeAlg (cellModes C {y})) : cellPar S x * Y * cellPar S x = Y := by
  have h : Commute (cellPar S x) Y :=
    cellMap_commute S isEvenOp_parity (P := {y}) (by simpa using hxy) hY
  rw [h.eq, Matrix.mul_assoc, cellPar_sq, Matrix.mul_one]

theorem mem_cellModes_self (y : Torus d L) (i : C) (σ : Spin) :
    (⟨y, i, σ⟩ : Mode d L C) ∈ cellModes C {y} := rfl

theorem cellPar_smul (S : CellData C) (x : Torus d L) (z : ℂ) {X : Op (Mode d L C)}
    (hX : cellPar S x * X * cellPar S x = -X) :
    cellPar S x * (z • X) * cellPar S x = -(z • X) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, hX, smul_neg]

theorem cellPar_sum {ι : Type*} (S : CellData C) (x : Torus d L) (s : Finset ι)
    {X : ι → Op (Mode d L C)} (hX : ∀ i ∈ s, cellPar S x * X i * cellPar S x = -X i) :
    cellPar S x * (∑ i ∈ s, X i) * cellPar S x = -∑ i ∈ s, X i := by
  rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_congr rfl hX, Finset.sum_neg_distrib]

/-- The hopping on a bond changes the parity of its first cell. -/
theorem cellPar_hop (S : CellData C) (hL4 : 4 ≤ L) (x : Torus d L) (l : Fin d) (A : ℝ) :
    cellPar S x * hop S x l A * cellPar S x = -hop S x l A := by
  have hne := ne_add_unitVec hL4 x l
  unfold hop
  refine cellPar_smul S x _ (cellPar_sum S x _ fun i _ => cellPar_smul S x _
    (cellPar_sum S x _ fun σ _ => ?_))
  have ha := cellPar_other S hne (ann_mem_modeAlg (mem_cellModes_self (x + unitVec l) i σ))
  have hc := cellPar_other S hne (cre_mem_modeAlg (mem_cellModes_self (x + unitVec l) i σ))
  rw [Matrix.mul_add, Matrix.add_mul, cellPar_smul S x _ ?_, cellPar_smul S x _ ?_, neg_add]
  · simp only [c, cd]
    rw [cellPar_conj_mul, hc, cellPar_ann_self, Matrix.mul_neg]
  · simp only [c, cd]
    rw [cellPar_conj_mul, ha, cellPar_cre_self, Matrix.neg_mul]

theorem cellPar_commute_bigK (G : GoodCell S) (x : Torus d L) :
    Commute (cellPar S x) (bigK G d L) := by
  unfold bigK
  refine Commute.sum_right _ _ _ fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy
    exact (isEvenOp_iff_commute.1 (isEvenOp_h₀ G)).map (cellMap S x)
  · exact cellMap_commute_of_ne S hxy isEvenOp_parity _

/-- Without hopping the mean value of the hopping is zero. -/
theorem thermal_bigK_hop (G : GoodCell S) (hL4 : 4 ≤ L) (T : ℝ) (x : Torus d L) (l : Fin d)
    (A : ℝ) : thermal T (bigK G d L) (hop S x l A) = 0 :=
  thermal_eq_zero_of_odd (bigK_isHermitian G) T (cellPar_sq S x) (cellPar_commute_bigK G x)
    (cellPar_hop S hL4 x l A)

/-! ### The projections `Q_x` -/

theorem one_sub_excited (G : GoodCell S) (x : Torus d L) :
    1 - excited G x = cellMap S x G.proj := by
  unfold excited
  rw [map_sub, map_one, sub_sub_cancel]

theorem excited_isHermitian (G : GoodCell S) (x : Torus d L) : (excited G x).IsHermitian :=
  cellMap_isHermitian S x (one_sub_proj_isHermitian G)

theorem excited_sq (G : GoodCell S) (x : Torus d L) :
    excited G x * excited G x = excited G x := by
  unfold excited
  rw [← map_mul, one_sub_proj_sq]

theorem excited_posSemidef (G : GoodCell S) (x : Torus d L) : (excited G x).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (excited G x)
  rwa [(excited_isHermitian G x).eq, excited_sq] at h

/-- The mean value of an operator that is odd in the cell `x`, for every state. -/
theorem norm_thermal_odd_le (G : GoodCell S) {H : Op (Mode d L C)} (hH : H.IsHermitian) (T : ℝ)
    (x : Torus d L) {O : Op (Mode d L C)} (hO : cellPar S x * O * cellPar S x = -O) :
    ‖thermal T H O‖ ≤ 2 * ‖O‖ * Real.sqrt (thermal T H (excited G x)).re := by
  refine norm_thermal_le_of_proj hH T (excited_isHermitian G x) (excited_sq G x) ?_
  rw [one_sub_excited]
  have h1 : cellMap S x G.proj * cellPar S x = cellMap S x G.proj := by
    unfold cellPar
    rw [← map_mul, proj_mul_parity]
  have h2 : cellPar S x * cellMap S x G.proj = cellMap S x G.proj := by
    unfold cellPar
    rw [← map_mul, parity_mul_proj]
  have h3 : cellMap S x G.proj * O * cellMap S x G.proj =
      -(cellMap S x G.proj * O * cellMap S x G.proj) := by
    calc cellMap S x G.proj * O * cellMap S x G.proj
        = cellMap S x G.proj * cellPar S x * O * (cellPar S x * cellMap S x G.proj) := by
          rw [h1, h2]
      _ = cellMap S x G.proj * (cellPar S x * O * cellPar S x) * cellMap S x G.proj := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hO, Matrix.mul_neg, Matrix.neg_mul]
  have h4 : (2 : ℂ) • (cellMap S x G.proj * O * cellMap S x G.proj) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h3
  exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

/-! ### The energy estimate -/

/-- The number of electrons of one cell, counted from half filling. -/
noncomputable def numDev (C : Type) [Fintype C] : CellOp C :=
  cellNum C - (Fintype.card C : ℂ) • 1

theorem numDev_isHermitian : (numDev C).IsHermitian := by
  unfold numDev
  refine Matrix.IsHermitian.sub ?_ ?_
  · unfold cellNum
    exact isHermitian_finset_sum _ _ fun m _ => Matrix.isHermitian_conjTranspose_mul_self (ann m)
  · have := IsHermitian.real_smul_complex (Matrix.isHermitian_one (n := Finset (Mode 0 1 C)) (α := ℂ))
      (Fintype.card C)
    simpa using this

theorem cellHam_shift (G : GoodCell S) (μ : ℝ) (x : Torus d L) :
    cellHam (S.shift μ) x =
      cellMap S x G.h₀ + (-μ : ℂ) • cellMap S x (numDev C) + (G.E₀ : ℂ) • 1 := by
  have h1 : cellMatrix (S.shift μ) = G.h₀ + (-μ : ℂ) • numDev C + (G.E₀ : ℂ) • 1 := by
    have h2 : cellMatrix (S.shift μ) = cellMatrix S + (-μ : ℂ) • numDev C := by
      change (S.ham + shiftPoly C μ).eval singleCell = _
      rw [cellPoly_eval_add, shiftPoly_eval]
      rfl
    rw [h2]
    unfold GoodCell.h₀
    abel
  rw [cellHam_eq_cellMap, cellMap_congr (S := S.shift μ) (S' := S) rfl x, h1, map_add, map_add,
    map_smul, map_smul, map_one]

/-- The sum of the hopping operators. -/
noncomputable def bigV (S : CellData C) (d L : ℕ) [NeZero d] [NeZero L] (α : ℝ) :
    Op (Mode d L C) := ∑ b : Bond d L, hop S b.1 b.2 (twist d L α b)

/-- The sum of the deviations of the numbers of electrons. -/
noncomputable def bigM (S : CellData C) (d L : ℕ) [NeZero d] [NeZero L] : Op (Mode d L C) :=
  ∑ x : Torus d L, cellMap S x (numDev C)

theorem hamTwist_shift (G : GoodCell S) (μ t' α : ℝ) :
    hamTwist (S.shift μ) d L t' α = bigK G d L + ((t' : ℂ) • bigV S d L α +
      (-μ : ℂ) • bigM S d L + ((Fintype.card (Torus d L) * G.E₀ : ℝ) : ℂ) • 1) := by
  rw [hamTwist_expand, Finset.sum_congr rfl fun x _ => cellHam_shift G μ x,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have h : ∑ b : Bond d L, hop (S.shift μ) b.1 b.2 (twist d L α b) = bigV S d L α := rfl
  rw [h]
  unfold bigK bigM
  push_cast
  abel

theorem bigV_isHermitian (S : CellData C) (α : ℝ) : (bigV S d L α).IsHermitian :=
  isHermitian_finset_sum _ _ fun _ _ => hop_isHermitian S _ _ _

theorem bigM_isHermitian (S : CellData C) : (bigM S d L).IsHermitian :=
  isHermitian_finset_sum _ _ fun x _ => cellMap_isHermitian S x numDev_isHermitian

theorem abs_thermal_bigM_le (S : CellData C) {H : Op (Mode d L C)} (hH : H.IsHermitian) (T : ℝ) :
    |(thermal T H (bigM S d L)).re| ≤ Fintype.card (Torus d L) * ‖numDev C‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold bigM
  rw [thermal_sum]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun x _ => (norm_thermal_le hH _ T).trans
    (norm_cellMap S x (numDev C)).le).trans ?_
  simp

/-- The variational estimate of Lemma 6.2. -/
theorem energy_le (G : GoodCell S) (hL4 : 4 ≤ L) (μ t' α : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    1 / 2 * (thermal T (hamTwist (S.shift μ) d L t' α) (bigK G d L)).re +
        t' * (thermal T (hamTwist (S.shift μ) d L t' α) (bigV S d L α)).re ≤
      Fintype.card (Torus d L) * (Fintype.card (Finset (Mode 0 1 C)) / G.g₀) * T ^ 2 +
        2 * |μ| * (Fintype.card (Torus d L) * ‖numDev C‖) := by
  set H := hamTwist (S.shift μ) d L t' α with hHdef
  have hH : H.IsHermitian := hamGen_isHermitian _ t' 0 _
  have hK := bigK_isHermitian (d := d) (L := L) G
  set r : ℝ := Fintype.card (Torus d L) * G.E₀ with hr
  set Y : Op (Mode d L C) := (t' : ℂ) • bigV S d L α + (-μ : ℂ) • bigM S d L + (r : ℂ) • 1 with hY
  have hHY : H = bigK G d L + Y := hamTwist_shift G μ t' α
  have hYH : Y.IsHermitian := by
    refine Matrix.IsHermitian.add (Matrix.IsHermitian.add ?_ ?_) ?_
    · exact IsHermitian.real_smul_complex (bigV_isHermitian S α) t'
    · have := IsHermitian.real_smul_complex (bigM_isHermitian (d := d) (L := L) S) (-μ)
      simpa using this
    · exact IsHermitian.real_smul_complex Matrix.isHermitian_one r
  have hre : ∀ {H' : Op (Mode d L C)}, H'.IsHermitian → (thermal T H' Y).re =
      t' * (thermal T H' (bigV S d L α)).re - μ * (thermal T H' (bigM S d L)).re + r := by
    intro H' hH'
    rw [hY, thermal_add, thermal_add, thermal_smul, thermal_smul, thermal_smul, thermal_one hH',
      Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, mul_one, Complex.ofReal_re,
      ← Complex.ofReal_neg, Complex.re_ofReal_mul]
    ring
  -- the upper bound with the state of the cells without hopping
  have h1 : freeEnergyAt T H ≤ freeEnergyAt T (bigK G d L) + (thermal T (bigK G d L) Y).re := by
    rw [hHY]
    exact freeEnergyAt_le_add hK hYH hT
  have hV0 : thermal T (bigK G d L) (bigV S d L α) = 0 := by
    unfold bigV
    rw [thermal_sum]
    exact Finset.sum_eq_zero fun b _ => thermal_bigK_hop G hL4 T _ _ _
  rw [hre hK, hV0, Complex.zero_re, mul_zero] at h1
  -- the lower bound with half of the energy of the cells
  have hZ : (-((1 / 2 : ℂ) • bigK G d L + Y)).IsHermitian := by
    refine Matrix.IsHermitian.neg (Matrix.IsHermitian.add ?_ hYH)
    have := IsHermitian.real_smul_complex hK (1 / 2)
    simpa using this
  have h2 := freeEnergyAt_le_add hH hZ hT
  have h3 : H + -((1 / 2 : ℂ) • bigK G d L + Y) = (1 / 2 : ℂ) • bigK G d L := by
    have h4 : bigK G d L = (1 / 2 : ℂ) • bigK G d L + (1 / 2 : ℂ) • bigK G d L := by
      rw [← add_smul]
      norm_num
    rw [hHY]
    nth_rewrite 1 [h4]
    abel
  rw [h3, thermal_neg, thermal_add, thermal_smul, Complex.neg_re, Complex.add_re, hre hH] at h2
  have h5 : ((1 / 2 : ℂ) * thermal T H (bigK G d L)).re = 1 / 2 * (thermal T H (bigK G d L)).re := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  rw [h5] at h2
  have h6 := freeEnergy_bigK_le (d := d) (L := L) G hT
  have hbound : ∀ {H' : Op (Mode d L C)}, H'.IsHermitian →
      |μ * (thermal T H' (bigM S d L)).re| ≤
        |μ| * (Fintype.card (Torus d L) * ‖numDev C‖) := by
    intro H' hH'
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_thermal_bigM_le S hH' T) (abs_nonneg _)
  have h7 := abs_le.1 (hbound hK)
  have h8 := abs_le.1 (hbound hH)
  linarith [h7.1, h7.2, h8.1, h8.2]

/-- The energy of the cells is at least the gap times the number of excited cells. -/
theorem thermal_bigK_ge (G : GoodCell S) {H : Op (Mode d L C)} (hH : H.IsHermitian) (T : ℝ) :
    G.g₀ * ∑ x : Torus d L, (thermal T H (excited G x)).re ≤ (thermal T H (bigK G d L)).re := by
  unfold bigK
  rw [thermal_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := thermal_re_nonneg hH T (cellMap_posSemidef S x (h₀_gap G))
  rw [map_sub, map_smul, thermal_sub, thermal_smul, Complex.sub_re, Complex.re_ofReal_mul] at h
  unfold excited
  linarith

end Exc

end MeissnerFlux
