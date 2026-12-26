-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.BarrierCell

/-!
# The double commutator (Lemma 12.5)
-/

@[expose] public section

namespace MeissnerFlux.Barrier

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

/-! ### Double commutators -/

section DC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The double commutator `[O, [h, O]]`. -/
def dc (O h : Matrix n n ℂ) : Matrix n n ℂ := O * (h * O - O * h) - (h * O - O * h) * O

omit [DecidableEq n] in
theorem dc_add (O h h' : Matrix n n ℂ) : dc O (h + h') = dc O h + dc O h' := by
  unfold dc
  noncomm_ring

omit [DecidableEq n] in
theorem dc_smul (O : Matrix n n ℂ) (z : ℂ) (h : Matrix n n ℂ) : dc O (z • h) = z • dc O h := by
  unfold dc
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]

omit [DecidableEq n] in
theorem dc_sum {ι : Type*} (O : Matrix n n ℂ) (s : Finset ι) (h : ι → Matrix n n ℂ) :
    dc O (∑ i ∈ s, h i) = ∑ i ∈ s, dc O (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dc]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dc_add, ih]

omit [DecidableEq n] in
theorem dc_add_left {A B h : Matrix n n ℂ} (hBh : Commute B h) (hBA : Commute B A) :
    dc (A + B) h = dc A h := by
  have h1 : h * (A + B) - (A + B) * h = h * A - A * h := by
    rw [Matrix.mul_add, Matrix.add_mul, hBh.eq]
    abel
  have h2 : B * (h * A - A * h) = (h * A - A * h) * B := by
    have h3 : Commute B (h * A - A * h) := (hBh.mul_right hBA).sub_right (hBA.mul_right hBh)
    exact h3.eq
  unfold dc
  rw [h1, Matrix.add_mul, Matrix.mul_add, h2]
  abel

omit [DecidableEq n] in
theorem dc_of_commute {O h : Matrix n n ℂ} (hc : Commute h O) : dc O h = 0 := by
  unfold dc
  rw [hc.eq, sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_zero]

theorem norm_dc_le (O h : Matrix n n ℂ) : ‖dc O h‖ ≤ 4 * ‖O‖ ^ 2 * ‖h‖ := by
  have h1 : ‖h * O - O * h‖ ≤ 2 * ‖O‖ * ‖h‖ := by
    refine (norm_sub_le _ _).trans ?_
    have h2 := Matrix.l2_opNorm_mul h O
    have h3 := Matrix.l2_opNorm_mul O h
    nlinarith
  unfold dc
  refine (norm_sub_le _ _).trans ?_
  have h2 := Matrix.l2_opNorm_mul O (h * O - O * h)
  have h3 := Matrix.l2_opNorm_mul (h * O - O * h) O
  have h4 := mul_le_mul_of_nonneg_left h1 (norm_nonneg O)
  nlinarith

/-- A symmetry `P² = 1` with `P O P = O`, `P h P = -h` changes the sign of `[O, [h, O]]`. -/
theorem dc_conj_neg {P O h : Matrix n n ℂ} (hP : P * P = 1) (hO : P * O * P = O)
    (hh : P * h * P = -h) : P * dc O h * P = -dc O h := by
  have hmul : ∀ X Y : Matrix n n ℂ, P * (X * Y) * P = (P * X * P) * (P * Y * P) := by
    intro X Y
    calc P * (X * Y) * P = P * X * 1 * Y * P := by simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = _ := by rw [← hP]; simp only [Matrix.mul_assoc]
  have h1 : P * (h * O - O * h) * P = -(h * O - O * h) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hmul, hmul, hO, hh]
    simp only [Matrix.neg_mul, Matrix.mul_neg]
    abel
  unfold dc
  rw [Matrix.mul_sub, Matrix.sub_mul, hmul, hmul, hO, h1]
  simp only [Matrix.neg_mul, Matrix.mul_neg]
  abel

end DC

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] {S : CellData C}

/-- The part `P_x^-` of the pair field on the doublet that lowers the number of electrons. -/
noncomputable def pairMin (G : GoodCell S) (x : Torus d L) : Op (Mode d L C) := lowOp S x G.bar_lower

theorem pairP_eq (G : GoodCell S) (x : Torus d L) :
    pairP G x = pairMin G x + (pairMin G x)ᴴ := by
  unfold pairMin pairP
  rw [lowOp_add_adj, G.bar_flip_eq]

/-- The term of the cell `x` in the operator `O`. -/
noncomputable def oTerm (G : GoodCell S) (f : Torus d L → ℂ) (x : Torus d L) : Op (Mode d L C) :=
  f x • pairMin G x + starRingEnd ℂ (f x) • (pairMin G x)ᴴ

/-- The operator `O = ∑ (f(x) P_x^- + conj(f(x)) P_x^+)`. -/
noncomputable def fieldOp (G : GoodCell S) (f : Torus d L → ℂ) : Op (Mode d L C) :=
  ∑ x, oTerm G f x

theorem norm_oTerm_le (G : GoodCell S) (f : Torus d L → ℂ) (x : Torus d L) :
    ‖oTerm G f x‖ ≤ 2 * ‖G.bar_lower‖ * ‖f x‖ := by
  unfold oTerm
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, RCLike.norm_conj, Matrix.l2_opNorm_conjTranspose, pairMin, norm_lowOp]
  linarith

theorem exists_oTerm_eq (G : GoodCell S) (f : Torus d L → ℂ) (x : Torus d L) :
    ∃ Z : CellOp C, IsEvenOp Z ∧ Commute (cellMatrix S) Z ∧ oTerm G f x = cellMap S x Z := by
  have heven : IsEvenOp G.bar_lower := isEvenOp_of_gr (-1) (by norm_num) G.bar_isGr_lower
  have hc := G.bar_commute_cellMatrix_lower
  have hc' : Commute (cellMatrix S) G.bar_lowerᴴ := by
    have h := congrArg Matrix.conjTranspose hc.eq
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at h
    have hh : (cellMatrix S)ᴴ = cellMatrix S := S.ham_selfAdjoint
    rw [hh] at h
    exact h.symm
  unfold oTerm pairMin lowOp
  split_ifs with hx
  · refine ⟨f x • G.bar_lower + starRingEnd ℂ (f x) • G.bar_lowerᴴ,
      (heven.smul _).add (heven.adjoint.smul _),
      (hc.smul_right _).add_right (hc'.smul_right _), ?_⟩
    rw [map_add, map_smul, map_smul, cellMap_adj]
  · refine ⟨(-f x) • G.bar_lowerᴴ + (-starRingEnd ℂ (f x)) • G.bar_lower,
      (heven.adjoint.smul _).add (heven.smul _),
      (hc'.smul_right _).add_right (hc.smul_right _), ?_⟩
    rw [map_add, map_smul, map_smul, cellMap_adj, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_conjTranspose]
    module

/-- The term of the cell `x` commutes with the operators of the other cells. -/
theorem oTerm_commute (G : GoodCell S) (f : Torus d L → ℂ) {x : Torus d L} {P : Set (Torus d L)}
    (hx : x ∉ P) {Y : Op (Mode d L C)} (hY : Y ∈ modeAlg (cellModes C P)) :
    Commute (oTerm G f x) Y := by
  obtain ⟨Z, hZ, -, hZe⟩ := exists_oTerm_eq G f x
  rw [hZe]
  exact cellMap_commute S hZ hx hY

theorem oTerm_mem (G : GoodCell S) (f : Torus d L → ℂ) (x : Torus d L) :
    oTerm G f x ∈ modeAlg (cellModes C {x}) := by
  obtain ⟨Z, -, -, hZe⟩ := exists_oTerm_eq G f x
  rw [hZe]
  exact cellMap_mem S x Z

/-- Only the cells of `h` matter in `[O, [h, O]]`. -/
theorem dc_fieldOp (G : GoodCell S) (f : Torus d L → ℂ) (F : Finset (Torus d L))
    {h : Op (Mode d L C)} (hh : h ∈ modeAlg (cellModes C (F : Set (Torus d L)))) :
    dc (fieldOp G f) h = dc (∑ x ∈ F, oTerm G f x) h := by
  classical
  unfold fieldOp
  rw [← Finset.sum_add_sum_compl F]
  refine dc_add_left ?_ ?_
  · refine Commute.sum_left _ _ _ fun x hx => ?_
    exact oTerm_commute G f (by simpa using hx) hh
  · refine Commute.sum_left _ _ _ fun x hx => Commute.sum_right _ _ _ fun y hy => ?_
    refine oTerm_commute G f (P := {y}) ?_ (oTerm_mem G f y)
    rintro rfl
    exact (Finset.mem_compl.1 hx) hy

/-! ### The Hamiltonian of a cell -/

theorem cellMatrix_shift (S : CellData C) (μ : ℝ) : cellMatrix (S.shift μ) =
    cellMatrix S + (-μ : ℂ) • (cellNum C - (Fintype.card C : ℂ) • 1) := by
  unfold cellMatrix
  rw [← shiftPoly_eval]
  exact cellPoly_eval_add _ _ _

theorem norm_dc_cellHam_le (G : GoodCell S) (f : Torus d L → ℂ) (μ : ℝ) (x : Torus d L) :
    ‖dc (fieldOp G f) (cellHam (S.shift μ) x)‖ ≤ 16 * ‖G.bar_lower‖ ^ 2 *
      ‖cellNum C - (Fintype.card C : ℂ) • 1‖ * |μ| * ‖f x‖ ^ 2 := by
  have h1 : cellHam (S.shift μ) x = cellMap S x (cellMatrix S) +
      (-μ : ℂ) • cellMap S x (cellNum C - (Fintype.card C : ℂ) • 1) := by
    rw [cellHam_eq_cellMap, cellMap_congr (S := S.shift μ) (S' := S) rfl, cellMatrix_shift, map_add,
      map_smul]
  have hmem : cellHam (S.shift μ) x ∈
      modeAlg (cellModes C (({x} : Finset (Torus d L)) : Set (Torus d L))) := by
    rw [cellHam_eq_cellMap, Finset.coe_singleton]
    exact cellMap_mem _ _ _
  rw [dc_fieldOp G f {x} hmem, Finset.sum_singleton, h1, dc_add, dc_smul]
  obtain ⟨Z, -, hZ, hZe⟩ := exists_oTerm_eq G f x
  have h2 : dc (oTerm G f x) (cellMap S x (cellMatrix S)) = 0 := by
    refine dc_of_commute ?_
    rw [hZe]
    exact hZ.map (cellMap S x)
  rw [h2, zero_add, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have h3 := norm_dc_le (oTerm G f x) (cellMap S x (cellNum C - (Fintype.card C : ℂ) • 1))
  rw [norm_cellMap] at h3
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (norm_oTerm_le G f x) 2
  calc |μ| * ‖dc (oTerm G f x) (cellMap S x (cellNum C - (Fintype.card C : ℂ) • 1))‖
      ≤ |μ| * (4 * (2 * ‖G.bar_lower‖ * ‖f x‖) ^ 2 * ‖cellNum C - (Fintype.card C : ℂ) • 1‖) := by
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) (abs_nonneg μ)
        gcongr
    _ = _ := by ring

/-! ### The hopping between two cells -/

omit [NeZero d] in
theorem hop_mem (S : CellData C) (x : Torus d L) (j : Fin d) (A : ℝ) {P : Set (Torus d L)}
    (h1 : x ∈ P) (h2 : x + unitVec j ∈ P) : hop S x j A ∈ modeAlg (cellModes C P) := by
  have hm1 : ∀ i σ, (⟨x, i, σ⟩ : Mode d L C) ∈ cellModes C P := fun _ _ => h1
  have hm2 : ∀ i σ, (⟨x + unitVec j, i, σ⟩ : Mode d L C) ∈ cellModes C P := fun _ _ => h2
  unfold hop
  refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _
    (Subalgebra.sum_mem _ fun σ _ => Subalgebra.add_mem _ (Subalgebra.smul_mem _ ?_ _)
      (Subalgebra.smul_mem _ ?_ _)) _) _
  · exact Subalgebra.mul_mem _ (cre_mem_modeAlg (hm1 _ _)) (ann_mem_modeAlg (hm2 _ _))
  · exact Subalgebra.mul_mem _ (cre_mem_modeAlg (hm2 _ _)) (ann_mem_modeAlg (hm1 _ _))

theorem norm_unit (u : ℤˣ) : ‖((u : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

omit [NeZero d] in
theorem norm_hop_le (S : CellData C) (x : Torus d L) (j : Fin d) (A : ℝ) :
    ‖hop S x j A‖ ≤ 4 * Fintype.card C := by
  have hprod : ∀ m m' : Mode d L C, ‖(cre m * ann m' : Op (Mode d L C))‖ ≤ 1 := by
    intro m m'
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    have h1 := norm_cre_le m
    have h2 := norm_ann_le m'
    have h3 := norm_nonneg (cre m : Op (Mode d L C))
    have h4 := norm_nonneg (ann m' : Op (Mode d L C))
    nlinarith
  have he1 : ‖Complex.exp (Complex.I * A)‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I A
  have he2 : ‖Complex.exp (-(Complex.I * A))‖ = 1 := by
    have : -(Complex.I * (A : ℂ)) = ((-A : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this]
    exact Complex.norm_exp_ofReal_mul_I (-A)
  unfold hop
  rw [norm_smul, norm_unit, one_mul]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ (Finset.univ : Finset C), ‖((S.kappa i : ℤ) : ℂ) • ∑ σ : Spin,
      (Complex.exp (Complex.I * A) • (cd x i σ * c (x + unitVec j) i σ) +
        Complex.exp (-(Complex.I * A)) • (cd (x + unitVec j) i σ * c x i σ))‖ ≤ 4 := by
    intro i _
    rw [norm_smul, norm_unit, one_mul]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ σ ∈ (Finset.univ : Finset Spin),
        ‖Complex.exp (Complex.I * A) • (cd x i σ * c (x + unitVec j) i σ) +
          Complex.exp (-(Complex.I * A)) • (cd (x + unitVec j) i σ * c x i σ)‖ ≤ 2 := by
      intro σ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, he1, he2, one_mul, one_mul]
      have h2 := hprod ⟨x, i, σ⟩ ⟨x + unitVec j, i, σ⟩
      have h3 := hprod ⟨x + unitVec j, i, σ⟩ ⟨x, i, σ⟩
      linarith
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    have : (Finset.univ : Finset Spin).card = 2 := rfl
    rw [this]
    norm_num
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- The parity of the cell `y` as an operator of the lattice. -/
noncomputable def cellPar (S : CellData C) (y : Torus d L) : Op (Mode d L C) :=
  cellMap S y (parity (Mode 0 1 C))

theorem cellPar_mul_self (S : CellData C) (y : Torus d L) : cellPar S y * cellPar S y = 1 := by
  unfold cellPar
  rw [← map_mul, parity_mul_parity, map_one]

theorem cellPar_commute (S : CellData C) {y : Torus d L} {P : Set (Torus d L)} (hy : y ∉ P)
    {Y : Op (Mode d L C)} (hY : Y ∈ modeAlg (cellModes C P)) : Commute (cellPar S y) Y := by
  refine cellMap_commute S ?_ hy hY
  unfold IsEvenOp
  rw [parity_mul_parity, Matrix.one_mul]

theorem cellPar_conj_commute (S : CellData C) {y : Torus d L} {P : Set (Torus d L)} (hy : y ∉ P)
    {Y : Op (Mode d L C)} (hY : Y ∈ modeAlg (cellModes C P)) :
    cellPar S y * Y * cellPar S y = Y := by
  rw [(cellPar_commute S hy hY).eq, Matrix.mul_assoc, cellPar_mul_self, Matrix.mul_one]

theorem cellPar_conj_cellMap (S : CellData C) (y : Torus d L) (X : CellOp C) :
    cellPar S y * cellMap S y X * cellPar S y =
      cellMap S y (parity (Mode 0 1 C) * X * parity (Mode 0 1 C)) := by
  unfold cellPar
  rw [map_mul, map_mul]

theorem cellPar_conj_mode (S : CellData C) (y : Torus d L) (i : C) (σ : Spin) :
    cellPar S y * c y i σ * cellPar S y = -c y i σ ∧
      cellPar S y * cd y i σ * cellPar S y = -cd y i σ := by
  have hann : ∀ m : Mode 0 1 C, parity (Mode 0 1 C) * ann m * parity (Mode 0 1 C) = -ann m :=
    isOddOp_ann
  have hcre : ∀ m : Mode 0 1 C, parity (Mode 0 1 C) * cre m * parity (Mode 0 1 C) = -cre m :=
    isOddOp_cre
  by_cases hy : eps y = 1
  · constructor
    · rw [← cellMap_ann_of_even S hy, cellPar_conj_cellMap, hann, map_neg]
    · rw [← cellMap_cre_of_even S hy, cellPar_conj_cellMap, hcre, map_neg]
  · have h1 : (c y i σ : Op (Mode d L C)) =
        ((S.kappa i : ℤ) : ℂ) • cellMap S y (cre ⟨0, i, σ⟩) := by
      rw [cellMap_cre_of_odd S hy, smul_smul, unit_sq, one_smul]
    have h2 : (cd y i σ : Op (Mode d L C)) =
        ((S.kappa i : ℤ) : ℂ) • cellMap S y (ann ⟨0, i, σ⟩) := by
      rw [cellMap_ann_of_odd S hy, smul_smul, unit_sq, one_smul]
    constructor
    · rw [h1, Matrix.mul_smul, Matrix.smul_mul, cellPar_conj_cellMap, hcre, map_neg, smul_neg]
    · rw [h2, Matrix.mul_smul, Matrix.smul_mul, cellPar_conj_cellMap, hann, map_neg, smul_neg]

theorem cellPar_conj_hop (S : CellData C) (x : Torus d L) (j : Fin d) (A : ℝ)
    (hx : x ≠ x + unitVec j) : cellPar S x * hop S x j A * cellPar S x = -hop S x j A := by
  have hmul : ∀ X Y : Op (Mode d L C), cellPar S x * (X * Y) * cellPar S x =
      (cellPar S x * X * cellPar S x) * (cellPar S x * Y * cellPar S x) := by
    intro X Y
    calc cellPar S x * (X * Y) * cellPar S x = cellPar S x * X * 1 * Y * cellPar S x := by
          simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = _ := by rw [← cellPar_mul_self S x]; simp only [Matrix.mul_assoc]
  have hz : ∀ i σ, cellPar S x * c (x + unitVec j) i σ * cellPar S x = c (x + unitVec j) i σ ∧
      cellPar S x * cd (x + unitVec j) i σ * cellPar S x = cd (x + unitVec j) i σ := fun i σ =>
    ⟨cellPar_conj_commute S (P := {x + unitVec j}) hx (ann_mem_modeAlg rfl),
      cellPar_conj_commute S (P := {x + unitVec j}) hx (cre_mem_modeAlg rfl)⟩
  unfold hop
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, hmul, hmul, (hz i σ).1, (hz i σ).2, (cellPar_conj_mode S x i σ).1,
    (cellPar_conj_mode S x i σ).2, Matrix.neg_mul, Matrix.mul_neg, smul_neg, smul_neg, neg_add]

theorem cellPar_conj_oTerm (G : GoodCell S) (f : Torus d L → ℂ) (y x : Torus d L) :
    cellPar S y * oTerm G f x * cellPar S y = oTerm G f x := by
  by_cases hxy : y = x
  · subst hxy
    obtain ⟨Z, hZ, -, hZe⟩ := exists_oTerm_eq G f y
    rw [hZe, cellPar_conj_cellMap, hZ]
  · exact cellPar_conj_commute S (P := {x}) hxy (oTerm_mem G f x)

/-- **Lemma 12.5.** The double commutator of `O` with the Hamiltonian. -/
theorem double_comm_le (G : GoodCell S) (d : ℕ) [NeZero d] (Cν : ℝ) :
    ∃ K > 0, ∃ t₁ > 0, ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → ∀ t' μ T α : ℝ, 0 < t' → t' ≤ t₁ →
      |μ| ≤ Cν * t' ^ 2 → 0 ≤ T → T ≤ t' ^ 2 → ∀ f : Torus d L → ℂ,
        ‖thermal T (hamTwist (S.shift μ) d L t' α)
          (dc (fieldOp G f) (hamTwist (S.shift μ) d L t' α))‖ ≤ K * t' ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  obtain ⟨K₂, hK₂, t₁, ht₁, hodd⟩ := odd_mean_le G d Cν
  set cP : ℝ := ‖G.bar_lower‖ with hcP
  set Cn : ℝ := ‖cellNum C - (Fintype.card C : ℂ) • 1‖ with hCn
  have hcP0 : 0 ≤ cP := norm_nonneg _
  have hCn0 : 0 ≤ Cn := norm_nonneg _
  refine ⟨16 * cP ^ 2 * Cn * |Cν| + 256 * d * K₂ * cP ^ 2 * Fintype.card C + 1, by positivity, t₁,
    ht₁, ?_⟩
  intro L _ hL hL4 t' μ T α ht ht1 hμ hT hT1 f
  set H := hamTwist (S.shift μ) d L t' α with hH
  have hHh : H.IsHermitian := hamTwist_isHermitian _ _ _
  have hsplit : dc (fieldOp G f) H = ∑ x, dc (fieldOp G f) (cellHam (S.shift μ) x) +
      (t' : ℂ) • ∑ b : Bond d L, dc (fieldOp G f) (hop S b.1 b.2 (twist d L α b)) := by
    rw [hH]
    unfold hamTwist hamGen siteTerm
    simp only [Complex.ofReal_zero, zero_smul, sub_zero]
    rw [dc_add, dc_sum, dc_smul, dc_sum]
    rfl
  have hcell : ∀ x : Torus d L, ‖thermal T H (dc (fieldOp G f) (cellHam (S.shift μ) x))‖ ≤
      16 * cP ^ 2 * Cn * |Cν| * t' ^ 2 * ‖f x‖ ^ 2 := by
    intro x
    refine ((norm_thermal_le hHh _ T).trans (norm_dc_cellHam_le G f μ x)).trans ?_
    have h1 : |μ| ≤ |Cν| * t' ^ 2 :=
      hμ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    calc 16 * ‖G.bar_lower‖ ^ 2 * ‖cellNum C - (Fintype.card C : ℂ) • 1‖ * |μ| * ‖f x‖ ^ 2
        ≤ 16 * cP ^ 2 * Cn * (|Cν| * t' ^ 2) * ‖f x‖ ^ 2 := by gcongr
      _ = _ := by ring
  have hbond : ∀ b : Bond d L, ‖thermal T H (dc (fieldOp G f) (hop S b.1 b.2 (twist d L α b)))‖ ≤
      128 * K₂ * cP ^ 2 * Fintype.card C * t' * (‖f b.1‖ ^ 2 + ‖f (bondEnd b)‖ ^ 2) := by
    classical
    intro b
    have hne : b.1 ≠ bondEnd b := ne_add_unitVec hL4 _ _
    have hmem : hop S b.1 b.2 (twist d L α b) ∈
        modeAlg (cellModes C (({b.1, bondEnd b} : Finset (Torus d L)) : Set (Torus d L))) :=
      hop_mem S _ _ _ (by simp) (by simp [bondEnd])
    rw [dc_fieldOp G f {b.1, bondEnd b} hmem, Finset.sum_pair hne]
    set O' := oTerm G f b.1 + oTerm G f (bondEnd b) with hO'
    have hsym : cellPar S b.1 * dc O' (hop S b.1 b.2 (twist d L α b)) * cellPar S b.1 =
        -dc O' (hop S b.1 b.2 (twist d L α b)) := by
      refine dc_conj_neg (cellPar_mul_self S b.1) ?_ (cellPar_conj_hop S _ _ _ hne)
      rw [hO', Matrix.mul_add, Matrix.add_mul, cellPar_conj_oTerm, cellPar_conj_oTerm]
    have h1 := hodd L hL hL4 t' μ T α ht ht1 hμ hT hT1 b.1 _ hsym
    refine h1.trans ?_
    have h2 := norm_dc_le O' (hop S b.1 b.2 (twist d L α b))
    have h3 : ‖O'‖ ≤ 2 * cP * (‖f b.1‖ + ‖f (bondEnd b)‖) := by
      refine (norm_add_le _ _).trans ?_
      have h4 := norm_oTerm_le G f b.1
      have h5 := norm_oTerm_le G f (bondEnd b)
      linarith
    have h4 : ‖O'‖ ^ 2 ≤ 8 * cP ^ 2 * (‖f b.1‖ ^ 2 + ‖f (bondEnd b)‖ ^ 2) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
      nlinarith [sq_nonneg (cP * (‖f b.1‖ - ‖f (bondEnd b)‖))]
    have h5 := norm_hop_le S b.1 b.2 (twist d L α b)
    calc K₂ * t' * ‖dc O' (hop S b.1 b.2 (twist d L α b))‖
        ≤ K₂ * t' * (4 * (8 * cP ^ 2 * (‖f b.1‖ ^ 2 + ‖f (bondEnd b)‖ ^ 2)) *
          (4 * Fintype.card C)) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
          gcongr
      _ = _ := by ring
  have hsum : ∑ b : Bond d L, (‖f b.1‖ ^ 2 + ‖f (bondEnd b)‖ ^ 2) = 2 * d * ∑ x, ‖f x‖ ^ 2 := by
    rw [Finset.sum_add_distrib, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    have h1 : ∀ j : Fin d, ∑ x : Torus d L, ‖f (bondEnd (x, j))‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := fun j =>
      Fintype.sum_equiv (Equiv.addRight (unitVec j)) _ _ fun x => rfl
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsplit, thermal_add, thermal_smul, thermal_sum, thermal_sum]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have h1 : ‖∑ x, thermal T H (dc (fieldOp G f) (cellHam (S.shift μ) x))‖ ≤
      16 * cP ^ 2 * Cn * |Cν| * t' ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact norm_sum_le_of_le _ fun x _ => hcell x
  have h2 : ‖∑ b : Bond d L, thermal T H (dc (fieldOp G f) (hop S b.1 b.2 (twist d L α b)))‖ ≤
      128 * K₂ * cP ^ 2 * Fintype.card C * t' * (2 * d * ∑ x, ‖f x‖ ^ 2) := by
    rw [← hsum, Finset.mul_sum]
    exact norm_sum_le_of_le _ fun b _ => hbond b
  have h3 := mul_le_mul_of_nonneg_left h2 ht.le
  have h4 : 0 ≤ t' ^ 2 * ∑ x, ‖f x‖ ^ 2 := by positivity
  nlinarith

end MeissnerFlux.Barrier
