-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Excited
public import MeissnerFlux.Proofs.BarrierState

/-!
# Operators that lower the number of electrons by two (Section 12, first part)
-/

@[expose] public section

namespace MeissnerFlux.Barrier

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

/-! ### The number of particles -/

section Number

variable {M : Type*} [Fintype M] [LinearOrder M]

theorem cre_mul_ann_eq_diagonal (m : M) :
    (cre m * ann m : Op M) = Matrix.diagonal fun s => if m ∈ s then (1 : ℂ) else 0 := by
  have h : (cre m * ann m : Op M) =
      (1 / 2 : ℂ) • ((1 : Op M) - (1 - (2 : ℂ) • (cre m * ann m))) := by module
  rw [h, number_eq_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
  congr 1
  funext s
  by_cases hm : m ∈ s <;> simp [hm]
  norm_num

theorem num_eq_diagonal :
    (∑ m : M, cre m * ann m : Op M) = Matrix.diagonal fun s => (s.card : ℂ) := by
  simp only [cre_mul_ann_eq_diagonal]
  ext s t
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hst : s = t
  · subst hst
    simp
  · simp [hst]

theorem num_isHermitian : (∑ m : M, cre m * ann m : Op M).IsHermitian := by
  rw [num_eq_diagonal]
  exact Matrix.isHermitian_diagonal_of_self_adjoint _ (by
    ext s
    simp)

theorem isGr_num_iff {z : ℝ} {X : Op M} : IsGr (∑ m : M, cre m * ann m) z X ↔
    ∀ s t, ((s.card : ℂ) - t.card - z) * X s t = 0 := by
  unfold IsGr
  rw [num_eq_diagonal, ← Matrix.ext_iff]
  refine forall_congr' fun s => forall_congr' fun t => ?_
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
    ← sub_eq_zero]
  constructor <;> intro h <;> linear_combination h

theorem isGr_ann (m : M) : IsGr (∑ m : M, cre m * ann m) (-1) (ann m) := by
  rw [isGr_num_iff]
  intro s t
  unfold ann
  split_ifs with h
  · obtain ⟨hm, rfl⟩ := h
    rw [← Finset.card_erase_add_one hm]
    push_cast
    ring
  · ring

theorem isGr_cre (m : M) : IsGr (∑ m : M, cre m * ann m) 1 (cre m) := by
  have := (isGr_ann m).adjoint num_isHermitian
  rwa [neg_neg] at this

theorem norm_ann_le (m : M) : ‖(ann m : Op M)‖ ≤ 1 := by
  have h1 : ‖(ann m : Op M)‖ * ‖(ann m : Op M)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self]
    change ‖(cre m * ann m : Op M)‖ ≤ 1
    rw [cre_mul_ann_eq_diagonal, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro s
    split_ifs <;> simp
  nlinarith [norm_nonneg (ann m : Op M)]

theorem norm_cre_le (m : M) : ‖(cre m : Op M)‖ ≤ 1 := by
  rw [cre, Matrix.l2_opNorm_conjTranspose]
  exact norm_ann_le m

/-- An operator that changes the number of particles by an even number is even. -/
theorem isEvenOp_of_gr {z : ℝ} {X : Op M} (k : ℤ) (hz : z = 2 * k)
    (hX : IsGr (∑ m : M, cre m * ann m) z X) : IsEvenOp X := by
  rw [isGr_num_iff] at hX
  unfold IsEvenOp parity
  ext s t
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases mul_eq_zero.1 (hX s t) with h | h
  · have h1 : ((s.card : ℤ) : ℂ) = ((t.card + 2 * k : ℤ) : ℂ) := by
      rw [hz] at h
      push_cast at h ⊢
      linear_combination h
    have h2 : (s.card : ℤ) = t.card + 2 * k := by exact_mod_cast h1
    have h3 : Even (s.card + t.card) := by
      have : Even ((s.card + t.card : ℕ) : ℤ) := ⟨t.card + k, by push_cast; linarith⟩
      exact_mod_cast this
    have h4 : (-1 : ℂ) ^ s.card * (-1) ^ t.card = 1 := by
      rw [← pow_add, h3.neg_one_pow]
    linear_combination X s t * h4
  · rw [h]
    simp

/-- The part that lowers the number of particles by two is not larger than the whole operator. -/
theorem norm_le_of_gr {X : Op M} (hX : IsGr (∑ m : M, cre m * ann m) (-2) X) :
    ‖X‖ ≤ ‖X + Xᴴ‖ := by
  rw [isGr_num_iff] at hX
  set ζ : ℂ := Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) with hζ
  have hζc : starRingEnd ℂ ζ = Complex.exp (-((Real.pi / 4 : ℝ) * Complex.I)) := by
    rw [hζ, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have h1 : ζ * starRingEnd ℂ ζ = 1 := by
    rw [hζc, hζ, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : starRingEnd ℂ ζ ^ 2 = -Complex.I := by
    rw [hζc, ← Complex.exp_natCast_mul]
    have : ((2 : ℕ) : ℂ) * -((Real.pi / 4 : ℝ) * Complex.I) = -(Real.pi / 2 * Complex.I) := by
      push_cast
      ring
    rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  set V : Op M := Matrix.diagonal fun s => ζ ^ s.card with hV
  have hVs : Vᴴ = Matrix.diagonal fun s : Finset M => starRingEnd ℂ ζ ^ s.card := by
    rw [hV, Matrix.diagonal_conjTranspose]
    congr 1
    funext s
    simp
  have hVV : V * Vᴴ = 1 := by
    rw [hVs, hV, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext s
    rw [← mul_pow, h1, one_pow]
  have hVV' : Vᴴ * V = 1 := mul_eq_one_comm.1 hVV
  have hmem : V ∈ unitary (Op M) := ⟨hVV', hVV⟩
  have hmem' : Vᴴ ∈ unitary (Op M) := Unitary.star_mem hmem
  have hconj : V * X * Vᴴ = (-Complex.I) • X := by
    ext s t
    rw [hVs, hV, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    rcases mul_eq_zero.1 (hX s t) with h | h
    · have h3 : ((t.card : ℕ) : ℂ) = ((s.card + 2 : ℕ) : ℂ) := by
        push_cast at h ⊢
        linear_combination -h
      have h4 : t.card = s.card + 2 := by exact_mod_cast h3
      rw [h4, pow_add, h2]
      have h5 : ζ ^ s.card * starRingEnd ℂ ζ ^ s.card = 1 := by rw [← mul_pow, h1, one_pow]
      linear_combination (-Complex.I * X s t) * h5
    · rw [h]
      simp
  have hconj' : V * Xᴴ * Vᴴ = Complex.I • Xᴴ := by
    have h3 := congrArg Matrix.conjTranspose hconj
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, ← Matrix.mul_assoc] at h3
    rw [h3]
    simp
  have hdiff : ‖X - Xᴴ‖ = ‖X + Xᴴ‖ := by
    have h3 : V * (X + Xᴴ) * Vᴴ = (-Complex.I) • (X - Xᴴ) := by
      rw [Matrix.mul_add, Matrix.add_mul, hconj, hconj', smul_sub, neg_smul, neg_smul,
        sub_neg_eq_add]
    have h4 : ‖V * (X + Xᴴ) * Vᴴ‖ = ‖X + Xᴴ‖ := by
      rw [CStarRing.norm_mul_mem_unitary _ hmem', CStarRing.norm_mem_unitary_mul _ hmem]
    rw [← h4, h3, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have h5 : (2 : ℂ) • X = (X + Xᴴ) + (X - Xᴴ) := by module
  have h6 : 2 * ‖X‖ ≤ ‖X + Xᴴ‖ + ‖X - Xᴴ‖ := by
    calc 2 * ‖X‖ = ‖(2 : ℂ) • X‖ := by rw [norm_smul]; simp
      _ ≤ _ := by rw [h5]; exact norm_add_le _ _
  linarith

end Number

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-! ### The number of electrons in one cell and on the lattice -/

/-- The number of electrons in the cell `y`. -/
noncomputable def siteNum (y : Torus d L) : Op (Mode d L C) := ∑ i : C, ∑ σ : Spin, cd y i σ * c y i σ

omit [NeZero d] in
theorem totalNum_eq_sum : totalNum d L C = ∑ y, siteNum y := by
  unfold totalNum siteNum
  rw [Fintype.sum_equiv (Mode.equivProd d L C) (fun m => (cre m * ann m : Op (Mode d L C)))
    (fun p => cre ⟨p.1, p.2.1, p.2.2⟩ * ann ⟨p.1, p.2.1, p.2.2⟩) fun _ => rfl,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]

omit [NeZero d] in
theorem siteNum_mem (y : Torus d L) :
    (siteNum y : Op (Mode d L C)) ∈ modeAlg (cellModes C {y}) :=
  Subalgebra.sum_mem _ fun _ _ => Subalgebra.sum_mem _ fun _ _ =>
    mul_mem (cre_mem_modeAlg rfl) (ann_mem_modeAlg rfl)

theorem cellMap_bracket (S : CellData C) (x : Torus d L) {X : CellOp C} (hX : IsEvenOp X) :
    totalNum d L C * cellMap S x X - cellMap S x X * totalNum d L C =
      ((eps x : ℤ) : ℂ) • cellMap S x (cellNum C * X - X * cellNum C) := by
  have h1 : siteNum x * cellMap S x X - cellMap S x X * siteNum x =
      ((eps x : ℤ) : ℂ) • cellMap S x (cellNum C * X - X * cellNum C) := by
    have hnum := cellMap_num S x
    have h2 : (siteNum x : Op (Mode d L C)) = ((eps x : ℤ) : ℂ) •
        cellMap S x (cellNum C - (Fintype.card C : ℂ) • 1) + (Fintype.card C : ℂ) • 1 := by
      rw [hnum, smul_smul, unit_sq, one_smul]
      unfold siteNum
      abel
    have h3 : cellNum C * X - X * cellNum C = (cellNum C - (Fintype.card C : ℂ) • 1) * X -
        X * (cellNum C - (Fintype.card C : ℂ) • 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one]
      abel
    rw [h2, h3]
    generalize cellNum C - (Fintype.card C : ℂ) • 1 = Y
    rw [map_sub, map_mul, map_mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub]
    abel
  rw [totalNum_eq_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single x, h1]
  · intro y _ hy
    have := cellMap_commute S hX (P := {y}) (fun h => hy h.symm) (siteNum_mem (C := C) y)
    rw [← this.eq, sub_self]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- The operator of the cell `x` of the lattice that lowers the number of electrons by two and comes
from the operator `Z`: the image of `Z` in the even cells, minus the image of `Z†` in the odd
cells. -/
noncomputable def lowOp (S : CellData C) (x : Torus d L) (Z : CellOp C) : Op (Mode d L C) :=
  if eps x = 1 then cellMap S x Z else -(cellMap S x Zᴴ)

theorem cellMap_adj (S : CellData C) (x : Torus d L) (X : CellOp C) :
    cellMap S x Xᴴ = (cellMap S x X)ᴴ := map_star (cellMap S x) X

theorem lowOp_add (S : CellData C) (x : Torus d L) (Z Z' : CellOp C) :
    lowOp S x (Z + Z') = lowOp S x Z + lowOp S x Z' := by
  unfold lowOp
  split_ifs
  · exact map_add _ _ _
  · rw [Matrix.conjTranspose_add, map_add, neg_add]

theorem lowOp_smul (S : CellData C) (x : Torus d L) (r : ℝ) (Z : CellOp C) :
    lowOp S x ((r : ℂ) • Z) = (r : ℂ) • lowOp S x Z := by
  unfold lowOp
  split_ifs
  · exact map_smul _ _ _
  · rw [Matrix.conjTranspose_smul, map_smul, Complex.star_def, Complex.conj_ofReal, smul_neg]

theorem lowOp_add_adj (S : CellData C) (x : Torus d L) (Z : CellOp C) :
    lowOp S x Z + (lowOp S x Z)ᴴ = ((eps x : ℤ) : ℂ) • cellMap S x (Z + Zᴴ) := by
  unfold lowOp
  rcases eps_eq_or x with h | h
  · rw [ite_eq_left h, h, map_add, cellMap_adj]
    simp
  · have h' : eps x ≠ 1 := by
      rw [h]
      decide
    rw [ite_eq_right h', h, map_add, cellMap_adj, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_conjTranspose]
    push_cast
    module

theorem norm_lowOp (S : CellData C) (x : Torus d L) (Z : CellOp C) : ‖lowOp S x Z‖ = ‖Z‖ := by
  unfold lowOp
  split_ifs
  · exact norm_cellMap _ _ _
  · rw [norm_neg, norm_cellMap, Matrix.l2_opNorm_conjTranspose]

theorem exists_lowOp_eq (S : CellData C) (x : Torus d L) {Z : CellOp C} (hZ : IsEvenOp Z) :
    ∃ Z' : CellOp C, IsEvenOp Z' ∧ lowOp S x Z = cellMap S x Z' := by
  unfold lowOp
  split_ifs
  · exact ⟨Z, hZ, rfl⟩
  · refine ⟨-Zᴴ, ?_, (map_neg _ _).symm⟩
    have := hZ.adjoint.smul (-1)
    rwa [neg_one_smul] at this

theorem isGr_lowOp (S : CellData C) (x : Torus d L) {Z : CellOp C}
    (hZ : IsGr (cellNum C) (-2) Z) : IsGr (totalNum d L C) (-2) (lowOp S x Z) := by
  have hZe : IsEvenOp Z := isEvenOp_of_gr (-1) (by norm_num) hZ
  unfold IsGr lowOp
  rcases eps_eq_or x with h | h
  · rw [ite_eq_left h, cellMap_bracket S x hZe, h]
    have h1 : cellNum C * Z - Z * cellNum C = ((-2 : ℝ) : ℂ) • Z := hZ
    rw [h1, map_smul]
    simp
  · have h' : eps x ≠ 1 := by
      rw [h]
      decide
    have h1 : cellNum C * Zᴴ - Zᴴ * cellNum C = ((-(-2) : ℝ) : ℂ) • Zᴴ :=
      IsGr.adjoint num_isHermitian hZ
    rw [ite_eq_right h', Matrix.mul_neg, Matrix.neg_mul, ← neg_sub', cellMap_bracket S x hZe.adjoint,
      h, h1, map_smul]
    push_cast
    module

theorem lowOp_commute (S : CellData C) {x y : Torus d L} (hxy : x ≠ y) {Z Z' : CellOp C}
    (hZ : IsEvenOp Z) (hZ' : IsEvenOp Z') : Commute (lowOp S x Z) (lowOp S y Z') ∧
      Commute (lowOp S x Z) (lowOp S y Z')ᴴ := by
  obtain ⟨W, hW, hWe⟩ := exists_lowOp_eq S x hZ
  obtain ⟨W', hW', hWe'⟩ := exists_lowOp_eq S y hZ'
  rw [hWe, hWe', ← cellMap_adj]
  exact ⟨cellMap_commute S hW (P := {y}) hxy (cellMap_mem S y _),
    cellMap_commute S hW (P := {y}) hxy (cellMap_mem S y _)⟩

/-! ### The Hamiltonian conserves the number of electrons -/

theorem commute_num_cellMatrix (S : CellData C) : Commute (cellNum C) (cellMatrix S) := by
  rw [← isGr_zero_iff]
  unfold cellMatrix CellPoly.eval
  refine IsGr.sum _ _ fun w hw => ?_
  dsimp only
  rw [real_smul_op]
  refine IsGr.smul _ ?_
  have hlist : ∀ w : List (Letter C), IsGr (cellNum C)
      ((w.countP (fun l => l.2.2) : ℝ) - w.countP (fun l => !l.2.2)) (w.map singleCell).prod := by
    intro w
    induction w with
    | nil =>
      simp only [List.countP_nil, Nat.cast_zero, sub_zero, List.map_nil, List.prod_nil]
      exact isGr_zero_iff.2 (Commute.one_right _)
    | cons l w ih =>
      rw [List.map_cons, List.prod_cons, List.countP_cons, List.countP_cons]
      obtain ⟨i, σ, b⟩ := l
      cases b
      · have h1 : IsGr (cellNum C) (-1) (singleCell (i, σ, false)) := isGr_ann _
        have h2 := h1.mul ih
        convert h2 using 1
        simp
        ring
      · have h1 : IsGr (cellNum C) 1 (singleCell (i, σ, true)) := isGr_cre _
        have h2 := h1.mul ih
        convert h2 using 1
        simp
        ring
  have h3 := hlist w
  rwa [S.ham_balanced w hw, sub_self] at h3

theorem isEvenOp_cellMatrix (S : CellData C) : IsEvenOp (cellMatrix S) :=
  isEvenOp_of_gr 0 (by norm_num) (isGr_zero_iff.2 (commute_num_cellMatrix S))

omit [NeZero d] in
theorem commute_num_hop (S : CellData C) (x : Torus d L) (j : Fin d) (A : ℝ) :
    Commute (totalNum d L C) (hop S x j A) := by
  rw [← isGr_zero_iff]
  have h : ∀ m m' : Mode d L C, IsGr (totalNum d L C) 0 (cre m * ann m') := by
    intro m m'
    have := (isGr_cre m).mul (isGr_ann m')
    rwa [show (1 : ℝ) + -1 = 0 by norm_num] at this
  unfold hop
  exact IsGr.smul _ (IsGr.sum _ _ fun i _ => IsGr.smul _ (IsGr.sum _ _ fun σ _ =>
    ((h _ _).smul _).add ((h _ _).smul _)))

theorem commute_num_hamTwist (S : CellData C) (t' α : ℝ) :
    Commute (totalNum d L C) (hamTwist S d L t' α) := by
  unfold hamTwist hamGen siteTerm
  refine Commute.add_right (Commute.sum_right _ _ _ fun x _ => ?_)
    (Commute.smul_right (Commute.sum_right _ _ _ fun b _ => commute_num_hop S _ _ _) _)
  rw [Complex.ofReal_zero, zero_smul, sub_zero, cellHam_eq_cellMap, ← isGr_zero_iff]
  unfold IsGr
  rw [cellMap_bracket S x (isEvenOp_cellMatrix S), (commute_num_cellMatrix S).eq, sub_self, map_zero]
  simp

theorem hamTwist_isHermitian (S : CellData C) (t' α : ℝ) :
    (hamTwist S d L t' α : Op (Mode d L C)).IsHermitian := hamGen_isHermitian _ _ _ _

end MeissnerFlux.Barrier
