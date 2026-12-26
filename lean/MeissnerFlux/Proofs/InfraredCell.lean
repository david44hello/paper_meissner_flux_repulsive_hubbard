-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.InfraredFourier

/-!
# The pair operator of one window on the doublet and beside it (Section 6)
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

namespace IR

open scoped Matrix Matrix.Norms.L2Operator

/-! ### States -/

section State

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {H : Matrix n n ℂ}

theorem norm_thermal_mul_le (hH : H.IsHermitian) (T : ℝ) (A B : Matrix n n ℂ) :
    ‖thermal T H (Aᴴ * B)‖ ≤ stateNorm T H A * stateNorm T H B := by
  have h := Exc.thermal_cauchy hH T A B
  rw [← stateNorm_sq hH, ← stateNorm_sq hH, ← mul_pow] at h
  exact le_of_sq_le_sq h (mul_nonneg (stateNorm_nonneg _ _ _) (stateNorm_nonneg _ _ _))

theorem stateNorm_le_norm (hH : H.IsHermitian) (T : ℝ) (X : Matrix n n ℂ) :
    stateNorm T H X ≤ ‖X‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [stateNorm_sq hH]
  refine (Complex.re_le_norm _).trans ((norm_thermal_le hH _ T).trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]

end State

/-! ### One cell -/

section Cell

variable {C : Type} [Fintype C] {S : CellData C}

/-- An operator that removes two electrons. -/
theorem lower_apply {q : CellOp C} (hq : cellNum C * q - q * cellNum C = (-2 : ℂ) • q)
    {s t : Finset (Mode 0 1 C)} (h : s.card + 2 ≠ t.card) : q s t = 0 := by
  have h1 := congrFun (congrFun hq s) t
  rw [Exc.cellNum_eq_diagonal, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul] at h1
  have h2 : ((s.card : ℂ) + 2 - t.card) * q s t = 0 := by linear_combination h1
  refine (mul_eq_zero.1 h2).resolve_left fun h3 => h ?_
  have h4 : ((s.card + 2 : ℕ) : ℂ) = (t.card : ℂ) := by
    push_cast
    linear_combination h3
  exact_mod_cast h4

theorem isEvenOp_lower {q : CellOp C} (hq : cellNum C * q - q * cellNum C = (-2 : ℂ) • q) :
    IsEvenOp q := by
  unfold IsEvenOp parity
  ext s t
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : s.card + 2 = t.card
  · have h1 : (-1 : ℂ) ^ s.card * (-1 : ℂ) ^ t.card = 1 := by
      rw [← h, ← pow_add, show s.card + (s.card + 2) = 2 * (s.card + 1) by ring, pow_mul]
      simp
    linear_combination q s t * h1
  · rw [lower_apply hq h]
    simp

theorem matElt_eq_sum (v w : Finset (Mode 0 1 C) → ℝ) (X : CellOp C) :
    matElt v X w = ∑ s, ∑ t, (v s : ℂ) * (X s t * (w t : ℂ)) := by
  simp only [matElt, dotProduct, Matrix.mulVec, cvec, Finset.mul_sum]

theorem ketBra_mul_mul (v w v' w' : Finset (Mode 0 1 C) → ℝ) (X : CellOp C) :
    ketBra v w * X * ketBra v' w' = matElt w X v' • ketBra v w' := by
  unfold ketBra matElt
  rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul',
    op_smul_eq_smul, Matrix.smul_vecMulVec]

/-- A real operator that removes two electrons is on the doublet a multiple of the exchange. -/
theorem proj_lower_proj (G : GoodCell S) {q : CellOp C}
    (hq : cellNum C * q - q * cellNum C = (-2 : ℂ) • q) (hr : q.map (starRingEnd ℂ) = q) :
    G.proj * (q + qᴴ) * G.proj = (((matElt G.p q G.o).re : ℝ) : ℂ) • G.flip := by
  have hconj : ∀ s t, starRingEnd ℂ (q s t) = q s t := fun s t => congrFun (congrFun hr s) t
  set a : ℝ := (matElt G.p q G.o).re with ha
  set D := q + qᴴ with hD
  have hDapp : ∀ s t : Finset (Mode 0 1 C), s.card = t.card → D s t = 0 := by
    intro s t h
    rw [hD, Matrix.add_apply, Matrix.conjTranspose_apply, lower_apply hq (by omega),
      lower_apply hq (by omega), star_zero, add_zero]
  have hoo : matElt G.o D G.o = 0 := by
    rw [matElt_eq_sum]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases hs : G.o s = 0
    · simp [hs]
    by_cases ht : G.o t = 0
    · simp [ht]
    rw [hDapp s t ((Exc.card_of_o_ne G hs).trans (Exc.card_of_o_ne G ht).symm)]
    simp
  have hpp : matElt G.p D G.p = 0 := by
    rw [matElt_eq_sum]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases hs : G.p s = 0
    · simp [hs]
    by_cases ht : G.p t = 0
    · simp [ht]
    have h1 := Exc.card_of_p_ne G hs
    have h2 := Exc.card_of_p_ne G ht
    rw [hDapp s t (by omega)]
    simp
  have hreal : matElt G.p q G.o = (a : ℂ) := by
    have h : starRingEnd ℂ (matElt G.p q G.o) = matElt G.p q G.o := by
      rw [matElt_eq_sum]
      simp only [map_sum, map_mul, Complex.conj_ofReal, hconj]
    exact (Complex.conj_eq_iff_re.1 h).symm
  have hpo : matElt G.p D G.o = (a : ℂ) := by
    rw [← hreal, matElt_eq_sum, matElt_eq_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases hs : G.p s = 0
    · simp [hs]
    by_cases ht : G.o t = 0
    · simp [ht]
    have h1 := Exc.card_of_p_ne G hs
    have h2 := Exc.card_of_o_ne G ht
    rw [hD, Matrix.add_apply, Matrix.conjTranspose_apply, lower_apply hq (s := t) (t := s)
      (by omega), star_zero, add_zero]
  have hop : matElt G.o D G.p = (a : ℂ) := by
    rw [← hreal, matElt_eq_sum, matElt_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases hs : G.p s = 0
    · simp [hs]
    by_cases ht : G.o t = 0
    · simp [ht]
    have h1 := Exc.card_of_p_ne G hs
    have h2 := Exc.card_of_o_ne G ht
    have h3 : star (q s t) = q s t := hconj s t
    rw [hD, Matrix.add_apply, Matrix.conjTranspose_apply, lower_apply hq (s := t) (t := s)
      (by omega), h3, zero_add]
    ring
  unfold GoodCell.proj GoodCell.flip
  simp only [Matrix.add_mul, Matrix.mul_add, ketBra_mul_mul, hoo, hpp, hpo, hop, zero_smul,
    zero_add, add_zero, smul_add]

theorem α_ne_zero (G : GoodCell S) : G.α ≠ 0 := by
  have hann : ∀ (m : Mode 0 1 C) (s t : Finset (Mode 0 1 C)),
      starRingEnd ℂ ((ann m : CellOp C) s t) = (ann m : CellOp C) s t := by
    intro m s t
    unfold ann jwSign
    split_ifs <;> simp
  have hpair : ∀ s t, starRingEnd ℂ (cellPair S s t) = cellPair S s t := by
    intro s t
    unfold cellPair
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, map_sum, map_mul,
      hann, Complex.conj_ofReal]
  intro h
  refine G.pair_ne_zero ?_
  have h1 : starRingEnd ℂ (matElt G.p (cellPair S) G.o) = matElt G.p (cellPair S) G.o := by
    rw [matElt_eq_sum]
    simp only [map_sum, map_mul, Complex.conj_ofReal, hpair]
  rw [← Complex.conj_eq_iff_re.1 h1]
  exact Complex.ofReal_eq_zero.2 h

theorem norm_matElt_le {v w : Finset (Mode 0 1 C) → ℝ} (hv : ∑ s, v s ^ 2 = 1)
    (hw : ∑ s, w s ^ 2 = 1) (X : CellOp C) : ‖matElt v X w‖ ≤ ‖X‖ := by
  have hw' : ‖(WithLp.toLp 2 (cvec w) : EuclideanSpace ℂ (Finset (Mode 0 1 C)))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [cvec, Complex.norm_real, Real.norm_eq_abs, sq_abs, hw, Real.sqrt_one]
  have h1 := Matrix.l2_opNorm_mulVec X (WithLp.toLp 2 (cvec w))
  rw [hw', mul_one, EuclideanSpace.norm_eq] at h1
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun s => |v s|) fun s => ‖(X *ᵥ cvec w) s‖
  simp only [sq_abs, hv, Real.sqrt_one, one_mul] at h2
  refine le_trans ?_ (h2.trans h1)
  unfold matElt dotProduct
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => le_of_eq ?_)
  rw [norm_mul, cvec, Complex.norm_real, Real.norm_eq_abs]

theorem abs_matElt_sub_le (G : GoodCell S) (q : CellOp C) (r : ℝ) :
    |(matElt G.p q G.o).re - r * G.α| ≤ ‖q - (r : ℂ) • cellPair S‖ := by
  have h1 : matElt G.p (q - (r : ℂ) • cellPair S) G.o =
      matElt G.p q G.o - (r : ℂ) * matElt G.p (cellPair S) G.o := by
    unfold matElt
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have h2 := (Complex.abs_re_le_norm _).trans (norm_matElt_le G.p_unit G.o_unit
    (q - (r : ℂ) • cellPair S))
  rwa [h1, Complex.sub_re, Complex.re_ofReal_mul] at h2

theorem flip_adjoint (G : GoodCell S) : G.flipᴴ = G.flip := by
  unfold GoodCell.flip
  rw [Matrix.conjTranspose_add, Exc.ketBra_adjoint, Exc.ketBra_adjoint, add_comm]

theorem flip_mul_proj (G : GoodCell S) : G.flip * G.proj = G.flip := by
  have h1 : ∑ s, G.o s * G.o s = 1 := by
    rw [← G.o_unit]
    exact Finset.sum_congr rfl fun s _ => (sq _).symm
  have h2 : ∑ s, G.p s * G.p s = 1 := by
    rw [← G.p_unit]
    exact Finset.sum_congr rfl fun s _ => (sq _).symm
  have h3 : ∑ s, G.o s * G.p s = 0 := Finset.sum_eq_zero fun s _ => Exc.o_mul_p G s
  have h4 : ∑ s, G.p s * G.o s = 0 :=
    Finset.sum_eq_zero fun s _ => by rw [mul_comm]; exact Exc.o_mul_p G s
  unfold GoodCell.proj GoodCell.flip
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Exc.ketBra_mul, Exc.ketBra_mul,
    Exc.ketBra_mul, Exc.ketBra_mul, h1, h2, h3, h4]
  simp

theorem proj_mul_flip (G : GoodCell S) : G.proj * G.flip = G.flip := by
  have h := congrArg Matrix.conjTranspose (flip_mul_proj G)
  rwa [Matrix.conjTranspose_mul, (Exc.proj_isHermitian G).eq, flip_adjoint] at h

theorem isEvenOp_flip (G : GoodCell S) : IsEvenOp G.flip := by
  unfold IsEvenOp
  rw [← flip_mul_proj, Matrix.mul_assoc, Matrix.mul_assoc, Exc.proj_mul_parity, flip_mul_proj]
  nth_rewrite 1 [← proj_mul_flip]
  rw [← Matrix.mul_assoc, Exc.parity_mul_proj, proj_mul_flip]

theorem isEvenOp_one_sub_proj (G : GoodCell S) : IsEvenOp (1 - G.proj) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ]
  exact Exc.isEvenOp_one.add ((Exc.isEvenOp_proj G).smul _)

theorem isEvenOp_mul {M : Type*} [Fintype M] [LinearOrder M] {X Y : Op M} (hX : IsEvenOp X)
    (hY : IsEvenOp Y) : IsEvenOp (X * Y) :=
  Exc.isEvenOp_iff_commute.2 ((Exc.isEvenOp_iff_commute.1 hX).mul_right
    (Exc.isEvenOp_iff_commute.1 hY))

end Cell

/-! ### The operators `P_x` -/

section Lattice

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] {S : CellData C}

theorem pairP_adjoint (G : GoodCell S) (x : Torus d L) : (pairP G x)ᴴ = pairP G x := by
  unfold pairP
  rw [Matrix.conjTranspose_smul, RCLike.star_def, conj_eps, ← cellMap_adjoint, flip_adjoint]

theorem norm_pairP (G : GoodCell S) (x : Torus d L) : ‖pairP G x‖ = ‖G.flip‖ := by
  unfold pairP
  rw [norm_smul, norm_cellMap, Exc.norm_unit, one_mul]

theorem pairP_commute (G : GoodCell S) {x : Torus d L} {P : Set (Torus d L)} (hx : x ∉ P)
    {Y : Op (Mode d L C)} (hY : Y ∈ modeAlg (cellModes C P)) : Commute (pairP G x) Y :=
  (cellMap_commute S (isEvenOp_flip G) hx hY).smul_left _

theorem pairP_mem (G : GoodCell S) (x : Torus d L) : pairP G x ∈ modeAlg (cellModes C {x}) :=
  Subalgebra.smul_mem _ (cellMap_mem S x _) _

theorem pairP_commute_pairP (G : GoodCell S) (x y : Torus d L) :
    Commute (pairP G x) (pairP G y) := by
  by_cases h : x = y
  · rw [h]
  · exact pairP_commute G (P := {y}) (by simpa using h) (pairP_mem G y)

/-- The seminorms of `T_k` and of its adjoint are the same. -/
theorem stateNorm_pair_adjoint (G : GoodCell S) (T : ℝ) (H : Op (Mode d L C)) (k : Torus d L) :
    stateNorm T H (fourierOp (pairP G) k)ᴴ = stateNorm T H (fourierOp (pairP G) k) := by
  have h := fourierOp_commutator (pairP G) (pairP G) k fun x y _ => by
    rw [pairP_adjoint]
    exact (pairP_commute_pairP G x y).eq
  have h0 : ∑ x : Torus d L, ((pairP G x)ᴴ * pairP G x - pairP G x * (pairP G x)ᴴ) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [pairP_adjoint, sub_self]
  rw [h0, smul_zero, sub_eq_zero] at h
  unfold stateNorm
  rw [Matrix.conjTranspose_conjTranspose, h]

/-! ### The parts of the pair operator that need an excited cell -/

/-- The part with an excited cell on the left. -/
noncomputable def exX (G : GoodCell S) (D : CellOp C) (x : Torus d L) : Op (Mode d L C) :=
  ((eps x : ℤ) : ℂ) • cellMap S x ((1 - G.proj) * D)

/-- The part with an excited cell on the right. -/
noncomputable def exY (G : GoodCell S) (D : CellOp C) (x : Torus d L) : Op (Mode d L C) :=
  ((eps x : ℤ) : ℂ) • cellMap S x (G.proj * D * (1 - G.proj))

theorem cell_split (G : GoodCell S) {D : CellOp C} {a : ℝ}
    (hD : G.proj * D * G.proj = (a : ℂ) • G.flip) (x : Torus d L) :
    ((eps x : ℤ) : ℂ) • cellMap S x D = (a : ℂ) • pairP G x + (exX G D x + exY G D x) := by
  have h : D = (a : ℂ) • G.flip + ((1 - G.proj) * D + G.proj * D * (1 - G.proj)) := by
    rw [← hD]
    noncomm_ring
  unfold pairP exX exY
  conv_lhs => rw [h]
  rw [map_add, map_add, map_smul, smul_add, smul_add, smul_comm]

theorem norm_one_sub_proj_le (G : GoodCell S) : ‖1 - G.proj‖ ≤ 1 :=
  Exc.norm_proj_le (Exc.one_sub_proj_isHermitian G) (Exc.one_sub_proj_sq G)

variable {H : Op (Mode d L C)}

theorem stateNorm_exX_adjoint_le (hH : H.IsHermitian) (T : ℝ) (G : GoodCell S) {D : CellOp C}
    (hD : Dᴴ = D) (x : Torus d L) :
    stateNorm T H (exX G D x)ᴴ ≤ ‖D‖ * stateNorm T H (excited G x) := by
  unfold exX
  rw [Matrix.conjTranspose_smul, stateNorm_smul, RCLike.star_def, conj_eps, Exc.norm_unit, one_mul,
    ← cellMap_adjoint, Matrix.conjTranspose_mul, hD, (Exc.one_sub_proj_isHermitian G).eq, map_mul]
  refine (stateNorm_mul_le hH T _ _).trans ?_
  rw [norm_cellMap]
  rfl

theorem stateNorm_exY_le (hH : H.IsHermitian) (T : ℝ) (G : GoodCell S) (D : CellOp C)
    (x : Torus d L) : stateNorm T H (exY G D x) ≤ ‖D‖ * stateNorm T H (excited G x) := by
  unfold exY
  rw [stateNorm_smul, Exc.norm_unit, one_mul, map_mul]
  refine (stateNorm_mul_le hH T _ _).trans ?_
  rw [norm_cellMap]
  have h1 : ‖G.proj * D‖ ≤ ‖D‖ := (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _)
      (Exc.norm_proj_le (Exc.proj_isHermitian G) (Exc.proj_mul_proj G)))
  exact mul_le_mul_of_nonneg_right h1 (stateNorm_nonneg _ _ _)

/-- The mean value of the commutator in one cell. -/
theorem norm_thermal_comm_exX_le (hH : H.IsHermitian) (T : ℝ) (G : GoodCell S) (D : CellOp C)
    (x : Torus d L) : ‖thermal T H ((pairP G x)ᴴ * exX G D x - exX G D x * (pairP G x)ᴴ)‖ ≤
      ‖D‖ * ‖G.flip‖ * stateNorm T H (excited G x) := by
  have h1 : (pairP G x)ᴴ * exX G D x = 0 := by
    rw [pairP_adjoint]
    unfold pairP exX
    rw [Matrix.smul_mul, Matrix.mul_smul, ← map_mul, ← Matrix.mul_assoc, Matrix.mul_sub,
      Matrix.mul_one, flip_mul_proj, sub_self, Matrix.zero_mul, map_zero, smul_zero, smul_zero]
  have h2 : exX G D x * (pairP G x)ᴴ = (excited G x)ᴴ * cellMap S x (D * G.flip) := by
    rw [pairP_adjoint, (Exc.excited_isHermitian G x).eq]
    unfold pairP exX excited
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, unit_sq, one_smul, ← map_mul, ← map_mul,
      Matrix.mul_assoc]
  rw [h1, h2, zero_sub, Exc.thermal_neg, norm_neg]
  refine (norm_thermal_mul_le hH T _ _).trans ?_
  have h3 : stateNorm T H (cellMap S x (D * G.flip)) ≤ ‖D‖ * ‖G.flip‖ := by
    refine (stateNorm_le_norm hH T _).trans ?_
    rw [norm_cellMap]
    exact Matrix.l2_opNorm_mul _ _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h3 (stateNorm_nonneg _ _ _)

/-- The weight of the pair field at `k` is bounded by the correlation with an operator that is a
multiple of the pair field up to small terms. -/
theorem weight_le (hH : H.IsHermitian) (T : ℝ) (G : GoodCell S) {D : CellOp C}
    {a η : ℝ} (hη : ∀ x : Torus d L, stateNorm T H (excited G x) ≤ η)
    {ph Z : Torus d L → Op (Mode d L C)}
    (hph : ∀ x, ph x = (a : ℂ) • pairP G x + (exX G D x + exY G D x + Z x)) (k : Torus d L) :
    |a| * stateNorm T H (fourierOp (pairP G) k) ^ 2 ≤
      ‖thermal T H ((fourierOp (pairP G) k)ᴴ * fourierOp ph k)‖ +
        stateNorm T H (fourierOp (pairP G) k) * (stateNorm T H (fourierOp (exX G D) k)ᴴ +
          stateNorm T H (fourierOp (exY G D) k) + stateNorm T H (fourierOp Z k)) +
        ‖D‖ * ‖G.flip‖ * η := by
  have hN := volume_pos d L
  set A := fourierOp (pairP G) k with hA
  set X := fourierOp (exX G D) k with hX
  set Y := fourierOp (exY G D) k with hY
  set W := fourierOp Z k with hW
  have hsplit : fourierOp ph k = (a : ℂ) • A + (X + Y + W) := by
    have h1 : ph = fun x => (a : ℂ) • pairP G x + (exX G D x + exY G D x + Z x) := funext hph
    rw [h1, fourierOp_add, fourierOp_smul, fourierOp_add, fourierOp_add]
  have hc : Aᴴ * X - X * Aᴴ = ((((L : ℝ) ^ d)⁻¹ : ℝ) : ℂ) •
      ∑ x, ((pairP G x)ᴴ * exX G D x - exX G D x * (pairP G x)ᴴ) := by
    refine fourierOp_commutator _ _ k fun x y hxy => ?_
    rw [pairP_adjoint]
    exact (pairP_commute G (P := {y}) (by simpa using hxy)
      (Subalgebra.smul_mem _ (cellMap_mem S y _) _)).eq
  have hcn : ‖thermal T H (Aᴴ * X - X * Aᴴ)‖ ≤ ‖D‖ * ‖G.flip‖ * η := by
    rw [hc, Exc.thermal_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), inv_mul_le_iff₀ hN, Exc.thermal_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ =>
      (norm_thermal_comm_exX_le hH T G D x).trans
        (mul_le_mul_of_nonneg_left (hη x) (by positivity))).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul, card_torus]
  have h1 : (a : ℂ) * thermal T H (Aᴴ * A) = thermal T H (Aᴴ * fourierOp ph k) -
      (thermal T H (X * Aᴴ) + thermal T H (Aᴴ * X - X * Aᴴ) + thermal T H (Aᴴ * Y) +
        thermal T H (Aᴴ * W)) := by
    rw [hsplit, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul]
    simp only [Exc.thermal_add, Exc.thermal_sub, Exc.thermal_smul]
    ring
  have h2 : |a| * stateNorm T H A ^ 2 ≤ ‖(a : ℂ) * thermal T H (Aᴴ * A)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, stateNorm_sq hH]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (abs_nonneg _)
  have h3 : ‖thermal T H (X * Aᴴ)‖ ≤ stateNorm T H Xᴴ * stateNorm T H A := by
    have h := norm_thermal_mul_le hH T Xᴴ Aᴴ
    rwa [Matrix.conjTranspose_conjTranspose, stateNorm_pair_adjoint] at h
  have h4 := norm_thermal_mul_le hH T A Y
  have h5 := norm_thermal_mul_le hH T A W
  have h6 := norm_sub_le (thermal T H (Aᴴ * fourierOp ph k)) (thermal T H (X * Aᴴ) +
    thermal T H (Aᴴ * X - X * Aᴴ) + thermal T H (Aᴴ * Y) + thermal T H (Aᴴ * W))
  have h7 := norm_add₄_le (a := thermal T H (X * Aᴴ)) (b := thermal T H (Aᴴ * X - X * Aᴴ))
    (c := thermal T H (Aᴴ * Y)) (d := thermal T H (Aᴴ * W))
  rw [h1] at h2
  linarith

end Lattice

end IR

end MeissnerFlux
