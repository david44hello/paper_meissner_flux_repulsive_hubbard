-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.BarrierGraded

/-!
# The pair operator on the doublet of one cell (Section 12, Lemma 6.3)
-/

@[expose] public section

namespace MeissnerFlux

namespace Barrier

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {C : Type} [Fintype C]

/-! ### Operators `|v⟩⟨w|` -/

omit [Fintype C] in
theorem star_cvec (v : Finset (Mode 0 1 C) → ℝ) : star (cvec v) = cvec v := by
  funext s
  simp [cvec]

theorem ketBra_bracket {A : CellOp C} (hA : A.IsHermitian) {v w : Finset (Mode 0 1 C) → ℝ}
    {a b : ℝ} (hv : A *ᵥ cvec v = (a : ℂ) • cvec v) (hw : A *ᵥ cvec w = (b : ℂ) • cvec w) :
    A * ketBra v w - ketBra v w * A = ((a - b : ℝ) : ℂ) • ketBra v w := by
  have h1 : cvec w ᵥ* A = (b : ℂ) • cvec w := by
    have h := congrArg star hw
    rw [Matrix.star_mulVec, hA.eq, star_cvec, star_smul, star_cvec, Complex.star_def,
      Complex.conj_ofReal] at h
    exact h
  unfold ketBra
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hv, h1, Matrix.smul_vecMulVec,
    Matrix.vecMulVec_smul, ← sub_smul]
  push_cast
  rfl

theorem ketBra_adj (v w : Finset (Mode 0 1 C) → ℝ) : (ketBra v w)ᴴ = ketBra w v := by
  unfold ketBra
  rw [Matrix.conjTranspose_vecMulVec, star_cvec, star_cvec]

theorem ketBra_mul (v w v' w' : Finset (Mode 0 1 C) → ℝ) :
    ketBra v w * ketBra v' w' = (cvec w ⬝ᵥ cvec v') • ketBra v w' := by
  unfold ketBra
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]

theorem ketBra_mul_mul (v w : Finset (Mode 0 1 C) → ℝ) (X : CellOp C) :
    ketBra v v * X * ketBra w w = matElt v X w • ketBra v w := by
  unfold ketBra matElt
  rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]

theorem cvec_dot (v w : Finset (Mode 0 1 C) → ℝ) :
    cvec v ⬝ᵥ cvec w = ((∑ s, v s * w s : ℝ) : ℂ) := by
  unfold cvec dotProduct
  push_cast
  rfl

theorem matElt_add (v w : Finset (Mode 0 1 C) → ℝ) (X Y : CellOp C) :
    matElt v (X + Y) w = matElt v X w + matElt v Y w := by
  unfold matElt
  rw [Matrix.add_mulVec, dotProduct_add]

theorem matElt_smul (v w : Finset (Mode 0 1 C) → ℝ) (z : ℂ) (X : CellOp C) :
    matElt v (z • X) w = z * matElt v X w := by
  unfold matElt
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem norm_matElt_le {v w : Finset (Mode 0 1 C) → ℝ} (hv : ∑ s, v s ^ 2 = 1)
    (hw : ∑ s, w s ^ 2 = 1) (X : CellOp C) : ‖matElt v X w‖ ≤ ‖X‖ := by
  have hnorm : ∀ u : Finset (Mode 0 1 C) → ℝ, ∑ s, ‖cvec u s‖ ^ 2 = ∑ s, u s ^ 2 := by
    intro u
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [cvec, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 : ∑ s, ‖(X *ᵥ cvec w) s‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    have key := Matrix.l2_opNorm_mulVec X (WithLp.toLp 2 (cvec w))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) key 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    have h2 : ∑ s, ‖(WithLp.toLp 2 (cvec w) : EuclideanSpace ℂ _) s‖ ^ 2 = 1 :=
      (hnorm w).trans hw
    rw [h2, mul_one] at hsq
    exact hsq
  have h2 : ‖matElt v X w‖ ≤ ∑ s, ‖cvec v s‖ * ‖(X *ᵥ cvec w) s‖ := by
    unfold matElt dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => norm_mul _ _))
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s => ‖cvec v s‖)
    fun s => ‖(X *ᵥ cvec w) s‖
  rw [hnorm, hv, one_mul] at h3
  exact h2.trans (le_of_sq_le_sq (h3.trans h1) (norm_nonneg _))

theorem ketBra_map_conj (v w : Finset (Mode 0 1 C) → ℝ) :
    (ketBra v w).map (starRingEnd ℂ) = ketBra v w := by
  ext s t
  simp [ketBra, Matrix.vecMulVec_apply, cvec]

theorem matElt_conj {X : CellOp C} (hX : X.map (starRingEnd ℂ) = X)
    (v w : Finset (Mode 0 1 C) → ℝ) : starRingEnd ℂ (matElt v X w) = matElt v X w := by
  have hent : ∀ s t, starRingEnd ℂ (X s t) = X s t := fun s t => congrFun (congrFun hX s) t
  unfold matElt dotProduct Matrix.mulVec dotProduct
  simp only [map_sum, map_mul, hent, cvec, Complex.conj_ofReal]

/-! ### A good cell -/

end Barrier

namespace GoodCell

open Barrier
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {C : Type} [Fintype C] {S : CellData C} (G : GoodCell S)

/-- The operator `|p⟩⟨o|`, which lowers the number of electrons by two. -/
noncomputable def bar_lower : CellOp C := ketBra G.p G.o

/-- The projection `Q = 1 - |o⟩⟨o| - |p⟩⟨p|`. -/
noncomputable def bar_exc : CellOp C := 1 - G.proj

theorem bar_cellNum_isHermitian : (cellNum C).IsHermitian := num_isHermitian

theorem bar_o_num' : cellNum C *ᵥ cvec G.o = ((Fintype.card C : ℝ) : ℂ) • cvec G.o := by
  rw [G.o_num]
  push_cast
  rfl

theorem bar_p_num' : cellNum C *ᵥ cvec G.p = ((Fintype.card C - 2 : ℝ) : ℂ) • cvec G.p := by
  rw [G.p_num]
  push_cast
  rfl

theorem bar_isGr_lower : IsGr (cellNum C) (-2) G.bar_lower := by
  have := ketBra_bracket bar_cellNum_isHermitian G.bar_p_num' G.bar_o_num'
  unfold IsGr bar_lower
  rw [this]
  congr 2
  ring

theorem bar_commute_cellMatrix_lower : Commute (cellMatrix S) G.bar_lower := by
  have := ketBra_bracket S.ham_selfAdjoint G.p_eigen G.o_eigen
  rw [sub_self, Complex.ofReal_zero, zero_smul, sub_eq_zero] at this
  exact this

theorem bar_flip_eq : G.flip = G.bar_lower + G.bar_lowerᴴ := by
  unfold flip bar_lower
  rw [ketBra_adj]

theorem bar_o_dot_o : cvec G.o ⬝ᵥ cvec G.o = 1 := by
  rw [cvec_dot]
  simp only [← sq]
  rw [G.o_unit, Complex.ofReal_one]

theorem bar_p_dot_p : cvec G.p ⬝ᵥ cvec G.p = 1 := by
  rw [cvec_dot]
  simp only [← sq]
  rw [G.p_unit, Complex.ofReal_one]

theorem bar_o_dot_p : cvec G.o ⬝ᵥ cvec G.p = 0 := by
  -- the matrix element of the number of electrons, in two ways
  have h1 : cvec G.o ⬝ᵥ (cellNum C *ᵥ cvec G.p) =
      ((Fintype.card C - 2 : ℝ) : ℂ) * (cvec G.o ⬝ᵥ cvec G.p) := by
    rw [G.bar_p_num', dotProduct_smul, smul_eq_mul]
  have h2 : cvec G.o ⬝ᵥ (cellNum C *ᵥ cvec G.p) =
      ((Fintype.card C : ℝ) : ℂ) * (cvec G.o ⬝ᵥ cvec G.p) := by
    have h := congrArg star G.bar_o_num'
    rw [Matrix.star_mulVec, bar_cellNum_isHermitian.eq, star_cvec, star_smul, star_cvec,
      Complex.star_def, Complex.conj_ofReal] at h
    rw [Matrix.dotProduct_mulVec, h, smul_dotProduct, smul_eq_mul]
  rw [h1] at h2
  push_cast at h2
  linear_combination (-1 / 2 : ℂ) * h2

theorem bar_p_dot_o : cvec G.p ⬝ᵥ cvec G.o = 0 := by rw [dotProduct_comm, G.bar_o_dot_p]

theorem bar_proj_mul_proj : G.proj * G.proj = G.proj := by
  unfold proj
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [ketBra_mul, G.bar_o_dot_o, G.bar_p_dot_p, G.bar_o_dot_p, G.bar_p_dot_o, one_smul, zero_smul, add_zero,
    zero_add]

theorem bar_proj_adj : G.projᴴ = G.proj := by
  unfold proj
  rw [Matrix.conjTranspose_add, ketBra_adj, ketBra_adj]

theorem bar_exc_mul_exc : G.bar_exc * G.bar_exc = G.bar_exc := by
  unfold bar_exc
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, G.bar_proj_mul_proj]
  simp

theorem bar_exc_adj : G.bar_excᴴ = G.bar_exc := by
  unfold bar_exc
  rw [Matrix.conjTranspose_sub, G.bar_proj_adj, Matrix.conjTranspose_one]

theorem bar_isGr_proj : IsGr (cellNum C) 0 G.proj := by
  have h1 := ketBra_bracket bar_cellNum_isHermitian G.bar_o_num' G.bar_o_num'
  have h2 := ketBra_bracket bar_cellNum_isHermitian G.bar_p_num' G.bar_p_num'
  rw [sub_self] at h1 h2
  exact IsGr.add h1 h2

theorem bar_isGr_exc : IsGr (cellNum C) 0 G.bar_exc :=
  (isGr_zero_iff.2 (Commute.one_right _)).sub G.bar_isGr_proj

/-- **Lemma 6.3 in one cell.** An operator that lowers the number of electrons by two is a multiple of
`|p⟩⟨o|` plus an operator that excites the cell plus an operator that vanishes unless the cell is
excited. -/
theorem bar_lower_split {q : CellOp C} (hq : IsGr (cellNum C) (-2) q) :
    q = matElt G.p q G.o • G.bar_lower + G.bar_exc * q + G.proj * q * G.bar_exc := by
  have hzero : ∀ (v w : Finset (Mode 0 1 C) → ℝ) (a b : ℝ),
      cellNum C *ᵥ cvec v = (a : ℂ) • cvec v → cellNum C *ᵥ cvec w = (b : ℂ) • cvec w →
      a - b ≠ -2 → matElt v q w = 0 := by
    intro v w a b hv hw hab
    have h1 : matElt v (cellNum C * q - q * cellNum C) w = ((a - b : ℝ) : ℂ) * matElt v q w := by
      have h := congrArg star hv
      rw [Matrix.star_mulVec, bar_cellNum_isHermitian.eq, star_cvec, star_smul, star_cvec,
        Complex.star_def, Complex.conj_ofReal] at h
      unfold matElt
      rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec _ (cellNum C), h, hw, Matrix.mulVec_smul, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul]
      push_cast
      ring
    have h2 : cellNum C * q - q * cellNum C = ((-2 : ℝ) : ℂ) • q := hq
    rw [h2, matElt_smul] at h1
    have h3 : (((a - b) - (-2) : ℝ) : ℂ) * matElt v q w = 0 := by
      push_cast at h1 ⊢
      linear_combination -h1
    refine (mul_eq_zero.1 h3).resolve_left fun h => hab ?_
    rwa [Complex.ofReal_eq_zero, sub_eq_zero] at h
  have hD : G.proj * q * G.proj = matElt G.p q G.o • G.bar_lower := by
    have hoo := hzero _ _ _ _ G.bar_o_num' G.bar_o_num' (by norm_num)
    have hpp := hzero _ _ _ _ G.bar_p_num' G.bar_p_num' (by norm_num)
    have hop := hzero _ _ _ _ G.bar_o_num' G.bar_p_num' (by
      intro h
      linarith)
    unfold proj bar_lower
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    simp only [ketBra_mul_mul, hoo, hpp, hop, zero_smul, add_zero, zero_add]
  rw [← hD]
  unfold bar_exc
  noncomm_ring

/-- The amplitude of the pair operator of a short window does not vanish. -/
theorem bar_exists_amplitude (K : ℝ) : ∃ s₁ > 0, ∃ a₀ > 0, ∀ s : ℝ, 0 < s → s ≤ s₁ → ∀ q : CellOp C,
    ‖q - ((s ^ 2 : ℝ) : ℂ) • cellPair S‖ ≤ K * s ^ 3 → a₀ * s ^ 2 ≤ ‖matElt G.p q G.o‖ := by
  set b : ℝ := ‖matElt G.p (cellPair S) G.o‖ with hb
  have hbpos : 0 < b := norm_pos_iff.2 G.pair_ne_zero
  refine ⟨b / (2 * (|K| + 1)), by positivity, b / 2, by positivity, fun s hs hs1 q hq => ?_⟩
  have h1 : matElt G.p q G.o = ((s ^ 2 : ℝ) : ℂ) * matElt G.p (cellPair S) G.o +
      matElt G.p (q - ((s ^ 2 : ℝ) : ℂ) • cellPair S) G.o := by
    rw [← matElt_smul, ← matElt_add]
    congr 1
    abel
  have h2 := norm_matElt_le G.p_unit G.o_unit (q - ((s ^ 2 : ℝ) : ℂ) • cellPair S)
  have h3 : s ^ 2 * b ≤ ‖matElt G.p q G.o‖ + K * s ^ 3 := by
    have h4 : ((s ^ 2 : ℝ) : ℂ) * matElt G.p (cellPair S) G.o = matElt G.p q G.o -
        matElt G.p (q - ((s ^ 2 : ℝ) : ℂ) • cellPair S) G.o := by
      rw [h1]
      ring
    have h5 := norm_sub_le (matElt G.p q G.o)
      (matElt G.p (q - ((s ^ 2 : ℝ) : ℂ) • cellPair S) G.o)
    rw [← h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg s)] at h5
    linarith
  have h6 : K * s ≤ b / 2 := by
    have h7 : s * (2 * (|K| + 1)) ≤ b := by rwa [le_div_iff₀ (by positivity)] at hs1
    have h8 : K * s ≤ |K| * s := mul_le_mul_of_nonneg_right (le_abs_self K) hs.le
    nlinarith
  have h9 : K * s ^ 3 ≤ b / 2 * s ^ 2 := by
    calc K * s ^ 3 = K * s * s ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 (sq_nonneg s)
  linarith

end GoodCell

end MeissnerFlux
