-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.ExcitedState

/-!
# One cell: the doublet, its parity, and the free energy of cells without hopping
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Topology

namespace Exc

section Doublet

variable {C : Type} [Fintype C] {S : CellData C}

theorem cellNum_eq_diagonal :
    cellNum C = Matrix.diagonal fun s : Finset (Mode 0 1 C) => (s.card : ℂ) := by
  have h : ∀ m : Mode 0 1 C, (cre m * ann m : CellOp C) =
      Matrix.diagonal fun s => if m ∈ s then (1 : ℂ) else 0 := by
    intro m
    have h1 := number_eq_diagonal m
    have h2 : (cre m * ann m : CellOp C) =
        (1 / 2 : ℂ) • (1 - ((1 : CellOp C) - (2 : ℂ) • (cre m * ann m))) := by
      rw [sub_sub_cancel, smul_smul]
      norm_num
    rw [h2, h1, ← Matrix.diagonal_one, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
    congr 1
    funext s
    by_cases hm : m ∈ s <;> simp [hm]
    norm_num
  unfold cellNum
  rw [Finset.sum_congr rfl fun m _ => h m]
  ext s t
  rw [Matrix.sum_apply]
  by_cases hst : s = t
  · subst hst
    simp
  · simp [Matrix.diagonal_apply_ne _ hst]

theorem card_of_o_ne (G : GoodCell S) {s : Finset (Mode 0 1 C)} (hs : G.o s ≠ 0) :
    s.card = Fintype.card C := by
  have h := congrFun G.o_num s
  rw [cellNum_eq_diagonal, Matrix.mulVec_diagonal] at h
  have h1 : cvec G.o s ≠ 0 := by simpa [cvec] using hs
  have h2 : (s.card : ℂ) = (Fintype.card C : ℂ) := mul_right_cancel₀ h1 h
  exact_mod_cast h2

theorem card_of_p_ne (G : GoodCell S) {s : Finset (Mode 0 1 C)} (hs : G.p s ≠ 0) :
    s.card + 2 = Fintype.card C := by
  have h := congrFun G.p_num s
  rw [cellNum_eq_diagonal, Matrix.mulVec_diagonal] at h
  have h1 : cvec G.p s ≠ 0 := by simpa [cvec] using hs
  have h2 : (s.card : ℂ) = (Fintype.card C : ℂ) - 2 := mul_right_cancel₀ h1 h
  have h3 : ((s.card + 2 : ℕ) : ℂ) = (Fintype.card C : ℂ) := by
    push_cast
    rw [h2]
    ring
  exact_mod_cast h3

theorem o_mul_p (G : GoodCell S) (s : Finset (Mode 0 1 C)) : G.o s * G.p s = 0 := by
  by_contra h
  have h1 := card_of_o_ne G (left_ne_zero_of_mul h)
  have h2 := card_of_p_ne G (right_ne_zero_of_mul h)
  omega

theorem ketBra_mul (v w v' w' : Finset (Mode 0 1 C) → ℝ) :
    ketBra v w * ketBra v' w' = ((∑ s, w s * v' s : ℝ) : ℂ) • ketBra v w' := by
  unfold ketBra
  rw [Matrix.vecMulVec_mul_vecMulVec]
  ext s t
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, cvec, dotProduct, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  ring

theorem ketBra_adjoint (v w : Finset (Mode 0 1 C) → ℝ) : (ketBra v w)ᴴ = ketBra w v := by
  ext s t
  simp [ketBra, Matrix.vecMulVec_apply, cvec, mul_comm]

theorem ketBra_trace (v w : Finset (Mode 0 1 C) → ℝ) :
    (ketBra v w).trace = ((∑ s, v s * w s : ℝ) : ℂ) := by
  simp [ketBra, Matrix.trace, Matrix.vecMulVec_apply, cvec]

theorem proj_isHermitian (G : GoodCell S) : G.proj.IsHermitian := by
  unfold Matrix.IsHermitian GoodCell.proj
  rw [Matrix.conjTranspose_add, ketBra_adjoint, ketBra_adjoint]

theorem proj_mul_proj (G : GoodCell S) : G.proj * G.proj = G.proj := by
  have h1 : ∑ s, G.o s * G.o s = 1 := by
    rw [← G.o_unit]
    exact Finset.sum_congr rfl fun s _ => (sq _).symm
  have h2 : ∑ s, G.p s * G.p s = 1 := by
    rw [← G.p_unit]
    exact Finset.sum_congr rfl fun s _ => (sq _).symm
  have h3 : ∑ s, G.o s * G.p s = 0 := Finset.sum_eq_zero fun s _ => o_mul_p G s
  have h4 : ∑ s, G.p s * G.o s = 0 :=
    Finset.sum_eq_zero fun s _ => by rw [mul_comm]; exact o_mul_p G s
  unfold GoodCell.proj
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ketBra_mul, ketBra_mul, ketBra_mul,
    ketBra_mul, h1, h2, h3, h4]
  simp

theorem proj_trace (G : GoodCell S) : G.proj.trace = 2 := by
  have h1 : ∑ s, G.o s * G.o s = 1 := by
    rw [← G.o_unit]
    exact Finset.sum_congr rfl fun s _ => (sq _).symm
  have h2 : ∑ s, G.p s * G.p s = 1 := by
    rw [← G.p_unit]
    exact Finset.sum_congr rfl fun s _ => (sq _).symm
  unfold GoodCell.proj
  rw [Matrix.trace_add, ketBra_trace, ketBra_trace, h1, h2]
  norm_num

theorem proj_map_conj (G : GoodCell S) : G.proj.map (starRingEnd ℂ) = G.proj := by
  ext s t
  simp [GoodCell.proj, ketBra, Matrix.vecMulVec_apply, cvec]

theorem parity_mul_proj (G : GoodCell S) : parity (Mode 0 1 C) * G.proj = G.proj := by
  ext s t
  unfold parity
  rw [Matrix.diagonal_mul]
  simp only [GoodCell.proj, ketBra, Matrix.add_apply, Matrix.vecMulVec_apply, cvec]
  have h1 : ((-1 : ℂ) ^ s.card) * (G.o s : ℂ) = G.o s := by
    by_cases h : G.o s = 0
    · simp [h]
    · rw [card_of_o_ne G h, G.even_card.neg_one_pow, one_mul]
  have h2 : ((-1 : ℂ) ^ s.card) * (G.p s : ℂ) = G.p s := by
    by_cases h : G.p s = 0
    · simp [h]
    · have h3 := card_of_p_ne G h
      have h4 : Even s.card := by
        have h5 := G.even_card
        rw [← h3] at h5
        exact (Nat.even_add.1 h5).2 even_two
      rw [h4.neg_one_pow, one_mul]
  linear_combination (G.o t : ℂ) * h1 + (G.p t : ℂ) * h2

theorem parity_isHermitian (M : Type*) [Fintype M] [LinearOrder M] : (parity M).IsHermitian := by
  unfold Matrix.IsHermitian parity
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  simp

theorem proj_mul_parity (G : GoodCell S) : G.proj * parity (Mode 0 1 C) = G.proj := by
  have h := congrArg Matrix.conjTranspose (parity_mul_proj G)
  rwa [Matrix.conjTranspose_mul, (proj_isHermitian G).eq, (parity_isHermitian _).eq] at h

theorem isEvenOp_iff_commute {M : Type*} [Fintype M] [LinearOrder M] {X : Op M} :
    IsEvenOp X ↔ Commute (parity M) X := by
  unfold IsEvenOp
  constructor
  · intro h
    change parity M * X = X * parity M
    calc parity M * X = parity M * X * (parity M * parity M) := by
          rw [parity_mul_parity, Matrix.mul_one]
      _ = parity M * X * parity M * parity M := by simp only [Matrix.mul_assoc]
      _ = X * parity M := by rw [h]
  · intro h
    rw [h.eq, Matrix.mul_assoc, parity_mul_parity, Matrix.mul_one]

theorem isEvenOp_parity {M : Type*} [Fintype M] [LinearOrder M] : IsEvenOp (parity M) :=
  isEvenOp_iff_commute.2 (Commute.refl _)

theorem isEvenOp_one {M : Type*} [Fintype M] [LinearOrder M] : IsEvenOp (1 : Op M) :=
  isEvenOp_iff_commute.2 (Commute.one_right _)

theorem isEvenOp_proj (G : GoodCell S) : IsEvenOp G.proj := by
  unfold IsEvenOp
  rw [parity_mul_proj, proj_mul_parity]

theorem isOddOp_singleCell (l : Letter C) : IsOddOp (singleCell l) := by
  unfold singleCell
  split_ifs
  · exact isOddOp_cre _
  · exact isOddOp_ann _

theorem isEvenOp_cellMatrix (S : CellData C) : IsEvenOp (cellMatrix S) := by
  unfold cellMatrix CellPoly.eval
  refine IsEvenOp.sum _ _ fun w hw => IsEvenOp.real_smul _ ?_
  unfold IsEvenOp
  rw [parity_conj_list _ fun X hX => ?_]
  · have hb := S.ham_balanced w hw
    have hlen : w.length = 2 * w.countP fun l => l.2.2 := by
      have := List.length_eq_countP_add_countP (fun l : Letter C => l.2.2) (l := w)
      simp only [Bool.not_eq_true, Bool.decide_eq_false] at this
      omega
    rw [List.length_map, hlen, pow_mul]
    simp
  · obtain ⟨l, _, rfl⟩ := List.mem_map.1 hX
    exact isOddOp_singleCell l

theorem isEvenOp_h₀ (G : GoodCell S) : IsEvenOp G.h₀ := by
  unfold GoodCell.h₀
  rw [sub_eq_add_neg, ← neg_smul]
  exact (isEvenOp_cellMatrix S).add (isEvenOp_one.smul _)

theorem h₀_isHermitian (G : GoodCell S) : G.h₀.IsHermitian :=
  Matrix.IsHermitian.sub S.ham_selfAdjoint
    (IsHermitian.real_smul_complex Matrix.isHermitian_one _)

theorem h₀_mul_proj (G : GoodCell S) : G.h₀ * G.proj = 0 := by
  have hk : ∀ v : Finset (Mode 0 1 C) → ℝ, cellMatrix S *ᵥ cvec v = (G.E₀ : ℂ) • cvec v →
      G.h₀ * ketBra v v = 0 := by
    intro v hv
    unfold GoodCell.h₀ ketBra
    rw [Matrix.mul_vecMulVec, Matrix.sub_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_self, Matrix.zero_vecMulVec]
  unfold GoodCell.proj
  rw [Matrix.mul_add, hk _ G.o_eigen, hk _ G.p_eigen, add_zero]

theorem proj_mul_h₀ (G : GoodCell S) : G.proj * G.h₀ = 0 := by
  have h := congrArg Matrix.conjTranspose (h₀_mul_proj G)
  rwa [Matrix.conjTranspose_mul, (proj_isHermitian G).eq, (h₀_isHermitian G).eq,
    Matrix.conjTranspose_zero] at h

theorem h₀_gap (G : GoodCell S) : (G.h₀ - (G.g₀ : ℂ) • (1 - G.proj)).PosSemidef := by
  have h := G.gap
  rwa [sub_sub 1] at h

theorem one_sub_proj_isHermitian (G : GoodCell S) : (1 - G.proj).IsHermitian :=
  Matrix.isHermitian_one.sub (proj_isHermitian G)

theorem one_sub_proj_sq (G : GoodCell S) : (1 - G.proj) * (1 - G.proj) = 1 - G.proj := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, proj_mul_proj]
  simp

/-! ### The partition function of one cell -/

/-- `Tr e^{-β h₀}`. -/
noncomputable def cellZ (G : GoodCell S) (β : ℝ) : ℝ :=
  (NormedSpace.exp ((-β : ℂ) • G.h₀)).trace.re

theorem exp_posSemidef {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}
    (hX : X.IsHermitian) : (NormedSpace.exp X).PosSemidef := by
  have h2 : NormedSpace.exp X =
      (NormedSpace.exp ((1 / 2 : ℝ) • X))ᴴ * NormedSpace.exp ((1 / 2 : ℝ) • X) := by
    have hh : ((1 / 2 : ℝ) • X).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, hX.eq]
      simp
    rw [hh.exp.eq, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- `p e^X = p` if `p X = 0`. -/
theorem mul_exp_of_mul_eq_zero {n : Type*} [Fintype n] [DecidableEq n] {P X : Matrix n n ℂ}
    (h : P * X = 0) : P * NormedSpace.exp X = P := by
  have h1 : SemiconjBy P X 0 := by
    change P * X = 0 * P
    rw [h, Matrix.zero_mul]
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h2 := h1.exp_right
  rw [NormedSpace.exp_zero] at h2
  have h3 : P * NormedSpace.exp X = 1 * P := h2
  rw [h3, Matrix.one_mul]

/-- `q e^{a q} = e^a q` for a projection `q`. -/
theorem proj_mul_exp_smul {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℂ}
    (hQ : Q * Q = Q) (a : ℂ) :
    Q * NormedSpace.exp (a • Q) = Complex.exp a • Q := by
  have h1 : SemiconjBy Q (a • Q) (a • 1) := by
    change Q * (a • Q) = (a • 1) * Q
    rw [Matrix.mul_smul, hQ, Matrix.smul_mul, Matrix.one_mul]
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h2 : Q * NormedSpace.exp (a • Q) = NormedSpace.exp (a • (1 : Matrix n n ℂ)) * Q :=
    h1.exp_right
  have h3 : NormedSpace.exp (a • (1 : Matrix n n ℂ)) = Complex.exp a • 1 := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext i
    simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  rw [h2, h3, Matrix.smul_mul, Matrix.one_mul]

theorem two_le_cellZ (G : GoodCell S) (β : ℝ) : 2 ≤ cellZ G β := by
  have hH : ((-β : ℂ) • G.h₀).IsHermitian := by
    have := IsHermitian.real_smul_complex (h₀_isHermitian G) (-β)
    simpa using this
  have hpos := exp_posSemidef hH
  have h1 : G.proj * NormedSpace.exp ((-β : ℂ) • G.h₀) = G.proj :=
    mul_exp_of_mul_eq_zero (by rw [Matrix.mul_smul, proj_mul_h₀, smul_zero])
  have h2 := hpos.conjTranspose_mul_mul_same (1 - G.proj)
  have h3 : ((1 - G.proj)ᴴ * NormedSpace.exp ((-β : ℂ) • G.h₀) * (1 - G.proj)).trace =
      (NormedSpace.exp ((-β : ℂ) • G.h₀)).trace - 2 := by
    rw [(one_sub_proj_isHermitian G).eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      one_sub_proj_sq, Matrix.sub_mul, Matrix.one_mul, h1, Matrix.trace_sub, proj_trace]
  have h4 := (Complex.le_def.1 h2.trace_nonneg).1
  rw [h3, Complex.sub_re] at h4
  unfold cellZ
  simp only [Complex.zero_re, Complex.re_ofNat] at h4
  linarith

theorem cellZ_le (G : GoodCell S) {β : ℝ} (hβ : 0 < β) :
    cellZ G β ≤ 2 + Fintype.card (Finset (Mode 0 1 C)) * Real.exp (-β * G.g₀) := by
  set Q := 1 - G.proj with hQ
  have hQH : ((G.g₀ : ℂ) • Q).IsHermitian :=
    IsHermitian.real_smul_complex (one_sub_proj_isHermitian G) _
  have hmono := freeEnergyAt_mono hQH (h₀_isHermitian G) (h₀_gap G) (T := 1 / β) (by positivity)
  rw [freeEnergyAt_of_pos _ (by positivity : 0 < 1 / β),
    freeEnergyAt_of_pos _ (by positivity : 0 < 1 / β), one_div_one_div] at hmono
  have hz1 : 0 < (NormedSpace.exp ((-β : ℂ) • (G.g₀ : ℂ) • Q)).trace.re := by
    apply trace_exp_pos
    have := IsHermitian.real_smul_complex hQH (-β)
    simpa using this
  have hz2 : 0 < cellZ G β := lt_of_lt_of_le (by norm_num) (two_le_cellZ G β)
  have hlog : Real.log (cellZ G β) ≤
      Real.log (NormedSpace.exp ((-β : ℂ) • (G.g₀ : ℂ) • Q)).trace.re := by
    have hb : 0 < 1 / β := by positivity
    unfold cellZ
    nlinarith
  have hle := (Real.log_le_log_iff hz2 hz1).1 hlog
  refine hle.trans ?_
  have h1 : G.proj * NormedSpace.exp ((-β : ℂ) • (G.g₀ : ℂ) • Q) = G.proj := by
    refine mul_exp_of_mul_eq_zero ?_
    rw [Matrix.mul_smul, Matrix.mul_smul, hQ, Matrix.mul_sub, Matrix.mul_one, proj_mul_proj,
      sub_self, smul_zero, smul_zero]
  have h2 : Q * NormedSpace.exp ((-β : ℂ) • (G.g₀ : ℂ) • Q) = Complex.exp (-β * G.g₀) • Q := by
    rw [smul_smul]
    exact proj_mul_exp_smul (one_sub_proj_sq G) _
  have h3 : NormedSpace.exp ((-β : ℂ) • (G.g₀ : ℂ) • Q) =
      G.proj + Complex.exp (-β * G.g₀) • Q := by
    rw [← h1, ← h2, ← Matrix.add_mul, hQ, add_sub_cancel, Matrix.one_mul]
  have h4 : Complex.exp (-β * G.g₀) = ((Real.exp (-β * G.g₀) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h3, Matrix.trace_add, Matrix.trace_smul, proj_trace, h4, hQ, Matrix.trace_sub, proj_trace,
    Matrix.trace_one, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  simp only [Complex.sub_re, Complex.natCast_re, Complex.re_ofNat]
  nlinarith [Real.exp_pos (-β * G.g₀)]

/-- The logarithms of the partition functions at the temperatures `2T` and `T`. -/
theorem log_cellZ_sub_le (G : GoodCell S) {T : ℝ} (hT : 0 < T) :
    Real.log (cellZ G (1 / (2 * T))) - Real.log (cellZ G (1 / T)) ≤
      (Fintype.card (Finset (Mode 0 1 C)) : ℝ) / G.g₀ * T := by
  set D : ℝ := ((Fintype.card (Finset (Mode 0 1 C)) : ℕ) : ℝ) with hD
  have hg := G.g₀_pos
  have h1 := cellZ_le G (β := 1 / (2 * T)) (by positivity)
  have h2 := two_le_cellZ G (1 / T)
  have h2' := two_le_cellZ G (1 / (2 * T))
  rw [← hD] at h1
  have hD0 : 0 ≤ D := by positivity
  set y := G.g₀ / (2 * T) with hy
  have hy0 : 0 < y := by positivity
  have he : Real.exp (-(1 / (2 * T)) * G.g₀) ≤ y⁻¹ := by
    have h3 : -(1 / (2 * T)) * G.g₀ = -y := by rw [hy]; ring
    rw [h3, Real.exp_neg]
    exact inv_anti₀ hy0 (by linarith [Real.add_one_le_exp y])
  rw [← Real.log_div (by linarith) (by linarith)]
  have h4 := Real.log_le_sub_one_of_pos
    (div_pos (by linarith : 0 < cellZ G (1 / (2 * T))) (by linarith : 0 < cellZ G (1 / T)))
  refine h4.trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  have h5 : y⁻¹ = 2 * T / G.g₀ := by rw [hy, inv_div]
  have h6 : D * Real.exp (-(1 / (2 * T)) * G.g₀) ≤ D * (2 * T / G.g₀) := by
    rw [← h5]
    exact mul_le_mul_of_nonneg_left he hD0
  have h7 : 0 ≤ D / G.g₀ * T := by positivity
  have h8 : D * (2 * T / G.g₀) = 2 * (D / G.g₀ * T) := by ring
  nlinarith

end Doublet

/-! ### The cells without hopping -/

section Lattice

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] {S : CellData C}

theorem cellMap_commute_of_ne (S : CellData C) {x y : Torus d L} (hxy : x ≠ y) {X : CellOp C}
    (hX : IsEvenOp X) (Y : CellOp C) : Commute (cellMap S x X) (cellMap S y Y) :=
  cellMap_commute S hX (P := {y}) (by simpa using hxy) (cellMap_mem S y Y)

theorem exp_list_sum {n α : Type*} [Fintype n] [DecidableEq n] (g : α → Matrix n n ℂ)
    (hg : ∀ a b, Commute (g a) (g b)) (l : List α) :
    NormedSpace.exp (l.map g).sum = (l.map fun a => NormedSpace.exp (g a)).prod := by
  induction l with
  | nil => simp [NormedSpace.exp_zero]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, ← ih]
    refine Matrix.exp_add_of_commute _ _ ?_
    refine Commute.list_sum_right _ _ fun X hX => ?_
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hX
    exact hg a b

/-- `𝒦 = ∑_x k_x`, the cells without hopping. -/
noncomputable def bigK (G : GoodCell S) (d L : ℕ) [NeZero d] [NeZero L] : Op (Mode d L C) :=
  ∑ x : Torus d L, cellMap S x G.h₀

theorem cellMap_isHermitian (S : CellData C) (x : Torus d L) {X : CellOp C}
    (hX : X.IsHermitian) : (cellMap S x X).IsHermitian := by
  have h := map_star (cellMap S x) X
  rw [show star X = X from hX] at h
  exact h.symm

theorem bigK_isHermitian (G : GoodCell S) : (bigK G d L).IsHermitian :=
  isHermitian_finset_sum _ _ fun x _ => cellMap_isHermitian S x (h₀_isHermitian G)

theorem trace_exp_bigK (G : GoodCell S) (β : ℝ) :
    (NormedSpace.exp ((-β : ℂ) • bigK G d L)).trace.re =
      cellZ G β ^ Fintype.card (Torus d L) := by
  have hH : ((-β : ℂ) • G.h₀).IsHermitian := by
    have := IsHermitian.real_smul_complex (h₀_isHermitian G) (-β)
    simpa using this
  have heven : IsEvenOp (NormedSpace.exp ((-β : ℂ) • G.h₀)) :=
    isEvenOp_iff_commute.2 (((isEvenOp_iff_commute.1 (isEvenOp_h₀ G)).smul_right _).exp_right)
  have h1 : (-β : ℂ) • bigK G d L =
      ((Finset.univ : Finset (Torus d L)).toList.map
        fun x => cellMap S x ((-β : ℂ) • G.h₀)).sum := by
    rw [Finset.sum_map_toList]
    unfold bigK
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => (map_smul _ _ _).symm
  have hcomm : ∀ x y : Torus d L, Commute (cellMap S x ((-β : ℂ) • G.h₀))
      (cellMap S y ((-β : ℂ) • G.h₀)) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      exact Commute.refl _
    · exact cellMap_commute_of_ne S hxy ((isEvenOp_h₀ G).smul _) _
  rw [h1, exp_list_sum _ hcomm]
  simp only [← cellMap_exp]
  rw [trace_prod_cellMap S _ fun _ => heven, Finset.prod_const, Finset.card_univ]
  have hz : (NormedSpace.exp ((-β : ℂ) • G.h₀)).trace = (cellZ G β : ℂ) := by
    have h2 := (Complex.le_def.1 (exp_posSemidef hH).trace_nonneg).2
    exact Complex.ext rfl (by simpa using h2.symm)
  rw [hz, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Half of the energy costs a free energy of the order `T²` for each cell. -/
theorem freeEnergy_bigK_le (G : GoodCell S) {T : ℝ} (hT : 0 ≤ T) :
    freeEnergyAt T (bigK G d L) ≤ freeEnergyAt T ((1 / 2 : ℂ) • bigK G d L) +
      Fintype.card (Torus d L) * (Fintype.card (Finset (Mode 0 1 C)) / G.g₀) * T ^ 2 := by
  have hhalf : ((1 / 2 : ℂ) • bigK G d L).IsHermitian := by
    have := IsHermitian.real_smul_complex (bigK_isHermitian (d := d) (L := L) G) (1 / 2)
    simpa using this
  refine freeEnergyAt_le_of_pos (bigK_isHermitian G) hhalf
    (g := fun T => Fintype.card (Torus d L) * (Fintype.card (Finset (Mode 0 1 C)) / G.g₀) * T ^ 2)
    (by fun_prop) ?_ hT
  intro T hT
  rw [freeEnergyAt_of_pos _ hT, freeEnergyAt_of_pos _ hT, trace_exp_bigK]
  have h1 : (-(1 / T : ℝ) : ℂ) • (1 / 2 : ℂ) • bigK G d L =
      (-(1 / (2 * T) : ℝ) : ℂ) • bigK G d L := by
    rw [smul_smul]
    congr 1
    push_cast
    ring
  rw [h1, trace_exp_bigK, Real.log_pow, Real.log_pow]
  have h2 := log_cellZ_sub_le G hT
  have hN : (0 : ℝ) ≤ Fintype.card (Torus d L) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hN hT.le)]

end Lattice

end Exc

end MeissnerFlux
