-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.LoopsCells
public import MeissnerFlux.Proofs.LoopsExpand

/-!
# The model of Section 11 as a system of parities and hops
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace LoopSystem

variable {d L : ℕ} [NeZero d] [NeZero L] {ι : Type} [Fintype ι]

/-- The first cell of a bond. -/
def bp (b : Torus d L × Fin d) : Torus d L := b.1

/-- The second cell of a bond. -/
def bq (b : Torus d L × Fin d) : Torus d L := b.1 + unitVec b.2

/-- The bonds of the plane. -/
def OnPlane (b : Torus d L × Fin d) : Prop := b.2 = 0 ∧ b.1 0 = -1

theorem bp_ne_bq (hL : 3 ≤ L) (b : Torus d L × Fin d) : bp b ≠ bq b := by
  have : Fact (1 < L) := ⟨by omega⟩
  intro h
  have h1 := congrFun h b.2
  simp [bp, bq, unitVec] at h1

/-! ### The gauge transformation -/

theorem star_exp_I (r : ℝ) :
    star (Complex.exp (Complex.I * r)) = Complex.exp (-(Complex.I * r)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

theorem exp_I_mul_star (r : ℝ) :
    Complex.exp (Complex.I * r) * star (Complex.exp (Complex.I * r)) = 1 := by
  rw [star_exp_I, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- The phase of an electron in the cell `x`. -/
noncomputable def cellPhase (θ : ℝ) (x : Torus d L) : ℂ :=
  Complex.exp (Complex.I * (θ / L * (x 0).val : ℝ))

/-- The gauge transformation that moves the flux to the plane. -/
noncomputable def gauge (d L : ℕ) [NeZero d] [NeZero L] (ι : Type) [Fintype ι] (θ : ℝ) :
    Op (LMode d L ι) :=
  Matrix.diagonal fun s => ∏ m ∈ s, cellPhase θ m.cell

theorem prod_phase_mul_star (θ : ℝ) (s : Finset (LMode d L ι)) :
    (∏ m ∈ s, cellPhase θ m.cell) * star (∏ m ∈ s, cellPhase θ m.cell) = 1 := by
  rw [star_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun m _ => exp_I_mul_star _

theorem gauge_mul_conjTranspose (θ : ℝ) : gauge d L ι θ * (gauge d L ι θ)ᴴ = 1 := by
  rw [gauge, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext s
  exact prod_phase_mul_star θ s

theorem gauge_conjTranspose_mul (θ : ℝ) : (gauge d L ι θ)ᴴ * gauge d L ι θ = 1 :=
  mul_eq_one_comm.1 (gauge_mul_conjTranspose θ)

theorem gauge_conj_apply (θ : ℝ) (X : Op (LMode d L ι)) (s t : Finset (LMode d L ι)) :
    (gauge d L ι θ * X * (gauge d L ι θ)ᴴ) s t =
      (∏ m ∈ s, cellPhase θ m.cell) * X s t * star (∏ m ∈ t, cellPhase θ m.cell) := by
  rw [gauge, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

theorem gauge_conj_cre_mul_ann (θ : ℝ) (m m' : LMode d L ι) :
    gauge d L ι θ * (cre m * ann m') * (gauge d L ι θ)ᴴ =
      (cellPhase θ m.cell * star (cellPhase θ m'.cell)) • (cre m * ann m') := by
  ext s t
  rw [gauge_conj_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : (cre m * ann m') s t = 0
  · rw [h, mul_zero, zero_mul, mul_zero]
  · obtain ⟨h1, h2, h3⟩ := cre_mul_ann_ne h
    rw [← Finset.mul_prod_erase s _ h1, ← Finset.mul_prod_erase t _ h2, h3, star_mul]
    have h4 := prod_phase_mul_star θ (t.erase m')
    calc cellPhase θ m.cell * (∏ m ∈ t.erase m', cellPhase θ m.cell) * (cre m * ann m') s t *
          (star (∏ m ∈ t.erase m', cellPhase θ m.cell) * star (cellPhase θ m'.cell))
        = cellPhase θ m.cell * star (cellPhase θ m'.cell) * (cre m * ann m') s t *
          ((∏ m ∈ t.erase m', cellPhase θ m.cell) *
            star (∏ m ∈ t.erase m', cellPhase θ m.cell)) := by ring
      _ = _ := by rw [h4, mul_one]

theorem val_add_one (hL : 3 ≤ L) (a : ZMod L) (ha : a ≠ -1) : (a + 1).val = a.val + 1 := by
  have : Fact (1 < L) := ⟨by omega⟩
  have h1 : (a + 1).val = (a.val + 1) % L := by rw [ZMod.val_add, ZMod.val_one]
  have h2 := ZMod.val_lt a
  rcases Nat.lt_or_ge (a.val + 1) L with h3 | h3
  · rw [h1, Nat.mod_eq_of_lt h3]
  · have h4 : a.val + 1 = L := by omega
    rw [h4, Nat.mod_self] at h1
    exact absurd (eq_neg_of_add_eq_zero_left ((ZMod.val_eq_zero _).1 h1)) ha

theorem val_neg_one' (hL : 3 ≤ L) : (-1 : ZMod L).val + 1 = L := by
  have : Fact (1 < L) := ⟨by omega⟩
  have h1 : ((-1 : ZMod L) + 1).val = ((-1 : ZMod L).val + 1) % L := by
    rw [ZMod.val_add, ZMod.val_one]
  have h2 := ZMod.val_lt (-1 : ZMod L)
  rw [neg_add_cancel, ZMod.val_zero] at h1
  have h3 := Nat.dvd_of_mod_eq_zero h1.symm
  exact Nat.le_antisymm (by omega) (Nat.le_of_dvd (by omega) h3)

open scoped Classical in
theorem phase_shift (hL : 3 ≤ L) (θ : ℝ) (x : Torus d L) :
    Complex.exp (Complex.I * (θ / L : ℝ)) *
      (cellPhase θ x * star (cellPhase θ (x + unitVec 0))) =
        if x 0 = -1 then Complex.exp (Complex.I * θ) else 1 := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h0 : (x + unitVec 0 : Torus d L) 0 = x 0 + 1 := by simp [unitVec]
  rw [cellPhase, cellPhase, h0, star_exp_I, ← Complex.exp_add, ← Complex.exp_add]
  split_ifs with h
  · congr 1
    have h1 : ((-1 : ZMod L).val : ℝ) = L - 1 := by
      have := val_neg_one' hL
      have h2 : ((-1 : ZMod L).val : ℝ) + 1 = L := by exact_mod_cast this
      linarith
    rw [h, neg_add_cancel, ZMod.val_zero, h1]
    have h3 : θ / L + θ / L * (L - 1) = θ := by field_simp; ring
    calc Complex.I * ((θ / L : ℝ) : ℂ) + (Complex.I * ((θ / L * (L - 1) : ℝ) : ℂ) +
          -(Complex.I * ((θ / L * ((0 : ℕ) : ℝ) : ℝ) : ℂ)))
        = Complex.I * ((θ / L + θ / L * (L - 1) : ℝ) : ℂ) := by push_cast; ring
      _ = Complex.I * θ := by rw [h3]
  · rw [val_add_one hL _ h, ← Complex.exp_zero]
    congr 1
    push_cast
    ring

variable (S : LoopSystem d L ι)

open scoped Classical in
/-- The hopping on the bond `b` after the gauge transformation. -/
noncomputable def hopG (θ : ℝ) (b : Torus d L × Fin d) : Op (LMode d L ι) :=
  (if OnPlane b then Complex.exp (Complex.I * θ) else 1) • S.hopPart b.1 b.2 +
    (if OnPlane b then Complex.exp (-(Complex.I * θ)) else 1) • (S.hopPart b.1 b.2)ᴴ

theorem hopG_isHermitian (θ : ℝ) (b : Torus d L × Fin d) : (S.hopG θ b).IsHermitian := by
  rw [Matrix.IsHermitian, hopG, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, add_comm]
  split_ifs
  · rw [star_exp_I, ← star_exp_I θ, star_star]
  · simp

open scoped Classical in
theorem hopG_add_pi (θ : ℝ) (b : Torus d L × Fin d) :
    S.hopG (θ + Real.pi) b = (if OnPlane b then (-1 : ℂ) else 1) • S.hopG θ b := by
  have h1 : Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) = -Complex.exp (Complex.I * θ) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ),
      Complex.exp_pi_mul_I, mul_neg_one]
  have h2 : Complex.exp (-(Complex.I * ((θ + Real.pi : ℝ) : ℂ))) =
      -Complex.exp (-(Complex.I * θ)) := by
    rw [← star_exp_I, h1, star_neg, star_exp_I]
  unfold hopG
  split_ifs
  · rw [h1, h2, smul_add, smul_smul, smul_smul, neg_one_mul, neg_one_mul]
  · simp only [one_smul]

theorem gauge_conj_hopPart (θ : ℝ) (x : Torus d L) (j : Fin d) :
    gauge d L ι θ * S.hopPart x j * (gauge d L ι θ)ᴴ =
      (cellPhase θ x * star (cellPhase θ (x + unitVec j))) • S.hopPart x j := by
  simp only [hopPart, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Matrix.mul_smul,
    Matrix.smul_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [gauge_conj_cre_mul_ann, smul_comm]

theorem gauge_conj_hopFlux (hL : 3 ≤ L) (θ : ℝ) (b : Torus d L × Fin d) :
    gauge d L ι θ * S.hopFlux θ b.1 b.2 * (gauge d L ι θ)ᴴ = S.hopG θ b := by
  classical
  obtain ⟨x, j⟩ := b
  have hT := S.gauge_conj_hopPart θ x j
  set c := cellPhase θ x * star (cellPhase θ (x + unitVec j)) with hc
  have hT' : gauge d L ι θ * (S.hopPart x j)ᴴ * (gauge d L ι θ)ᴴ = star c • (S.hopPart x j)ᴴ := by
    have h1 := congrArg Matrix.conjTranspose hT
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, ← Matrix.mul_assoc] at h1
  unfold hopFlux hopG
  by_cases hj : j = 0
  · subst hj
    have h1 := phase_shift hL θ x
    rw [← hc] at h1
    have h2 := congrArg star h1
    rw [star_mul, star_exp_I, mul_comm] at h2
    have h3 : OnPlane (x, (0 : Fin d)) ↔ x 0 = -1 := by simp [OnPlane]
    simp only [ite_true, h3]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, hT, hT', smul_smul, smul_smul, h1, h2]
    split_ifs
    · rw [star_exp_I]
    · rw [star_one]
  · have h1 : c = 1 := by
      have h2 : (x + unitVec j : Torus d L) 0 = x 0 := by
        simp [unitVec, Ne.symm hj]
      rw [hc, cellPhase, cellPhase, h2]
      exact exp_I_mul_star _
    have h3 : ¬ OnPlane (x, j) := fun h => hj h.1
    simp only [ite_eq_right hj, ite_eq_right h3]
    rw [Matrix.mul_add, Matrix.add_mul, hT, hT', h1, star_one]

theorem gauge_conj_h (θ : ℝ) (x : Torus d L) :
    gauge d L ι θ * S.h x * (gauge d L ι θ)ᴴ = S.h x := by
  ext s t
  rw [gauge_conj_apply]
  by_cases h : S.h x s t = 0
  · rw [h, mul_zero, zero_mul]
  · obtain ⟨h1, h2⟩ := S.h_ne h
    have h3 : ∀ s : Finset (LMode d L ι), ∏ m ∈ s, cellPhase θ m.cell =
        cellPhase θ x ^ (s.filter fun m => m.cell = x).card *
          ∏ m ∈ s.filter fun m => m.cell ≠ x, cellPhase θ m.cell := fun s => by
      rw [← Finset.prod_filter_mul_prod_filter_not s fun m => m.cell = x]
      congr 1
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun m hm => by rw [(Finset.mem_filter.1 hm).2]
    have h4 : ∏ m ∈ s, cellPhase θ m.cell = ∏ m ∈ t, cellPhase θ m.cell := by
      rw [h3 s, h3 t, h1, h2]
    rw [h4, mul_right_comm, prod_phase_mul_star, one_mul]

/-- The trace of the exponential after the gauge transformation. -/
theorem trace_exp_ham (hL : 3 ≤ L) (a : ℂ) (t' θ : ℝ) :
    (NormedSpace.exp (a • S.ham t' θ)).trace =
      (NormedSpace.exp (a • (∑ x, S.h x + (t' : ℂ) • ∑ b, S.hopG θ b))).trace := by
  set G := gauge d L ι θ with hG
  have h1 : G * Gᴴ = 1 := gauge_mul_conjTranspose θ
  have h2 : Gᴴ * G = 1 := gauge_conjTranspose_mul θ
  have hinv : G⁻¹ = Gᴴ := Matrix.inv_eq_right_inv h1
  have hunit : IsUnit G := ⟨⟨G, Gᴴ, h1, h2⟩, rfl⟩
  have h3 : G * (a • S.ham t' θ) * G⁻¹ =
      a • (∑ x, S.h x + (t' : ℂ) • ∑ b, S.hopG θ b) := by
    rw [hinv, Matrix.mul_smul, Matrix.smul_mul, ham, Matrix.mul_add, Matrix.add_mul,
      Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    · exact Finset.sum_congr rfl fun x _ => S.gauge_conj_h θ x
    · congr 1
      rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => S.gauge_conj_hopFlux hL θ (x, j)
  rw [← h3, Matrix.exp_conj _ _ hunit, hinv, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2,
    Matrix.one_mul]

open scoped MatrixOrder in
theorem posSemidef_of_norm_le {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {κ : ℝ}
    (h : ‖A‖ ≤ κ) : (((κ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Aᴴ * A).PosSemidef := by
  have h1 : (algebraMap ℝ (Matrix n n ℂ) (‖A‖ ^ 2) - Aᴴ * A).PosSemidef :=
    Matrix.le_iff.1 (CStarAlgebra.star_mul_le_algebraMap_norm_sq A)
  have h2 : ((((κ ^ 2 - ‖A‖ ^ 2 : ℝ)) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
    refine Matrix.PosSemidef.one.smul ?_
    have : 0 ≤ κ ^ 2 - ‖A‖ ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) h 2)
    exact_mod_cast this
  have h3 : ((κ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Aᴴ * A =
      (((κ ^ 2 - ‖A‖ ^ 2 : ℝ)) : ℂ) • (1 : Matrix n n ℂ) +
        (algebraMap ℝ (Matrix n n ℂ) (‖A‖ ^ 2) - Aᴴ * A) := by
    have h4 : algebraMap ℝ (Matrix n n ℂ) (‖A‖ ^ 2) =
        ((‖A‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext i j
      simp
    rw [h4, Complex.ofReal_sub]
    module
  rw [h3]
  exact h2.add h1

theorem hopG_norm (hL : 3 ≤ L) {κ : ℝ} (hκ : ∀ θ x j, ‖S.hopFlux θ x j‖ ≤ κ) (θ : ℝ)
    (b : Torus d L × Fin d) :
    (((κ ^ 2 : ℝ) : ℂ) • (1 : Op (LMode d L ι)) - (S.hopG θ b)ᴴ * S.hopG θ b).PosSemidef := by
  have h1 := (posSemidef_of_norm_le (hκ θ b.1 b.2)).mul_mul_conjTranspose_same (gauge d L ι θ)
  have h2 := gauge_mul_conjTranspose (d := d) (L := L) (ι := ι) θ
  have h3 := gauge_conjTranspose_mul (d := d) (L := L) (ι := ι) θ
  have h4 : (S.hopG θ b)ᴴ * S.hopG θ b =
      gauge d L ι θ * ((S.hopFlux θ b.1 b.2)ᴴ * S.hopFlux θ b.1 b.2) * (gauge d L ι θ)ᴴ := by
    rw [← S.gauge_conj_hopFlux hL, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc _ = gauge d L ι θ * (S.hopFlux θ b.1 b.2)ᴴ * ((gauge d L ι θ)ᴴ * gauge d L ι θ) *
          S.hopFlux θ b.1 b.2 * (gauge d L ι θ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h3, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h2,
    ← h4] at h1

/-! ### The parities -/

theorem oddCells_erase {s : Finset (LMode d L ι)} {m : LMode d L ι} (hm : m ∈ s)
    (x : Torus d L) : x ∈ oddCells (s.erase m) ↔ (x ∈ oddCells s ↔ x ≠ m.cell) := by
  rw [mem_oddCells, mem_oddCells, Finset.filter_erase]
  by_cases hx : x = m.cell
  · have h1 : m ∈ s.filter fun m => m.cell = x := Finset.mem_filter.2 ⟨hm, hx.symm⟩
    have h2 := Finset.card_erase_add_one h1
    rw [← h2, Nat.odd_add_one]
    tauto
  · have h1 : m ∉ s.filter fun m => m.cell = x := fun h => hx (Finset.mem_filter.1 h).2.symm
    rw [Finset.erase_eq_of_notMem h1]
    tauto

theorem hopPart_ne {x : Torus d L} {j : Fin d} {s t : Finset (LMode d L ι)}
    (h : S.hopPart x j s t ≠ 0) (y : Torus d L) :
    (y ∈ oddCells s ↔ y ≠ x) ↔ (y ∈ oddCells t ↔ y ≠ x + unitVec j) := by
  unfold hopPart at h
  rw [Matrix.sum_apply] at h
  obtain ⟨i, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at h
  obtain ⟨k, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.smul_apply, smul_eq_mul] at h
  obtain ⟨h1, h2, h3⟩ := cre_mul_ann_ne (right_ne_zero_of_mul h)
  rw [← oddCells_erase h1 y, ← oddCells_erase h2 y, h3]

theorem hopG_apply (hL : 3 ≤ L) (θ : ℝ) (b : Torus d L × Fin d) (s t : Finset (LMode d L ι))
    (hst : oddCells s ≠ symmDiff (oddCells t) {bp b, bq b}) : S.hopG θ b s t = 0 := by
  have hpq := bp_ne_bq hL b
  have key : ∀ s t : Finset (LMode d L ι), S.hopPart b.1 b.2 s t ≠ 0 →
      ∀ y, (y ∈ oddCells s ↔ (y ∈ oddCells t ↔ ¬ (y = bp b ∨ y = bq b))) := by
    intro s t h y
    have h1 := S.hopPart_ne h y
    have h2 : ¬ (y = bp b ∧ y = bq b) := fun h => hpq (h.1.symm.trans h.2)
    change (y ∈ oddCells s ↔ y ≠ bp b) ↔ (y ∈ oddCells t ↔ y ≠ bq b) at h1
    tauto
  have h1 : ∀ s t : Finset (LMode d L ι), (∀ y, (y ∈ oddCells s ↔
      (y ∈ oddCells t ↔ ¬ (y = bp b ∨ y = bq b)))) →
        oddCells s = symmDiff (oddCells t) {bp b, bq b} := by
    intro s t h
    ext y
    rw [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    have := h y
    tauto
  have h2 : S.hopPart b.1 b.2 s t = 0 := by
    by_contra h
    exact hst (h1 s t (key s t h))
  have h3 : S.hopPart b.1 b.2 t s = 0 := by
    by_contra h
    refine hst (h1 s t fun y => ?_)
    have := key t s h y
    tauto
  rw [hopG, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
    h2, h3]
  simp

theorem hopG_mem (θ : ℝ) (b : Torus d L × Fin d) {x : Torus d L} (h1 : bp b ≠ x)
    (h2 : bq b ≠ x) : S.hopG θ b ∈ modeAlg {m : LMode d L ι | m.cell = x}ᶜ := by
  have h3 : S.hopPart b.1 b.2 ∈ modeAlg {m : LMode d L ι | m.cell = x}ᶜ := by
    unfold hopPart
    refine Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun k _ =>
      Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (cre_mem_modeAlg ?_) (ann_mem_modeAlg ?_)) _
    · exact h1
    · exact h2
  exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ h3 _)
    (Subalgebra.smul_mem _ (conjTranspose_mem_modeAlg h3) _)

theorem sum_h_isHermitian (F : Finset (Torus d L)) : (∑ x ∈ F, S.h x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun x _ => (S.h_isHermitian x).eq

/-- The operators of one time step of the length `δ`. -/
noncomputable def hopData (hL : 3 ≤ L) (δ t' θ : ℝ) :
    Loops.HopData (V := Torus d L) (B := Torus d L × Fin d) bp bq (Finset (LMode d L ι)) where
  o := oddCells
  E := NormedSpace.exp (((-(δ / 2) : ℝ) : ℂ) • ∑ x, S.h x)
  K b := ((δ * t' : ℝ) : ℂ) • S.hopG θ b
  E_herm := (Loops.isHermitian_real_smul (S.sum_h_isHermitian _) _).exp
  K_herm b := Loops.isHermitian_real_smul (S.hopG_isHermitian θ b) _
  E_apply s t hst := by
    set P : Op (LMode d L ι) := Matrix.diagonal fun u => if oddCells u = oddCells s then 1 else 0
      with hP
    have h1 : ∀ x, Commute P (S.h x) := fun x => by
      change P * S.h x = S.h x * P
      ext u v
      rw [hP, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h : S.h x u v = 0
      · simp [h]
      · rw [S.h_oddCells h, mul_comm]
    have h2 : P * NormedSpace.exp (((-(δ / 2) : ℝ) : ℂ) • ∑ x, S.h x) =
        NormedSpace.exp (((-(δ / 2) : ℝ) : ℂ) • ∑ x, S.h x) * P :=
      ((Commute.sum_right _ _ _ fun x _ => h1 x).smul_right _).exp_right
    have h3 := congrFun (congrFun h2 s) t
    rw [hP, Matrix.diagonal_mul, Matrix.mul_diagonal, ite_eq_left rfl, one_mul,
      ite_eq_right fun h => hst h.symm, mul_zero] at h3
    exact h3
  K_apply b s t hst := by
    rw [Matrix.smul_apply, S.hopG_apply hL θ b s t hst, smul_zero]

/-! ### Odd cells cost energy -/

theorem proj_empty (D : Loops.HopData (V := Torus d L) (B := Torus d L × Fin d) bp bq
    (Finset (LMode d L ι))) : D.proj ∅ = 1 := by
  simp [Loops.HopData.proj]

theorem proj_insert (D : Loops.HopData (V := Torus d L) (B := Torus d L × Fin d) bp bq
    (Finset (LMode d L ι))) (hD : D.o = oddCells) (x : Torus d L) (W : Finset (Torus d L)) :
    D.proj (insert x W) = oddP x * D.proj W := by
  rw [Loops.HopData.proj, Loops.HopData.proj, oddP, Matrix.diagonal_mul_diagonal, hD]
  congr 1
  funext s
  by_cases h1 : x ∈ oddCells s <;> by_cases h2 : W ⊆ oddCells s <;>
    simp [Finset.insert_subset_iff, h1, h2]

theorem proj_mem (D : Loops.HopData (V := Torus d L) (B := Torus d L × Fin d) bp bq
    (Finset (LMode d L ι))) (hD : D.o = oddCells) (x : Torus d L) (W : Finset (Torus d L))
    (hx : x ∉ W) : D.proj W ∈ modeAlg {m : LMode d L ι | m.cell = x}ᶜ := by
  induction W using Finset.induction_on with
  | empty => rw [proj_empty]; exact Subalgebra.one_mem _
  | insert y W hy ih =>
    rw [proj_insert D hD]
    refine Subalgebra.mul_mem _ (modeAlg_mono ?_ (oddP_mem y))
      (ih fun h => hx (Finset.mem_insert_of_mem h))
    intro m hm hm'
    exact hx (Finset.mem_insert.2 (Or.inl ((show m.cell = x from hm').symm.trans hm)))

/-- Odd cells cost energy. -/
theorem hopData_dec (hL : 3 ≤ L) (N : ℕ) (hN : Even N) (δ t' θ : ℝ) (hδ : 0 ≤ δ) {Q : ℝ}
    (hQ : 2 ^ Fintype.card ι * Real.exp (-(N * δ * S.g)) ≤ Q) (U W : Finset (Torus d L))
    (hWU : W ⊆ U) :
    ((S.hopData hL δ t' θ).proj W * (S.hopData hL δ t' θ).stepU U ^ N).trace.re ≤
      Q ^ W.card * ((S.hopData hL δ t' θ).stepU U ^ N).trace.re := by
  classical
  set D := S.hopData hL δ t' θ with hDdef
  have hDo : D.o = oddCells := rfl
  have hQ0 : 0 ≤ Q := le_trans (by positivity) hQ
  induction W using Finset.induction_on with
  | empty => rw [proj_empty, Matrix.one_mul, Finset.card_empty, pow_zero, one_mul]
  | insert x W hx ih =>
    have hxU : x ∈ U := hWU (Finset.mem_insert_self x W)
    have hWU' : W ⊆ U := fun y hy => hWU (Finset.mem_insert_of_mem hy)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (ih hWU') hQ0).trans_eq ?_)
    swap
    · rw [Finset.card_insert_of_notMem hx, pow_succ]; ring
    set C : Set (LMode d L ι) := {m | m.cell = x} with hC
    -- the factors of the step operator
    set c : ℂ := ((-(δ / 2) : ℝ) : ℂ) with hc
    set e := NormedSpace.exp (c • S.h x) with he
    set E' := NormedSpace.exp (c • ∑ y ∈ Finset.univ.erase x, S.h y) with hE'
    set X : Op (LMode d L ι) := 1 - ∑ b with bp b ∉ U ∧ bq b ∉ U, D.K b with hX
    have hrest : (∑ y ∈ Finset.univ.erase x, S.h y) ∈ modeAlg Cᶜ := by
      refine Subalgebra.sum_mem _ fun y hy => modeAlg_mono ?_ (S.h_mem' y)
      intro m hm hm'
      exact (Finset.mem_erase.1 hy).1 ((show m.cell = y from hm).symm.trans hm')
    have hE'mem : E' ∈ modeAlg Cᶜ := exp_mem_modeAlg (Subalgebra.smul_mem _ hrest _)
    have hXmem : X ∈ modeAlg Cᶜ := by
      refine Subalgebra.sub_mem _ (Subalgebra.one_mem _) (Subalgebra.sum_mem _ fun b hb => ?_)
      have h1 := (Finset.mem_filter.1 hb).2
      exact Subalgebra.smul_mem _ (S.hopG_mem θ b (fun h => h1.1 (h ▸ hxU))
        fun h => h1.2 (h ▸ hxU)) _
    have hemem : e ∈ modeAlg C := exp_mem_modeAlg (Subalgebra.smul_mem _ (S.h_mem' x) _)
    have heeven : IsEvenOp e := isEvenOp_exp (S.h_isEvenOp x) c
    have hcomm : ∀ Y ∈ modeAlg Cᶜ, Commute e Y := fun Y hY => commute_of_even hemem hY heeven
    have hEfac : D.E = e * E' := by
      change NormedSpace.exp (c • ∑ x, S.h x) = _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), smul_add]
      refine Matrix.exp_add_of_commute _ _ (Commute.smul_left (Commute.smul_right ?_ _) _)
      exact commute_of_even (S.h_mem' x) hrest (S.h_isEvenOp x)
    set R := E' * X * E' with hR
    have hRmem : R ∈ modeAlg Cᶜ :=
      Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hE'mem hXmem) hE'mem
    have hstep : D.stepU U = (e * e) * R := by
      have h1 : D.stepU U = D.E * X * D.E := rfl
      rw [h1, hEfac, hR]
      calc e * E' * X * (e * E') = e * (E' * X * e) * E' := by simp only [Matrix.mul_assoc]
        _ = e * (e * (E' * X)) * E' := by
          rw [← (hcomm _ (Subalgebra.mul_mem _ hE'mem hXmem)).eq]
        _ = _ := by simp only [Matrix.mul_assoc]
    set eN := NormedSpace.exp ((-((N * δ : ℝ) : ℂ)) • S.h x) with heN
    have hpow : D.stepU U ^ N = eN * R ^ N := by
      have h1 : (e * e) ^ N = eN := by
        rw [← pow_two, ← pow_mul, he, Loops.exp_pow, heN, hc]
        congr 2
        push_cast
        ring
      rw [hstep, ((hcomm R hRmem).mul_left (hcomm R hRmem)).mul_pow, h1]
    have heNmem : eN ∈ modeAlg C := exp_mem_modeAlg (Subalgebra.smul_mem _ (S.h_mem' x) _)
    have hPmem := proj_mem D hDo x W hx
    set Y := D.proj W * R ^ N with hY
    have hYmem : Y ∈ modeAlg Cᶜ :=
      Subalgebra.mul_mem _ hPmem (Subalgebra.pow_mem _ hRmem N)
    have hprod : D.proj W * D.stepU U ^ N = eN * Y := by
      have h1 : eN * D.proj W = D.proj W * eN :=
        commute_of_even heNmem hPmem (isEvenOp_exp (S.h_isEvenOp x) _)
      rw [hpow, ← Matrix.mul_assoc, ← h1, Matrix.mul_assoc]
    -- the traces
    have h1 := trace_mul_of_disjoint heNmem hYmem
    have h2 := trace_mul_of_disjoint (Subalgebra.mul_mem _ (oddP_mem x) heNmem) hYmem
    have h3 := S.cell_ratio x (β := N * δ) (Q := Q) (by positivity) hQ
    have hsq := Loops.exp_eq_sq (S.h_isHermitian x) (-(N * δ))
    rw [Complex.ofReal_neg] at hsq
    have hreal : ∀ Z : Op (LMode d L ι), Z.PosSemidef → Z.trace = (Z.trace.re : ℂ) := fun Z hZ =>
      Complex.ext rfl (Complex.le_def.1 hZ.trace_nonneg).2.symm
    have hpos1 : eN.PosSemidef := by
      rw [heN, hsq]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have hpos2 : (oddP x * eN).PosSemidef := by
      have h4 : oddP x * eN = oddP x * eN * (oddP x)ᴴ := by
        rw [(oddP_posSemidef x).1.eq, Matrix.mul_assoc]
        have h5 : Commute (oddP x) eN := ((S.oddP_commute_h x x).smul_right _).exp_right
        rw [← h5.eq, ← Matrix.mul_assoc, oddP_mul_oddP]
      rw [h4]
      exact hpos1.mul_mul_conjTranspose_same _
    have hpos3 : 0 ≤ (D.proj W * D.stepU U ^ N).trace.re := by
      refine Loops.trace_mul_re_nonneg ?_ ?_
      · have h4 := Matrix.posSemidef_conjTranspose_mul_self (D.proj W)
        rwa [(D.proj_isHermitian W).eq, D.proj_mul_proj] at h4
      · obtain ⟨k, hk⟩ := hN
        have h4 := Matrix.posSemidef_conjTranspose_mul_self (D.stepU U ^ k)
        rwa [((D.stepU_isHermitian U).pow k).eq, ← pow_add, ← hk] at h4
    have h4 : ∀ k : ℕ, (2 : ℂ) ^ k = ((2 ^ k : ℝ) : ℂ) := fun k => by push_cast; rfl
    rw [← hprod, hreal _ hpos1, h4] at h1
    rw [Matrix.mul_assoc, ← hprod, ← Matrix.mul_assoc, ← proj_insert D hDo, hreal _ hpos2,
      h4] at h2
    have h5 := congrArg Complex.re h1
    have h6 := congrArg Complex.re h2
    rw [Complex.re_mul_ofReal, Complex.re_ofReal_mul] at h5 h6
    have h7 : (0 : ℝ) < 2 ^ Fintype.card (LMode d L ι) := by positivity
    have h8 : 0 ≤ Y.trace.re := by
      by_contra hneg
      have h9 : 0 ≤ eN.trace.re := (Complex.le_def.1 hpos1.trace_nonneg).1
      have h10 : 0 ≤ eN.trace.re * Y.trace.re := h5 ▸ mul_nonneg hpos3 h7.le
      have h11 : 0 < eN.trace.re := by
        have h12 := S.le_trace_cell x (N * δ)
        have h13 : 0 < eN.trace.re * 2 ^ Fintype.card ι := by
          refine lt_of_lt_of_le ?_ (by simpa [heN] using h12)
          positivity
        exact pos_of_mul_pos_left h13 (by positivity)
      push Not at hneg
      nlinarith [mul_neg_of_pos_of_neg h11 hneg]
    refine le_of_mul_le_mul_right ?_ h7
    rw [h6, mul_assoc, h5, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h8
    simpa [heN] using h3

end LoopSystem

end MeissnerFlux
