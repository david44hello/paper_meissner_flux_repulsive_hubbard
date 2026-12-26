-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.OneScaleSpin

/-!
# The energy of the effective interaction in matched states, and the weight of the pair field
-/

@[expose] public section

namespace MeissnerFlux.OneScale

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] {S : CellData C}

variable (G : GoodCell S)

/-! ### The images of the spin operators -/

/-- The image of a matrix unit in the lattice. -/
noncomputable def lun (x : Torus d L) (r s : Bool) : Op (Mode d L C) := cellMap S x (munit G r s)

theorem psi_eq (x : Torus d L) (a : Matrix Bool Bool ℂ) (ha : a true true + a false false = 0) :
    psi G x a = a true true • lun G x true true + a false false • lun G x false false +
      ((eps x : ℤ) : ℂ) • (a true false • lun G x true false + a false true • lun G x false true) := by
  unfold psi lun
  rw [cpsi_eq, ha, zero_smul, smul_zero, add_zero]
  simp only [map_add, map_smul]

theorem psi_X (x : Torus d L) : psi G x pauliX =
    (((eps x : ℤ) : ℂ) * (1 / 2)) • (lun G x true false + lun G x false true) := by
  rw [psi_eq G x _ (by simp [pauliX])]
  simp only [pauliX, ite_true, reduceCtorEq, ite_false]
  module

theorem psi_Y (x : Torus d L) : psi G x pauliY =
    (((eps x : ℤ) : ℂ) * (Complex.I / 2)) • (lun G x false true - lun G x true false) := by
  rw [psi_eq G x _ (by simp [pauliY])]
  simp only [pauliY, ite_true, reduceCtorEq, ite_false]
  module

theorem psi_Z (x : Torus d L) : psi G x pauliZ =
    (1 / 2 : ℂ) • (lun G x true true - lun G x false false) := by
  rw [psi_eq G x _ (by simp [pauliZ])]
  simp only [pauliZ, ite_true, reduceCtorEq, ite_false]
  module

theorem dbl_eq (x : Torus d L) : dbl G x = lun G x true true + lun G x false false := by
  unfold dbl lun
  rw [proj_eq, map_add]

theorem lun_true (x : Torus d L) :
    lun G x true true = (1 / 2 : ℂ) • (1 - excited G x) + psi G x pauliZ := by
  rw [psi_Z, excited_eq, dbl_eq]
  module

theorem lun_false (x : Torus d L) :
    lun G x false false = (1 / 2 : ℂ) • (1 - excited G x) - psi G x pauliZ := by
  rw [psi_Z, excited_eq, dbl_eq]
  module

/-- The mean of the four couplings of the densities. -/
noncomputable def Kbar : ℝ := (coupK G.h₀ G.o G.o + 2 * coupK G.h₀ G.o G.p + coupK G.h₀ G.p G.p) / 4

theorem coupK_symm (h : CellOp C) (v w : Finset (Mode 0 1 C) → ℝ) : coupK h v w = coupK h w v := by
  unfold coupK
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  ring

/-- `K_z` is an integral of squares. -/
theorem Kz_nonneg : 0 ≤ G.Kz := by
  have key : ∀ q' q : LIdx C, ∃ w : ℝ, 0 ≤ w ∧
      wsum G q' q true true true true + wsum G q' q false false false false -
        2 * wsum G q' q true true false false = (w : ℂ) := by
    intro q' q
    refine ⟨∫ τ in Set.Ioi (0 : ℝ),
      ((fs G q' q true true τ).re - (fs G q' q false false τ).re) ^ 2,
      MeasureTheory.integral_nonneg fun τ => sq_nonneg _, ?_⟩
    rw [← integral_complex_ofReal, wsum_eq, wsum_eq, wsum_eq,
      ← MeasureTheory.integral_add (fs_integrable G _ _ _ _ _ _) (fs_integrable G _ _ _ _ _ _),
      ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_sub
        ((fs_integrable G _ _ _ _ _ _).fun_add (fs_integrable G _ _ _ _ _ _))
        ((fs_integrable G _ _ _ _ _ _).const_mul 2)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    dsimp only
    rw [Complex.ofReal_pow, Complex.ofReal_sub, ← fs_real, ← fs_real]
    ring
  choose w hw0 hw using key
  have h1 : (G.Kz : ℂ) = ((∑ a : Mode 0 1 C, ∑ a' : Mode 0 1 C,
      (w (a', true) (a, false) + w (a', false) (a, true)) : ℝ) : ℂ) := by
    have h2 : (G.Kz : ℂ) = (coupK G.h₀ (vec G true) (vec G true) : ℂ) +
        (coupK G.h₀ (vec G false) (vec G false) : ℂ) -
          2 * (coupK G.h₀ (vec G true) (vec G false) : ℂ) := by
      simp [GoodCell.Kz, vec]
    rw [h2, coupK_eq, coupK_eq, coupK_eq, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← hw, ← hw]
    ring
  rw [Complex.ofReal_inj.1 h1]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ => add_nonneg (hw0 _ _) (hw0 _ _)

/-- **Lemma 7.1** for two cells of different parity. -/
theorem eff_eq {x y : Torus d L} (hy : eps y = -eps x) :
    -eff G x y = (-(2 * G.u : ℝ) : ℂ) • (psi G x pauliX * psi G y pauliX -
        psi G x pauliY * psi G y pauliY) -
      (G.Kz : ℂ) • (psi G x pauliZ * psi G y pauliZ) -
      ((G.K1 / 2 : ℝ) : ℂ) • (psi G x pauliZ + psi G y pauliZ) - (Kbar G : ℂ) • 1 +
      ((G.K1 / 2 : ℝ) : ℂ) • (psi G x pauliZ * excited G y +
        excited G x * psi G y pauliZ) +
      (Kbar G : ℂ) • (excited G x + (1 - excited G x) * excited G y) := by
  have he := unit_sq (eps x)
  have hXX : psi G x pauliX * psi G y pauliX = (-(1 / 4) : ℂ) •
      ((lun G x true false + lun G x false true) * (lun G y true false + lun G y false true)) := by
    rw [psi_X, psi_X, hy, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    push_cast
    linear_combination (-(1 / 4) : ℂ) * he
  have hYY : psi G x pauliY * psi G y pauliY = (1 / 4 : ℂ) •
      ((lun G x false true - lun G x true false) * (lun G y false true - lun G y true false)) := by
    rw [psi_Y, psi_Y, hy, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    push_cast
    linear_combination (-(Complex.I ^ 2 / 4) : ℂ) * he - (1 / 4 : ℂ) * Complex.I_sq
  have hK := coupK_symm G.h₀ G.p G.o
  have hdiag : ∀ (k₁ k₂ k₃ : ℂ), k₁ • (lun G x true true * lun G y true true) +
      k₂ • (lun G x true true * lun G y false false) +
      k₂ • (lun G x false false * lun G y true true) +
      k₃ • (lun G x false false * lun G y false false) =
      (k₁ + k₃ - 2 * k₂) • (psi G x pauliZ * psi G y pauliZ) +
        ((k₁ - k₃) / 2) • (psi G x pauliZ + psi G y pauliZ) + ((k₁ + 2 * k₂ + k₃) / 4) • 1 -
        ((k₁ - k₃) / 2) • (psi G x pauliZ * excited G y + excited G x * psi G y pauliZ) -
        ((k₁ + 2 * k₂ + k₃) / 4) • (excited G x + (1 - excited G x) * excited G y) := by
    intro k₁ k₂ k₃
    rw [lun_true, lun_true, lun_false, lun_false]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub, smul_smul]
    module
  have heff : -eff G x y = (G.u : ℂ) • (lun G x true false * lun G y true false +
      lun G x false true * lun G y false true) -
      ((coupK G.h₀ G.o G.o : ℂ) • (lun G x true true * lun G y true true) +
        (coupK G.h₀ G.o G.p : ℂ) • (lun G x true true * lun G y false false) +
        (coupK G.h₀ G.o G.p : ℂ) • (lun G x false false * lun G y true true) +
        (coupK G.h₀ G.p G.p : ℂ) • (lun G x false false * lun G y false false)) := by
    unfold eff lun
    simp only [Fintype.sum_bool, cpl, ite_true, ite_false, reduceCtorEq, and_true, and_false,
      zero_smul, add_zero, zero_add, vec, Bool.false_eq_true, hK]
    module
  rw [heff, hdiag, hXX, hYY]
  have h1 : (G.Kz : ℂ) = coupK G.h₀ G.o G.o + coupK G.h₀ G.p G.p - 2 * coupK G.h₀ G.o G.p := by
    simp [GoodCell.Kz]
  have h2 : ((G.K1 / 2 : ℝ) : ℂ) = (coupK G.h₀ G.o G.o - coupK G.h₀ G.p G.p) / 2 := by
    simp [GoodCell.K1]
  have h3 : (Kbar G : ℂ) =
      (coupK G.h₀ G.o G.o + 2 * coupK G.h₀ G.o G.p + coupK G.h₀ G.p G.p) / 4 := by
    simp [Kbar]
  rw [h1, h2, h3]
  push_cast
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, smul_add, smul_sub,
    smul_smul]
  module

/-- **Lemma 7.1** in the lattice. -/
theorem beff_eq (hL : Even L) (b : Bond d L) :
    -beff G b = (-(2 * G.u : ℝ) : ℂ) • (psi G b.1 pauliX * psi G (bondEnd b) pauliX -
        psi G b.1 pauliY * psi G (bondEnd b) pauliY) -
      (G.Kz : ℂ) • (psi G b.1 pauliZ * psi G (bondEnd b) pauliZ) -
      ((G.K1 / 2 : ℝ) : ℂ) • (psi G b.1 pauliZ + psi G (bondEnd b) pauliZ) - (Kbar G : ℂ) • 1 +
      ((G.K1 / 2 : ℝ) : ℂ) • (psi G b.1 pauliZ * excited G (bondEnd b) +
        excited G b.1 * psi G (bondEnd b) pauliZ) +
      (Kbar G : ℂ) • (excited G b.1 + (1 - excited G b.1) * excited G (bondEnd b)) :=
  eff_eq G (eps_add_unitVec hL b.1 b.2)

/-- The bound for `S^z`. -/
noncomputable def zC : ℝ := ‖(1 / 2 : ℂ) • (munit G true true - munit G false false)‖

theorem norm_psi_Z (x : Torus d L) : ‖psi G x pauliZ‖ = zC G := by
  have h : psi G x pauliZ =
      cellMap S x ((1 / 2 : ℂ) • (munit G true true - munit G false false)) := by
    rw [psi_Z, map_smul, map_sub]
    rfl
  rw [h, norm_cellMap]
  rfl

theorem zC_nonneg : 0 ≤ zC G := norm_nonneg _

/-- The energy of the sites. -/
noncomputable def gcell (C : Type) [Fintype C] (μ : ℝ) : CellOp C :=
  (-μ : ℂ) • (cellNum C - (Fintype.card C : ℂ) • 1)

/-- The norm of the number of electrons, counted from half filling. -/
noncomputable def nC (C : Type) [Fintype C] : ℝ := ‖cellNum C - (Fintype.card C : ℂ) • 1‖

variable {G} {D : Op (Mode d L C)} {E : SpinOp d L} {q : ℝ}

theorem norm_one_le {n : Type*} [Fintype n] [DecidableEq n] : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  have h3 : ‖(1 : Matrix n n ℂ)‖ * ‖(1 : Matrix n n ℂ)‖ = ‖(1 : Matrix n n ℂ)‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_one, Matrix.mul_one]
  nlinarith [norm_nonneg (1 : Matrix n n ℂ)]

theorem IsCalm.abs_exc (hD : IsCalm G D q) (x : Torus d L) :
    |(D * excited G x).trace.re| ≤ q := by
  have h := hD.norm_mul_exc x 1
  rw [Matrix.one_mul] at h
  refine (Complex.abs_re_le_norm _).trans (h.trans ?_)
  nlinarith [hD.nonneg, norm_one_le (n := Finset (Mode d L C))]

/-- The mean value of the effective interaction of one bond. -/
theorem bond_energy (hL : Even L) (hL4 : 4 ≤ L) (hD : IsCalm G D q) (hDE : Matched G D E)
    (b : Bond d L) :
    |-(D * beff G b).trace.re - (-(2 * G.u) * ((E * (spinX b.1 * spinX (bondEnd b))).trace.re -
        (E * (spinY b.1 * spinY (bondEnd b))).trace.re) -
      G.Kz * (E * (spinZ b.1 * spinZ (bondEnd b))).trace.re -
      G.K1 / 2 * ((E * spinZ b.1).trace.re + (E * spinZ (bondEnd b)).trace.re) - Kbar G)| ≤
      (|G.K1| * zC G + 3 * |Kbar G|) * q := by
  have hne := bond_ne hL4 b
  have h1 : (D * (psi G b.1 pauliZ * excited G (bondEnd b))).trace.re ∈
      Set.Icc (-(zC G * q)) (zC G * q) := by
    have h := hD.norm_mul_exc (bondEnd b) (psi G b.1 pauliZ)
    rw [norm_psi_Z] at h
    exact abs_le.1 ((Complex.abs_re_le_norm _).trans h)
  have h2 : (D * (excited G b.1 * psi G (bondEnd b) pauliZ)).trace.re ∈
      Set.Icc (-(zC G * q)) (zC G * q) := by
    have h := hD.norm_exc_mul b.1 (psi G (bondEnd b) pauliZ)
    rw [norm_psi_Z] at h
    exact abs_le.1 ((Complex.abs_re_le_norm _).trans h)
  have h3 := hD.abs_exc b.1
  have h4 : |(D * ((1 - excited G b.1) * excited G (bondEnd b))).trace.re| ≤ q := by
    have h := hD.norm_mul_exc (bondEnd b) (1 - excited G b.1)
    refine (Complex.abs_re_le_norm _).trans (h.trans ?_)
    have h5 : ‖1 - excited G b.1‖ ≤ 1 := by
      rw [excited_eq, sub_sub_cancel]
      exact norm_dbl_le _
    nlinarith [hD.nonneg]
  have h5 : -(D * beff G b).trace.re = (D * -beff G b).trace.re := by
    rw [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
  have h6 : (D * -beff G b).trace.re =
      (-(2 * G.u) * ((E * (spinX b.1 * spinX (bondEnd b))).trace.re -
        (E * (spinY b.1 * spinY (bondEnd b))).trace.re) -
      G.Kz * (E * (spinZ b.1 * spinZ (bondEnd b))).trace.re -
      G.K1 / 2 * ((E * spinZ b.1).trace.re + (E * spinZ (bondEnd b)).trace.re) - Kbar G) +
      (G.K1 / 2 * ((D * (psi G b.1 pauliZ * excited G (bondEnd b))).trace.re +
        (D * (excited G b.1 * psi G (bondEnd b) pauliZ)).trace.re) +
      Kbar G * ((D * excited G b.1).trace.re +
        (D * ((1 - excited G b.1) * excited G (bondEnd b))).trace.re)) := by
    unfold spinX spinY spinZ
    rw [hDE.two _ _ hne, hDE.two _ _ hne, hDE.two _ _ hne, hDE.one, hDE.one, beff_eq G hL]
    have h7 : (-(2 * G.u : ℝ) : ℂ) = ((-(2 * G.u) : ℝ) : ℂ) := by push_cast; ring
    rw [h7]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.sub_re,
      Complex.re_ofReal_mul, Matrix.mul_one, hD.dens.tr, Complex.one_re]
    ring
  rw [h5, h6, add_sub_cancel_left]
  have h8 : |(D * (psi G b.1 pauliZ * excited G (bondEnd b))).trace.re +
      (D * (excited G b.1 * psi G (bondEnd b) pauliZ)).trace.re| ≤ 2 * (zC G * q) := by
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h9 : |(D * excited G b.1).trace.re +
      (D * ((1 - excited G b.1) * excited G (bondEnd b))).trace.re| ≤ 2 * q :=
    (abs_add_le _ _).trans (by linarith)
  have hq := hD.nonneg
  calc _ ≤ |G.K1 / 2| * (2 * (zC G * q)) + |Kbar G| * (2 * q) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        gcongr
    _ ≤ _ := by
        rw [abs_div, abs_two]
        nlinarith [mul_nonneg (abs_nonneg (Kbar G)) hq]

/-- The mean value of the energy of one site. -/
theorem site_energy (hD : IsCalm G D q) (hDE : Matched G D E) (μ : ℝ) (x : Torus d L) :
    |(D * cellMap S x (gcell C μ)).trace.re - (μ - 2 * μ * (E * spinZ x).trace.re)| ≤
      |μ| * (1 + nC C) * q := by
  obtain ⟨m, hm⟩ : ∃ m : CellOp C, m = cellNum C - (Fintype.card C : ℂ) • 1 := ⟨_, rfl⟩
  have h1 : m = m * (1 - G.proj) - (2 : ℂ) • munit G false false := by
    have h2 : m * G.proj = -(2 : ℂ) • munit G false false := by
      rw [hm, proj_eq, Matrix.sub_mul, Matrix.mul_add, num_mul_munit, num_mul_munit,
        Matrix.smul_mul, Matrix.one_mul]
      simp only [num, ite_true, Bool.false_eq_true, ite_false]
      module
    rw [Matrix.mul_sub, h2, Matrix.mul_one]
    module
  have h3 : cellMap S x (gcell C μ) = ((-μ : ℝ) : ℂ) • (cellMap S x m * excited G x) +
      ((μ : ℝ) : ℂ) • (1 - excited G x) - ((2 * μ : ℝ) : ℂ) • psi G x pauliZ := by
    have h4 : cellMap S x m = cellMap S x m * excited G x - (2 : ℂ) • lun G x false false := by
      conv_lhs => rw [h1, map_sub, map_mul, map_smul]
      rfl
    unfold gcell
    rw [← hm, map_smul]
    conv_lhs => rw [h4, lun_false]
    push_cast
    module
  have h5 : (D * cellMap S x (gcell C μ)).trace.re - (μ - 2 * μ * (E * spinZ x).trace.re) =
      -μ * (D * (cellMap S x m * excited G x)).trace.re - μ * (D * excited G x).trace.re := by
    unfold spinZ
    rw [hDE.one, h3]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.sub_re,
      Complex.re_ofReal_mul, Matrix.mul_one, hD.dens.tr, Complex.one_re]
    ring
  have h6 : |(D * (cellMap S x m * excited G x)).trace.re| ≤ nC C * q := by
    have h := hD.norm_mul_exc x (cellMap S x m)
    rw [norm_cellMap] at h
    unfold nC
    rw [← hm]
    exact (Complex.abs_re_le_norm _).trans h
  have h7 := hD.abs_exc x
  rw [h5]
  calc _ ≤ |-μ * (D * (cellMap S x m * excited G x)).trace.re| +
        |μ * (D * excited G x).trace.re| := abs_sub _ _
    _ ≤ |μ| * (nC C * q) + |μ| * q := by
        rw [abs_mul, abs_mul, abs_neg]
        gcongr
    _ = _ := by ring

/-- The constant of the energy. -/
noncomputable def eC (G : GoodCell S) (d : ℕ) (Cν : ℝ) : ℝ :=
  d * (|G.K1| * zC G + 3 * |Kbar G|) + Cν * (1 + nC C)

/-- **The energy of matched states.** -/
theorem energy_match (hL : Even L) (hL4 : 4 ≤ L) (hD : IsCalm G D q) (hDE : Matched G D E)
    {t' μ Cν : ℝ} (ht' : 0 < t') (hμ : |μ| ≤ Cν * t' ^ 2) :
    |-(t' ^ 2 * ∑ b : Bond d L, (D * beff G b).trace.re) +
        ∑ x : Torus d L, (D * cellMap S x (gcell C μ)).trace.re -
      (t' ^ 2 * (2 * G.u) * (E * spinHam d L (G.Kz / (2 * G.u))
          ((μ / t' ^ 2 + d / 2 * G.K1) / G.u)).trace.re +
        (μ - t' ^ 2 * d * Kbar G) * (L : ℝ) ^ d)| ≤ eC G d Cν * t' ^ 2 * q * (L : ℝ) ^ d := by
  have hq := hD.nonneg
  have hu : 0 < G.u := G.u_pos
  have ht2 : 0 < t' ^ 2 := by positivity
  have hnC : 0 ≤ nC C := norm_nonneg _
  obtain ⟨sX, hsX⟩ : ∃ s, s = ∑ b : Bond d L,
    (E * (spinX b.1 * spinX (bondEnd b))).trace.re := ⟨_, rfl⟩
  obtain ⟨sY, hsY⟩ : ∃ s, s = ∑ b : Bond d L,
    (E * (spinY b.1 * spinY (bondEnd b))).trace.re := ⟨_, rfl⟩
  obtain ⟨sZ, hsZ⟩ : ∃ s, s = ∑ b : Bond d L,
    (E * (spinZ b.1 * spinZ (bondEnd b))).trace.re := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ s, s = ∑ x : Torus d L, (E * spinZ x).trace.re := ⟨_, rfl⟩
  have hz1 : ∑ b : Bond d L, (E * spinZ b.1).trace.re = d * z := by
    rw [Fintype.sum_prod_type_right, hz]
    simp
  have hz2 : ∑ b : Bond d L, (E * spinZ (bondEnd b)).trace.re = d * z := by
    rw [Fintype.sum_prod_type_right, hz]
    have h1 : ∀ j : Fin d, ∑ x : Torus d L, (E * spinZ (bondEnd (x, j))).trace.re =
        ∑ x : Torus d L, (E * spinZ x).trace.re := fun j =>
      Equiv.sum_comp (Equiv.addRight (unitVec j : Torus d L)) fun x => (E * spinZ x).trace.re
    simp [h1]
  have hham : (E * spinHam d L (G.Kz / (2 * G.u))
      ((μ / t' ^ 2 + d / 2 * G.K1) / G.u)).trace.re =
      -(sX - sY + G.Kz / (2 * G.u) * sZ) - (μ / t' ^ 2 + d / 2 * G.K1) / G.u * z := by
    unfold spinHam
    rw [← Fintype.sum_prod_type' (f := fun (x : Torus d L) (j : Fin d) =>
      spinX x * spinX (x + unitVec j) - spinY x * spinY (x + unitVec j) +
        ((G.Kz / (2 * G.u) : ℝ) : ℂ) • (spinZ x * spinZ (x + unitVec j)))]
    simp only [Matrix.mul_sub, Matrix.mul_neg, Matrix.trace_sub, Matrix.trace_neg,
      Finset.mul_sum, Matrix.trace_sum, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.neg_re, Complex.re_sum,
      Complex.add_re, Complex.re_ofReal_mul]
    rw [hsX, hsY, hsZ, hz, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    rfl
  have hB : |∑ b : Bond d L, (-(D * beff G b).trace.re -
      (-(2 * G.u) * ((E * (spinX b.1 * spinX (bondEnd b))).trace.re -
        (E * (spinY b.1 * spinY (bondEnd b))).trace.re) -
      G.Kz * (E * (spinZ b.1 * spinZ (bondEnd b))).trace.re -
      G.K1 / 2 * ((E * spinZ b.1).trace.re + (E * spinZ (bondEnd b)).trace.re) - Kbar G))| ≤
        (L : ℝ) ^ d * d * ((|G.K1| * zC G + 3 * |Kbar G|) * q) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun b _ => bond_energy hL hL4 hD hDE b).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul, card_torus]
  have hG : |∑ x : Torus d L, ((D * cellMap S x (gcell C μ)).trace.re -
      (μ - 2 * μ * (E * spinZ x).trace.re))| ≤ (L : ℝ) ^ d * (|μ| * (1 + nC C) * q) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun x _ => site_energy hD hDE μ x).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_torus]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, card_torus, hz1, hz2, ← hsX, ← hsY, ← hsZ, ← hz] at hB hG
  have hid : -(t' ^ 2 * ∑ b : Bond d L, (D * beff G b).trace.re) +
        ∑ x : Torus d L, (D * cellMap S x (gcell C μ)).trace.re -
      (t' ^ 2 * (2 * G.u) * (E * spinHam d L (G.Kz / (2 * G.u))
          ((μ / t' ^ 2 + d / 2 * G.K1) / G.u)).trace.re +
        (μ - t' ^ 2 * d * Kbar G) * (L : ℝ) ^ d) =
      t' ^ 2 * (-∑ b : Bond d L, (D * beff G b).trace.re -
        (-(2 * G.u) * (sX - sY) - G.Kz * sZ - G.K1 / 2 * (d * z + d * z) -
          (L : ℝ) ^ d * d * Kbar G)) +
      (∑ x : Torus d L, (D * cellMap S x (gcell C μ)).trace.re -
        ((L : ℝ) ^ d * μ - 2 * μ * z)) := by
    rw [hham]
    field_simp
    ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos ht2]
  have h3 := mul_le_mul_of_nonneg_left hB ht2.le
  have h4 : (L : ℝ) ^ d * (|μ| * (1 + nC C) * q) ≤
      (L : ℝ) ^ d * (Cν * t' ^ 2 * (1 + nC C) * q) := by gcongr
  refine (add_le_add h3 (hG.trans h4)).trans (le_of_eq ?_)
  unfold eC
  ring

/-- **The weight of the pair field**, Lemma 7.6. -/
theorem weight_match (hD : IsCalm G D q) (hDE : Matched G D E) (k : Torus d L) :
    (E * ((spinT k)ᴴ * spinT k)).trace.re ≤
      (D * ((fourierOp (pairP G) k)ᴴ * fourierOp (pairP G) k)).trace.re + q ^ 2 := by
  classical
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (((L : ℝ) ^ d)⁻¹.sqrt : ℂ) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Torus d L → ℂ, ∀ x, e x = Complex.exp (Complex.I * dotK k x) :=
    ⟨_, fun _ => rfl⟩
  have hL0 : (0 : ℝ) < (L : ℝ) ^ d := by
    have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  have hzz : star z * z = ((((L : ℝ) ^ d)⁻¹ : ℝ) : ℂ) := by
    have h1 : star z = z := by
      rw [hz]
      exact Complex.conj_ofReal _
    rw [h1, hz, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have hee : ∀ x, star (e x) * e x = 1 := by
    intro x
    rw [he]
    have h1 : star (Complex.exp (Complex.I * dotK k x)) =
        Complex.exp (-(Complex.I * dotK k x)) := conj_exp_I _
    rw [h1, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hexp : ∀ {n : Type} [Fintype n] [DecidableEq n] (F : Matrix n n ℂ)
      (X : Torus d L → Matrix n n ℂ), (F * ((z • ∑ x, e x • X x)ᴴ * (z • ∑ x, e x • X x))).trace =
        star z * z * ∑ x, ∑ y, star (e x) * e y * (F * ((X x)ᴴ * X y)).trace := by
    intro n _ _ F X
    have h1 : (∑ x, e x • X x)ᴴ * ∑ x, e x • X x =
        ∑ x, ∑ y, (star (e x) * e y) • ((X x)ᴴ * X y) := by
      rw [Matrix.conjTranspose_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul _ z, smul_smul, h1,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hspin : spinT k = z • ∑ x, e x • siteOp x ((2 : ℂ) • pauliX) := by
    unfold spinT
    rw [← hz]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [he]
    congr 1
    ext s t
    rw [Matrix.smul_apply]
    unfold spinX siteOp
    split_ifs <;> simp
  have hP : ∀ x : Torus d L, pairP G x = psi G x ((2 : ℂ) • pauliX) := by
    intro x
    rw [psi_eq G x _ (by simp [pauliX])]
    unfold pairP
    rw [flip_eq, map_add]
    simp only [pauliX, Matrix.smul_apply, ite_true, reduceCtorEq, ite_false, smul_eq_mul]
    unfold lun
    module
  have hpair : fourierOp (pairP G) k = z • ∑ x, e x • psi G x ((2 : ℂ) • pauliX) := by
    unfold fourierOp
    rw [← hz]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [he, hP]
  obtain ⟨a, ha⟩ : ∃ a : Matrix Bool Bool ℂ, a = (2 : ℂ) • pauliX := ⟨_, rfl⟩
  have hah : aᴴ = a := by
    rw [ha]
    ext i j
    cases i <;> cases j <;> simp [pauliX]
  have haa : a * a = 1 := by
    rw [ha]
    ext i j
    cases i <;> cases j <;> simp [pauliX, Matrix.mul_apply]
  have hsa : ∀ x : Torus d L, (siteOp x a)ᴴ = siteOp x a := by
    intro x
    ext s t
    rw [Matrix.conjTranspose_apply]
    unfold siteOp
    by_cases h : ∀ y, y ≠ x → s y = t y
    · rw [ite_eq_left h, ite_eq_left fun y hy => (h y hy).symm]
      exact congrFun (congrFun hah (s x)) (t x)
    · rw [ite_eq_right h, ite_eq_right fun h' => h fun y hy => (h' y hy).symm, star_zero]
  have hss : ∀ x : Torus d L, siteOp x a * siteOp x a = 1 := by
    intro x
    rw [siteOp_eq_tens, tens_mul, ← tens_one]
    congr 1
    funext y
    split_ifs
    · exact haa
    · exact Matrix.mul_one _
  have hpa : ∀ x : Torus d L, (psi G x a)ᴴ = psi G x a := by
    intro x
    rw [ha, ← hP]
    unfold pairP
    rw [Matrix.conjTranspose_smul, cellMap_adjoint, flip_eq, Matrix.conjTranspose_add,
      munit_adjoint, munit_adjoint, add_comm]
    congr 1
    exact conj_unit _
  have hpp : ∀ x : Torus d L, psi G x a * psi G x a = 1 - excited G x := by
    intro x
    rw [ha, ← hP]
    unfold pairP
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, unit_sq, one_smul, ← map_mul, flip_eq,
      excited_eq, sub_sub_cancel]
    unfold dbl
    congr 1
    rw [proj_eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, munit_mul, munit_mul, munit_mul,
      munit_mul]
    simp [add_comm]
  have hEtr : E.trace = 1 := by
    have h1 := hDE.one 0 1
    rw [siteOp_eq_tens, psi_one, Matrix.mul_one, hD.dens.tr] at h1
    simp only [ite_self] at h1
    rwa [tens_one, Matrix.mul_one] at h1
  rw [hspin, hpair, ← ha, hexp, hexp]
  have hdiff : ∀ x y, star (e x) * e y * (E * ((siteOp x a)ᴴ * siteOp y a)).trace =
      star (e x) * e y * (D * ((psi G x a)ᴴ * psi G y a)).trace +
        if y = x then (D * excited G x).trace else 0 := by
    intro x y
    rw [hsa, hpa]
    split_ifs with h
    · subst h
      rw [hee, hss, hpp, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hEtr,
        hD.dens.tr]
      ring
    · rw [hDE.two x y (Ne.symm h), add_zero]
  simp only [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_add, Complex.add_re, hzz]
  refine add_le_add_right ?_ _
  rw [Complex.re_ofReal_mul, Complex.re_sum]
  have h1 : ∑ x : Torus d L, (D * excited G x).trace.re ≤ (L : ℝ) ^ d * q ^ 2 := by
    refine (Finset.sum_le_sum fun x _ => hD.exc x).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_torus]
  calc _ ≤ ((L : ℝ) ^ d)⁻¹ * ((L : ℝ) ^ d * q ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = q ^ 2 := by field_simp

end MeissnerFlux.OneScale
