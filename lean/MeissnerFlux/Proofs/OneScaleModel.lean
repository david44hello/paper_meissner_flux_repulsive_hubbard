-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.OneScaleEnergy
public import MeissnerFlux.Proofs.Excited

/-!
# The effective spin state of the thermal state of the model
-/

@[expose] public section

namespace MeissnerFlux.OneScale

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] {S : CellData C}

/-! ### The operators of one electron -/

/-- The annihilation operators as images of odd operators of one cell. -/
theorem exists_letter (S : CellData C) (x : Torus d L) (i : C) (σ : Spin) :
    ∃ X : CellOp C, IsOddOp X ∧ ‖X‖ = ‖(ann ⟨0, i, σ⟩ : CellOp C)‖ ∧ cellMap S x X = c x i σ ∧
      cellNum C * X = X * cellNum C + (-((eps x : ℤ) : ℂ)) • X := by
  by_cases hx : eps x = 1
  · refine ⟨ann ⟨0, i, σ⟩, isOddOp_ann _, rfl, cellMap_ann_of_even S hx i σ, ?_⟩
    rw [hx, num_comm_ann]
    simp
  · have hx' : eps x = -1 := (eps_eq_or x).resolve_left hx
    refine ⟨((S.kappa i : ℤ) : ℂ) • cre ⟨0, i, σ⟩, (isOddOp_cre _).smul _, ?_, ?_, ?_⟩
    · rw [norm_smul, cre, Matrix.l2_opNorm_conjTranspose]
      have h : ‖((S.kappa i : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (S.kappa i) with h | h <;> simp [h]
      rw [h, one_mul]
    · rw [map_smul, cellMap_cre_of_odd S hx, smul_smul, unit_sq, one_smul]
    · rw [hx', Matrix.mul_smul, num_comm_cre, Matrix.smul_mul]
      simp

theorem c_oddAt (S : CellData C) (x : Torus d L) (i : C) (σ : Spin) : OddAt S x (c x i σ) := by
  obtain ⟨X, hX, _, h, _⟩ := exists_letter S x i σ
  rw [← h]
  exact oddAt_cellMap x hX

theorem c_evenAt (S : CellData C) {x y : Torus d L} (hxy : x ≠ y) (i : C) (σ : Spin) :
    EvenAt S x (c y i σ) := by
  obtain ⟨X, _, _, h, _⟩ := exists_letter S y i σ
  rw [← h]
  exact evenAt_cellMap hxy X

theorem EvenAt.adjoint {x : Torus d L} {X : Op (Mode d L C)} (hX : EvenAt S x X) :
    EvenAt S x Xᴴ := by
  unfold EvenAt at *
  have h := congrArg Matrix.conjTranspose hX
  have hp : (cpar S x)ᴴ = cpar S x := by
    unfold cpar
    rw [cellMap_adjoint, parity_adjoint]
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hp, ← Matrix.mul_assoc] at h

include S in
theorem norm_c (x : Torus d L) (i : C) (σ : Spin) :
    ‖(c x i σ : Op (Mode d L C))‖ = ‖(ann ⟨0, i, σ⟩ : CellOp C)‖ := by
  obtain ⟨X, _, hn, h, _⟩ := exists_letter S x i σ
  rw [← h, norm_cellMap, hn]

include S in
theorem norm_cd (x : Torus d L) (i : C) (σ : Spin) :
    ‖(cd x i σ : Op (Mode d L C))‖ = ‖(ann ⟨0, i, σ⟩ : CellOp C)‖ := by
  rw [← norm_c (S := S) x i σ]
  exact Matrix.l2_opNorm_conjTranspose _

include S in
theorem totalNum_c (x : Torus d L) (i : C) (σ : Spin) :
    totalNum d L C * c x i σ = c x i σ * totalNum d L C - c x i σ := by
  obtain ⟨X, _, _, h, hz⟩ := exists_letter S x i σ
  have h1 := totalNum_cellMap (S := S) x hz
  rw [h, mul_neg, unit_sq] at h1
  rw [h1]
  simp [sub_eq_add_neg]

theorem totalNum_adjoint : (totalNum d L C)ᴴ = totalNum d L C := by
  unfold totalNum
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun m _ => (Matrix.isHermitian_conjTranspose_mul_self (ann m)).eq

include S in
theorem totalNum_cd (x : Torus d L) (i : C) (σ : Spin) :
    totalNum d L C * cd x i σ = cd x i σ * totalNum d L C + cd x i σ := by
  have h := congrArg Matrix.conjTranspose (totalNum_c (S := S) x i σ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    totalNum_adjoint] at h
  change cd x i σ * totalNum d L C = totalNum d L C * cd x i σ - cd x i σ at h
  rw [h, sub_add_cancel]

theorem totalNum_commute_hop (S : CellData C) (x : Torus d L) (j : Fin d) (A : ℝ) :
    Commute (totalNum d L C) (hop S x j A) := by
  have key : ∀ (y z : Torus d L) (i : C) (σ : Spin),
      Commute (totalNum d L C) (cd y i σ * c z i σ) := by
    intro y z i σ
    change _ * _ = _ * _
    rw [← Matrix.mul_assoc, totalNum_cd (S := S), Matrix.add_mul, Matrix.mul_assoc,
      totalNum_c (S := S), Matrix.mul_sub, Matrix.mul_assoc]
    abel
  unfold hop
  exact (Commute.sum_right _ _ _ fun i _ => (Commute.sum_right _ _ _ fun σ _ =>
    ((key _ _ i σ).smul_right _).add_right ((key _ _ i σ).smul_right _)).smul_right _).smul_right _

/-- The bound for the change of the hopping with the potential. -/
noncomputable def hopC (C : Type) [Fintype C] : ℝ := ∑ i : C, ∑ σ : Spin,
  2 * (‖(ann ⟨0, i, σ⟩ : CellOp C)‖ * ‖(ann ⟨0, i, σ⟩ : CellOp C)‖)

theorem hopC_nonneg : 0 ≤ hopC C := by unfold hopC; positivity

private lemma norm_exp_sub_one (A : ℝ) : ‖Complex.exp (Complex.I * A) - 1‖ ≤ |A| :=
  Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The change of the hopping with the potential is odd, and small for small potentials. -/
theorem hop_sub (S : CellData C) (hL4 : 4 ≤ L) (x : Torus d L) (j : Fin d) (A : ℝ) :
    OddAt S x (hop S x j A - hop S x j 0) ∧ ‖hop S x j A - hop S x j 0‖ ≤ hopC C * |A| := by
  have hne := ne_add_unitVec hL4 x j
  have h1 : hop S x j A - hop S x j 0 = ((bondSign x j : ℤ) : ℂ) • ∑ i : C,
      ((S.kappa i : ℤ) : ℂ) • ∑ σ : Spin,
        ((Complex.exp (Complex.I * A) - 1) • (cd x i σ * c (x + unitVec j) i σ) +
          (Complex.exp (-(Complex.I * A)) - 1) • (cd (x + unitVec j) i σ * c x i σ)) := by
    unfold hop
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero]
    module
  have hunit : ∀ u : ℤˣ, ‖((u : ℤ) : ℂ)‖ = 1 := by
    intro u
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  rw [h1]
  constructor
  · refine OddAt.smul _ (OddAt.sum _ fun i _ => OddAt.smul _ (OddAt.sum _ fun σ _ => ?_))
    have h2 : OddAt S x (cd x i σ * c (x + unitVec j) i σ) :=
      (c_oddAt S x i σ).adjoint.mul_even (c_evenAt S hne i σ)
    have h3 : OddAt S x (cd (x + unitVec j) i σ * c x i σ) :=
      (c_evenAt S hne i σ).adjoint.mul_odd (c_oddAt S x i σ)
    have h4 := h2.smul (Complex.exp (Complex.I * A) - 1)
    have h5 := h3.smul (Complex.exp (-(Complex.I * A)) - 1)
    unfold OddAt at *
    rw [Matrix.mul_add, Matrix.add_mul, h4, h5, neg_add]
  · have h2 : ‖Complex.exp (-(Complex.I * A)) - 1‖ ≤ |A| := by
      have h := norm_exp_sub_one (-A)
      rwa [Complex.ofReal_neg, mul_neg, abs_neg] at h
    rw [norm_smul, hunit, one_mul, hopC, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul, hunit, one_mul, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun σ _ => ?_
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h3 := Matrix.l2_opNorm_mul (cd x i σ) (c (x + unitVec j) i σ)
    have h4 := Matrix.l2_opNorm_mul (cd (x + unitVec j) i σ) (c x i σ)
    rw [norm_c (S := S), norm_cd (S := S)] at h3 h4
    have h5 := norm_exp_sub_one A
    calc _ ≤ |A| * (‖(ann ⟨0, i, σ⟩ : CellOp C)‖ * ‖(ann ⟨0, i, σ⟩ : CellOp C)‖) +
          |A| * (‖(ann ⟨0, i, σ⟩ : CellOp C)‖ * ‖(ann ⟨0, i, σ⟩ : CellOp C)‖) := by gcongr
      _ = _ := by ring

/-! ### The Hamiltonian -/

variable (G : GoodCell S)

/-- The Hamiltonian without the twist and without the constant. -/
noncomputable def hzero (d L : ℕ) [NeZero d] [NeZero L] (t' μ : ℝ) : Op (Mode d L C) :=
  ∑ x : Torus d L, cellMap S x G.h₀ + (t' : ℂ) • ∑ b : Bond d L, hop S b.1 b.2 0 +
    ∑ x : Torus d L, cellMap S x (gcell C μ)

theorem cellHam_shift (μ : ℝ) (x : Torus d L) : cellHam (S.shift μ) x =
    cellMap S x G.h₀ + cellMap S x (gcell C μ) + (G.E₀ : ℂ) • 1 := by
  have h1 : cellMatrix (S.shift μ) = G.h₀ + gcell C μ + (G.E₀ : ℂ) • 1 := by
    have h2 : cellMatrix (S.shift μ) = cellMatrix S + (shiftPoly C μ).eval singleCell :=
      cellPoly_eval_add _ _ _
    rw [h2, shiftPoly_eval]
    unfold GoodCell.h₀ gcell
    abel
  rw [cellHam_eq_cellMap, cellMap_congr (S := S.shift μ) (S' := S) rfl, h1, map_add, map_add, map_smul, map_one]

theorem hamTwist_split (t' μ α : ℝ) : hamTwist (S.shift μ) d L t' α =
    hzero G d L t' μ + ((G.E₀ * (L : ℝ) ^ d : ℝ) : ℂ) • 1 +
      (t' : ℂ) • ∑ b : Bond d L, (hop S b.1 b.2 (twist d L α b) - hop S b.1 b.2 0) := by
  have h1 : ∀ x : Torus d L, siteTerm (S.shift μ) 0 x =
      cellMap S x G.h₀ + cellMap S x (gcell C μ) + (G.E₀ : ℂ) • 1 := by
    intro x
    unfold siteTerm
    rw [cellHam_shift G, Complex.ofReal_zero, zero_smul, sub_zero]
  have h2 : ∀ b : Bond d L, hop (S.shift μ) b.1 b.2 (twist d L α b) =
      hop S b.1 b.2 (twist d L α b) := fun _ => rfl
  have h3 : ∑ _x : Torus d L, (G.E₀ : ℂ) • (1 : Op (Mode d L C)) =
      ((G.E₀ * (L : ℝ) ^ d : ℝ) : ℂ) • 1 := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm,
      ← card_torus]
    push_cast
    rfl
  unfold hamTwist hamGen hzero
  simp only [h1, h2, Finset.sum_add_distrib, h3, Finset.sum_sub_distrib]
  module

theorem hamTwist_commute (S : CellData C) (t' α : ℝ) :
    Commute (totalNum d L C) (hamTwist S d L t' α) := by
  unfold hamTwist hamGen siteTerm
  refine Commute.add_right (Commute.sum_right _ _ _ fun x _ => ?_)
    ((Commute.sum_right _ _ _ fun b _ => totalNum_commute_hop S _ _ _).smul_right _)
  rw [Complex.ofReal_zero, zero_smul, sub_zero, cellHam_eq_cellMap]
  have h1 : cellNum C * cellMatrix S = cellMatrix S * cellNum C + (0 : ℂ) • cellMatrix S := by
    rw [zero_smul, add_zero]
    exact cellNum_commute
  have h2 := totalNum_cellMap (S := S) x h1
  rw [mul_zero, zero_smul, add_zero] at h2
  exact h2

theorem hzero_isHermitian (t' μ : ℝ) : (hzero G d L t' μ).IsHermitian := by
  have h := hamGen_isHermitian (S.shift μ) t' 0 (twist d L 0)
  have h1 := hamTwist_split (d := d) (L := L) G t' μ 0
  have h2 : ∀ b : Bond d L, twist d L 0 b = 0 := fun b => by simp [twist]
  simp only [h2, sub_self, Finset.sum_const_zero, smul_zero, add_zero] at h1
  have h3 : hzero G d L t' μ =
      hamGen (S.shift μ) t' 0 (twist d L 0) - ((G.E₀ * (L : ℝ) ^ d : ℝ) : ℂ) • 1 := by
    change _ = hamTwist (S.shift μ) d L t' 0 - _
    rw [h1, add_sub_cancel_right]
  rw [h3]
  exact h.sub (IsHermitian.real_smul_complex Matrix.isHermitian_one _)

theorem spinHam_isHermitian (hL4 : 4 ≤ L) (Δ ζ : ℝ) : (spinHam d L Δ ζ).IsHermitian := by
  have h1 : ∀ (x : Torus d L) (a : Matrix Bool Bool ℂ), aᴴ = a → (siteOp x a)ᴴ = siteOp x a := by
    intro x a ha
    ext s t
    rw [Matrix.conjTranspose_apply]
    unfold siteOp
    by_cases h : ∀ y, y ≠ x → s y = t y
    · rw [ite_eq_left h, ite_eq_left fun y hy => (h y hy).symm]
      exact congrFun (congrFun ha (s x)) (t x)
    · rw [ite_eq_right h, ite_eq_right fun h' => h fun y hy => (h' y hy).symm, star_zero]
  have h2 : ∀ (x y : Torus d L) (a : Matrix Bool Bool ℂ), x ≠ y → aᴴ = a →
      (siteOp x a * siteOp y a).IsHermitian := by
    intro x y a hxy ha
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, h1 _ _ ha, h1 _ _ ha,
      siteOp_mul_eq_tens hxy, siteOp_mul_eq_tens hxy.symm]
    congr 1
    funext z
    by_cases hzx : z = x
    · simp [hzx, hxy]
    · by_cases hzy : z = y <;> simp [hzx, hzy]
  have hX : pauliXᴴ = pauliX := by
    ext i j
    cases i <;> cases j <;> simp [pauliX]
  have hY : pauliYᴴ = pauliY := by
    ext i j
    cases i <;> cases j <;> simp [pauliY] <;> ring
  have hZ : pauliZᴴ = pauliZ := by
    ext i j
    cases i <;> cases j <;> simp [pauliZ]
  unfold spinHam
  refine (isHermitian_finset_sum _ _ fun x _ => isHermitian_finset_sum _ _ fun j _ => ?_).neg.sub
    (IsHermitian.real_smul_complex (isHermitian_finset_sum _ _ fun x _ => h1 x _ hZ) _)
  have hne := ne_add_unitVec hL4 x j
  exact ((h2 _ _ _ hne hX).sub (h2 _ _ _ hne hY)).add
    (IsHermitian.real_smul_complex (h2 _ _ _ hne hZ) _)

/-! ### The state on the doublets has nearly minimal energy (Propositions 7.5 and 10.2) -/

/-- The logarithm of the dimension. -/
theorem log_card (d L : ℕ) [NeZero d] [NeZero L] (C : Type) [Fintype C] :
    Real.log (Fintype.card (Finset (Mode d L C))) =
      2 * Fintype.card C * Real.log 2 * (L : ℝ) ^ d := by
  have h1 : Fintype.card (Mode d L C) = Fintype.card (Torus d L) * (Fintype.card C * 2) := by
    rw [Fintype.card_congr (Mode.equivProd d L C), Fintype.card_prod, Fintype.card_prod]
    rfl
  rw [Fintype.card_finset, h1, Nat.cast_pow, Real.log_pow, Nat.cast_mul, card_torus]
  push_cast
  ring

theorem gcell_adjoint (μ : ℝ) : (gcell C μ)ᴴ = gcell C μ := by
  unfold gcell
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, cellNum_adjoint,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp

theorem norm_gcell (μ : ℝ) : ‖gcell C μ‖ = |μ| * nC C := by
  unfold gcell nC
  rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]

theorem isDens_thermal {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (T : ℝ) : IsDens (thermalDensity T H) :=
  ⟨thermalDensity_posSemidef hH T, thermalDensity_trace hH T⟩

theorem freeEnergyAt_zero {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) :
    freeEnergyAt 0 H = sInf (spectrum ℝ H) := by simp [freeEnergyAt]

/-- The upper bound for the lowest energy by the one of the spin model. -/
theorem hzero_ground_le (hL : Even L) (hL4 : 4 ≤ L) {t' μ Cν : ℝ} (ht' : 0 < t')
    (hμ : |μ| ≤ Cν * t' ^ 2) :
    sInf (spectrum ℝ (hzero G d L t' μ)) ≤
      t' ^ 2 * (2 * G.u) * sInf (spectrum ℝ (spinHam d L (G.Kz / (2 * G.u))
        ((μ / t' ^ 2 + d / 2 * G.K1) / G.u))) + (μ - t' ^ 2 * d * Kbar G) * (L : ℝ) ^ d +
          upC G d (Cν * nC C) * t' ^ 3 * (L : ℝ) ^ d := by
  obtain ⟨H, hH⟩ : ∃ H, H = spinHam d L (G.Kz / (2 * G.u))
    ((μ / t' ^ 2 + d / 2 * G.K1) / G.u) := ⟨_, rfl⟩
  have hherm : H.IsHermitian := hH ▸ spinHam_isHermitian hL4 _ _
  have hdens := isDens_thermal hherm 0
  have h1 : (thermalDensity 0 H * H).trace.re ≤ sInf (spectrum ℝ H) := by
    have h := thermal_energy_le hherm le_rfl
    rwa [zero_mul, add_zero, freeEnergyAt_zero, thermal_eq_trace] at h
  obtain ⟨D, hD, hDE⟩ := exists_trial G hdens
  have hnorm : ‖gcell C μ‖ ≤ Cν * nC C * t' ^ 2 := by
    rw [norm_gcell]
    have h : 0 ≤ nC C := norm_nonneg _
    nlinarith
  have h2 := hD.upper hL hL4 ht'.le (gcell_adjoint μ) hnorm
  have h3 := energy_match hL hL4 hD hDE ht' hμ
  rw [mul_zero, zero_mul, ← hH] at h3
  have h4 := (abs_le.1 h3).2
  have hu : 0 < G.u := G.u_pos
  have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ t' ^ 2 * (2 * G.u) by positivity)
  rw [← hH]
  change sInf (spectrum ℝ (hzero G d L t' μ)) ≤ _ at h2
  linarith

/-- **The state on the doublets.** -/
theorem exists_spin_state (d : ℕ) [NeZero d] (Cν : ℝ) :
    ∃ A > 0, ∃ K > 0, ∃ t₁ > 0, ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → ∀ t' μ T α : ℝ,
      0 < t' → t' ≤ t₁ → |μ| ≤ Cν * t' ^ 2 → 0 ≤ T → T ≤ t' ^ 2 → |α| ≤ 1 →
        ∃ E : SpinOp d L, IsDens E ∧ Commute E (stagZ d L) ∧
          (∀ k, (E * ((spinT k)ᴴ * spinT k)).trace.re ≤ pairWeight G T t' μ α k + K * t' ^ 2) ∧
          t' ^ 2 * (2 * G.u) * (E * spinHam d L (G.Kz / (2 * G.u))
              ((μ / t' ^ 2 + d / 2 * G.K1) / G.u)).trace.re ≤
            t' ^ 2 * (2 * G.u) * sInf (spectrum ℝ (spinHam d L (G.Kz / (2 * G.u))
              ((μ / t' ^ 2 + d / 2 * G.K1) / G.u))) +
              A * (t' ^ 3 + T + t' ^ 2 * |α|) * (L : ℝ) ^ d := by
  obtain ⟨K₁, hK₁, t₁, ht₁, hexc⟩ := excited_le G d Cν
  obtain ⟨K₃, hK₃, t₃, ht₃, htw⟩ := twist_upper G d Cν
  obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt K₁ := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := hw ▸ Real.sqrt_nonneg _
  have hww : w ^ 2 = K₁ := hw ▸ Real.sq_sqrt hK₁.le
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = 2 * d * kinC C * w ^ 2 + 8 * d ^ 2 * wavC G ^ 2 * ‖G.h₀‖ * w +
    eC G d Cν * w + upC G d (Cν * nC C) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = 2 * Fintype.card C * Real.log 2 := ⟨_, rfl⟩
  obtain ⟨c₃, hc₃⟩ : ∃ c, c = K₃ + 2 * d * hopC C * w := ⟨_, rfl⟩
  refine ⟨|c₁| + |c₂| + |c₃| + 1, by positivity, K₁, hK₁, min t₁ t₃, lt_min ht₁ ht₃, ?_⟩
  intro L _ hL hL4 t' μ T α ht' htt hμ hT hTt hα
  have hN : 0 < (L : ℝ) ^ d := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  obtain ⟨H, hH⟩ : ∃ H, H = hamTwist (S.shift μ) d L t' α := ⟨_, rfl⟩
  have hherm : H.IsHermitian := by
    rw [hH]
    exact hamGen_isHermitian _ _ _ _
  have hherm0 : (hamTwist (S.shift μ) d L t' 0).IsHermitian := hamGen_isHermitian _ _ _ _
  obtain ⟨D, hD⟩ : ∃ D, D = thermalDensity T H := ⟨_, rfl⟩
  have hthermal : ∀ X, thermal T H X = (D * X).trace := by
    intro X
    rw [hD, thermal_eq_trace]
  have hcalm : IsCalm G D (w * t') := by
    refine ⟨hD ▸ isDens_thermal hherm T, by positivity, fun x => ?_⟩
    have h := (hexc L hL hL4 t' μ T α ht' (htt.trans (min_le_left _ _)) hμ hT hTt x).2
    rw [← hH, hthermal] at h
    rwa [mul_pow, hww]
  have hcomm : Commute (totalNum d L C) D := by
    rw [hD]
    refine thermalDensity_commute hherm ?_ T
    rw [hH]
    exact hamTwist_commute _ _ _
  obtain ⟨E, hE, hEc, hDE⟩ := exists_spin G hcalm.dens hcomm
  refine ⟨E, hE, hEc, fun k => ?_, ?_⟩
  · have h := weight_match hcalm hDE k
    rw [mul_pow, hww] at h
    unfold pairWeight
    rwa [← hH, hthermal]
  -- the energy
  have e1 := thermal_energy_le hherm hT
  rw [hthermal, log_card, ← hc₂] at e1
  have e2 := htw L hL hL4 t' μ T α ht' (htt.trans (min_le_right _ _)) hμ hT hTt
  rw [← hH] at e2
  have e3 := freeEnergyAt_le_ground hherm0 hT
  have hH0 : hamTwist (S.shift μ) d L t' 0 =
      hzero G d L t' μ + ((G.E₀ * (L : ℝ) ^ d : ℝ) : ℂ) • 1 := by
    have h1 := hamTwist_split (d := d) (L := L) G t' μ 0
    have h2 : ∀ b : Bond d L, twist d L 0 b = 0 := fun b => by simp [twist]
    simpa only [h2, sub_self, Finset.sum_const_zero, smul_zero, add_zero] using h1
  have e4 := freeEnergyAt_add_const (hzero_isHermitian (d := d) (L := L) G t' μ)
    (G.E₀ * (L : ℝ) ^ d) le_rfl
  rw [← hH0, freeEnergyAt_zero, freeEnergyAt_zero] at e4
  have e5 : (D * H).trace.re = (D * hzero G d L t' μ).trace.re + G.E₀ * (L : ℝ) ^ d +
      t' * ∑ b : Bond d L,
        (D * (hop S b.1 b.2 (twist d L α b) - hop S b.1 b.2 0)).trace.re := by
    rw [hH, hamTwist_split G, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.mul_one,
      hcalm.dens.tr, Complex.add_re, Complex.add_re, smul_eq_mul, smul_eq_mul, mul_one,
      Complex.ofReal_re, Complex.re_ofReal_mul, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have e6 : -((L : ℝ) ^ d * d * (2 * (hopC C * |α|) * (w * t'))) ≤ ∑ b : Bond d L,
      (D * (hop S b.1 b.2 (twist d L α b) - hop S b.1 b.2 0)).trace.re := by
    have h1 : ∀ b : Bond d L, -(2 * (hopC C * |α|) * (w * t')) ≤
        (D * (hop S b.1 b.2 (twist d L α b) - hop S b.1 b.2 0)).trace.re := by
      intro b
      obtain ⟨h2, h3⟩ := hop_sub S hL4 b.1 b.2 (twist d L α b)
      have h4 : |twist d L α b| ≤ |α| := by
        unfold twist
        split_ifs
        · exact le_rfl
        · simp
      have h5 := (Complex.abs_re_le_norm _).trans (hcalm.norm_odd h2)
      have h6 : 2 * ‖hop S b.1 b.2 (twist d L α b) - hop S b.1 b.2 0‖ * (w * t') ≤
          2 * (hopC C * |α|) * (w * t') := by
        have := hopC_nonneg (C := C)
        have h7 := h3.trans (mul_le_mul_of_nonneg_left h4 this)
        gcongr
      exact (abs_le.1 (h5.trans h6)).1
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun b _ => h1 b)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul, card_torus]
    ring
  have e7 : (D * hzero G d L t' μ).trace.re =
      ∑ x : Torus d L, (D * cellMap S x G.h₀).trace.re +
        t' * ∑ b : Bond d L, (D * hop S b.1 b.2 0).trace.re +
          ∑ x : Torus d L, (D * cellMap S x (gcell C μ)).trace.re := by
    unfold hzero
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul]
    simp only [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have e8 := hcalm.lower hL hL4 ht'.le
  have e9 := (abs_le.1 (energy_match hL hL4 hcalm hDE ht' hμ)).1
  have e10 := hzero_ground_le (d := d) (L := L) G hL hL4 ht' hμ
  have e11 := mul_le_mul_of_nonneg_left e6 ht'.le
  have e12 : K₃ * t' ^ 2 * α ^ 2 * (L : ℝ) ^ d ≤ K₃ * t' ^ 2 * |α| * (L : ℝ) ^ d := by
    have h1 : α ^ 2 ≤ |α| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg α]
    gcongr
  have e13 : (c₁ * t' ^ 3 + c₂ * T + c₃ * (t' ^ 2 * |α|)) * (L : ℝ) ^ d ≤
      (|c₁| + |c₂| + |c₃| + 1) * (t' ^ 3 + T + t' ^ 2 * |α|) * (L : ℝ) ^ d := by
    refine mul_le_mul_of_nonneg_right ?_ hN.le
    have h1 : 0 ≤ t' ^ 3 := by positivity
    have h2 : 0 ≤ t' ^ 2 * |α| := by positivity
    have p1 := mul_le_mul_of_nonneg_right (le_abs_self c₁) h1
    have p2 := mul_le_mul_of_nonneg_right (le_abs_self c₂) hT
    have p3 := mul_le_mul_of_nonneg_right (le_abs_self c₃) h2
    have q1 := mul_nonneg (abs_nonneg c₁) hT
    have q2 := mul_nonneg (abs_nonneg c₁) h2
    have q3 := mul_nonneg (abs_nonneg c₂) h1
    have q4 := mul_nonneg (abs_nonneg c₂) h2
    have q5 := mul_nonneg (abs_nonneg c₃) h1
    have q6 := mul_nonneg (abs_nonneg c₃) hT
    nlinarith
  refine le_trans ?_ (add_le_add_right e13 _)
  rw [hc₁, hc₃]
  linarith

end MeissnerFlux.OneScale
