-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.FluxCells

/-!
# The period of the free energy as a function of the flux (Theorem 1.5 (a))
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {C : Type} [Fintype C]

namespace FluxCells

section Gap

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped MatrixOrder in
/-- `X + ‖X‖ ≥ 0` for Hermitian `X`. -/
theorem add_norm_posSemidef {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (X + ((‖X‖ : ℝ) : ℂ) • 1).PosSemidef := by
  have hX' : IsSelfAdjoint X := hX
  have h := hX'.neg_algebraMap_norm_le_self
  rw [Matrix.le_iff] at h
  have e : X - -algebraMap ℝ (Matrix n n ℂ) ‖X‖ = X + ((‖X‖ : ℝ) : ℂ) • 1 := by
    rw [sub_neg_eq_add, Algebra.algebraMap_eq_smul_one]
    congr 1
  rwa [e] at h

/-- An eigenvalue is at least the lowest one. -/
theorem sInf_spectrum_le {H P : Matrix n n ℂ} {E : ℝ} (hP : P ≠ 0) (h : H * P = (E : ℂ) • P) :
    sInf (spectrum ℝ H) ≤ E := by
  refine csInf_le (Matrix.finite_real_spectrum (A := H)).bddBelow ?_
  rw [spectrum.mem_iff]
  intro hu
  refine hP ?_
  have h1 : (algebraMap ℝ (Matrix n n ℂ) E - H) * P = 0 := by
    rw [Matrix.sub_mul, h, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero]
    ext i j
    simp
  exact (hu.mul_right_eq_zero).1 h1

end Gap

variable {d L : ℕ} [NeZero d] [NeZero L] {S : CellData C}

/-- The Hamiltonian of a cell with the shift of the energies of the sites. -/
theorem cellHam_shift (S : CellData C) (μ : ℝ) (x : Torus d L) : cellHam (S.shift μ) x =
    cellMap S x (cellMatrix S) - (μ : ℂ) • cellMap S x (Exc.numDev C) := by
  rw [cellHam_eq_cellMap, cellMap_congr (S := S.shift μ) (S' := S) rfl, ← map_smul, ← map_sub]
  congr 1
  change (S.ham + shiftPoly C μ).eval singleCell = _
  rw [cellPoly_eval_add, shiftPoly_eval, neg_smul, ← sub_eq_add_neg]
  rfl

/-- The doublet has an even number of electrons, so an odd cell has at least the energy
`g₀ / 2`. -/
theorem odd_gap (G : GoodCell S) {μ : ℝ} (hμ : 4 * (|μ| * ‖Exc.numDev C‖) ≤ G.g₀) (x : Torus d L)
    {W : Matrix (Finset (LMode d L (C × Spin))) (Finset (Mode d L C)) ℂ} {h1 : Wᴴ * W = 1}
    {h2 : W * Wᴴ = 1} (hW : ∀ m : Mode d L C, conjHom W h1 h2 (ann m) = ann (toL m)) :
    (oddProj x * conjHom W h1 h2 (cellHam (S.shift μ) x) * oddProj x -
      ((sInf (spectrum ℝ (conjHom W h1 h2 (cellHam (S.shift μ) x))) + G.g₀ / 2 : ℝ) : ℂ) •
        oddProj x).PosSemidef := by
  set ψ : CellOp C → Op (LMode d L (C × Spin)) := fun X => conjHom W h1 h2 (cellMap S x X) with hψ
  set h := conjHom W h1 h2 (cellHam (S.shift μ) x) with hh
  set X := (-μ : ℂ) • ψ (Exc.numDev C) with hX
  set O : Op (LMode d L (C × Spin)) := oddProj x with hO
  have hsplit : h = ψ (cellMatrix S) + X := by
    rw [hh, cellHam_shift, map_sub, map_smul, hX, neg_smul, sub_eq_add_neg]
  have hXH : X.IsHermitian := by
    have h3 : (ψ (Exc.numDev C)).IsHermitian :=
      conjHom_isHermitian h1 h2 (Exc.cellMap_isHermitian S x Exc.numDev_isHermitian)
    have := IsHermitian.real_smul_complex h3 (-μ)
    simpa [hX] using this
  have hXn : ‖X‖ ≤ |μ| * ‖Exc.numDev C‖ := by
    rw [hX, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hψ]
    dsimp only
    rw [norm_conjHom, norm_cellMap]
  -- the projection onto the odd states
  have hOP : O = (1 / 2 : ℂ) • (1 - ψ (parity (Mode 0 1 C))) := by
    have h3 := conj_cellPar hW S x
    have h4 : ψ (parity (Mode 0 1 C)) = 1 - (2 : ℂ) • O := h3
    rw [h4]
    module
  have hψmul : ∀ A B, ψ (A * B) = ψ A * ψ B := fun A B => by simp only [hψ, map_mul]
  have hψone : ψ 1 = 1 := by simp only [hψ, map_one]
  have hOh : Oᴴ = O := by
    rw [hO]
    unfold oddProj
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext s
    simp only [Pi.star_apply]
    split_ifs <;> simp
  have hOO : O * O = O := by
    rw [hO]
    unfold oddProj
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext s
    split_ifs <;> simp
  have hOp : O * ψ G.proj = 0 := by
    rw [hOP, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, ← hψmul, Exc.parity_mul_proj, sub_self,
      smul_zero]
  -- the lowest energy
  have hE : sInf (spectrum ℝ h) ≤ G.E₀ + |μ| * ‖Exc.numDev C‖ := by
    have hP0 : ψ (ketBra G.o G.o) ≠ 0 := by
      intro h0
      have h3 : ketBra G.o G.o = 0 := by
        refine cellMap_injective S x (conjHom_injective h1 h2 ?_)
        rw [map_zero, map_zero]
        exact h0
      have h4 := Exc.ketBra_trace G.o G.o
      rw [h3, Matrix.trace_zero] at h4
      have h5 : ∑ s, G.o s * G.o s = 1 := by
        rw [← G.o_unit]
        exact Finset.sum_congr rfl fun s _ => (sq _).symm
      rw [h5] at h4
      norm_num at h4
    have heig : ψ (cellMatrix S) * ψ (ketBra G.o G.o) = (G.E₀ : ℂ) • ψ (ketBra G.o G.o) := by
      rw [← hψmul]
      have h3 : cellMatrix S * ketBra G.o G.o = (G.E₀ : ℂ) • ketBra G.o G.o := by
        unfold ketBra
        rw [Matrix.mul_vecMulVec, G.o_eigen, Matrix.smul_vecMulVec]
      rw [h3]
      simp only [hψ, map_smul]
    have h3 := sInf_spectrum_le hP0 heig
    have hH0 : (ψ (cellMatrix S)).IsHermitian :=
      conjHom_isHermitian h1 h2 (Exc.cellMap_isHermitian S x S.ham_selfAdjoint)
    have h4 := freeEnergyAt_le_add hH0 hXH (T := 0) le_rfl
    rw [← hsplit] at h4
    have h5 : (thermal 0 (ψ (cellMatrix S)) X).re ≤ |μ| * ‖Exc.numDev C‖ :=
      (Complex.re_le_norm _).trans ((norm_thermal_le hH0 X 0).trans hXn)
    have h6 : ∀ H : Op (LMode d L (C × Spin)), freeEnergyAt 0 H = sInf (spectrum ℝ H) := fun H => by
      rw [freeEnergyAt, if_pos rfl]
    rw [h6, h6] at h4
    linarith
  -- the gap of the cell
  have hgap : (ψ (cellMatrix S) - (G.E₀ : ℂ) • 1 - (G.g₀ : ℂ) • (1 - ψ G.proj)).PosSemidef := by
    have h3 := conjHom_posSemidef h1 h2 (cellMap_posSemidef S x G.gap)
    have h4 : conjHom W h1 h2 (cellMap S x (cellMatrix S - (G.E₀ : ℂ) • 1 -
        (G.g₀ : ℂ) • (1 - ketBra G.o G.o - ketBra G.p G.p))) =
          ψ (cellMatrix S) - (G.E₀ : ℂ) • 1 - (G.g₀ : ℂ) • (1 - ψ G.proj) := by
      simp only [hψ, GoodCell.proj, map_sub, map_smul, map_one, map_add, sub_sub]
    rwa [h4] at h3
  have hsum := (hgap.add (add_norm_posSemidef hXH)).conjTranspose_mul_mul_same O
  rw [hOh] at hsum
  set r : ℝ := G.E₀ + G.g₀ - ‖X‖ - (sInf (spectrum ℝ h) + G.g₀ / 2) with hr
  have hr0 : 0 ≤ r := by
    rw [hr]
    linarith
  have hOpsd : ((r : ℂ) • O).PosSemidef := by
    have h3 : O.PosSemidef := by
      have h4 := Matrix.posSemidef_conjTranspose_mul_self O
      rwa [hOh, hOO] at h4
    exact h3.smul (Complex.zero_le_real.2 hr0)
  have hfin := hsum.add hOpsd
  convert hfin using 1
  have e1 : O * (ψ (cellMatrix S) - (G.E₀ : ℂ) • 1 - (G.g₀ : ℂ) • (1 - ψ G.proj) +
      (X + ((‖X‖ : ℝ) : ℂ) • 1)) * O = O * h * O + (((‖X‖ : ℝ) : ℂ) - G.E₀ - G.g₀) • O := by
    have h3 : ψ (cellMatrix S) - (G.E₀ : ℂ) • 1 - (G.g₀ : ℂ) • (1 - ψ G.proj) +
        (X + ((‖X‖ : ℝ) : ℂ) • 1) = h + (((‖X‖ : ℝ) : ℂ) - G.E₀ - G.g₀) • 1 +
          (G.g₀ : ℂ) • ψ G.proj := by
      rw [hsplit]
      module
    rw [h3, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hOp, smul_zero,
      add_zero, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul, hOO]
  rw [e1, hr]
  push_cast
  module

/-- The hopping amplitudes in the notation of Section 11. -/
noncomputable def amps (S : CellData C) (x : Torus d L) (j : Fin d) (a b : C × Spin) : ℂ :=
  open scoped Classical in
  if a = b then ((bondSign x j : ℤ) : ℂ) * ((S.kappa a.1 : ℤ) : ℂ) else 0

/-- The Hubbard cells as a system of Section 11. -/
noncomputable def loopSystem (G : GoodCell S) {μ : ℝ} (hμ : 4 * (|μ| * ‖Exc.numDev C‖) ≤ G.g₀)
    {W : Matrix (Finset (LMode d L (C × Spin))) (Finset (Mode d L C)) ℂ} {h1 : Wᴴ * W = 1}
    {h2 : W * Wᴴ = 1} (hW : ∀ m : Mode d L C, conjHom W h1 h2 (ann m) = ann (toL m)) :
    LoopSystem d L (C × Spin) where
  h x := conjHom W h1 h2 (cellHam (S.shift μ) x)
  h_mem x := by
    rw [cellHam_eq_cellMap]
    exact conj_mem hW x (cellMap_mem _ x _)
  h_isHermitian x := conjHom_isHermitian h1 h2 (cellHam_isHermitian _ x)
  h_number x := by rw [← conj_numAt hW, ← map_mul, ← map_mul, cellHam_mul_numAt]
  amp := amps S
  g := G.g₀ / 2
  g_pos := half_pos G.g₀_pos
  gap x := odd_gap G hμ x hW

variable {W : Matrix (Finset (LMode d L (C × Spin))) (Finset (Mode d L C)) ℂ} {h1 : Wᴴ * W = 1}
  {h2 : W * Wᴴ = 1}

private theorem hopFlux_eq (G : GoodCell S) {μ : ℝ} (hμ : 4 * (|μ| * ‖Exc.numDev C‖) ≤ G.g₀)
    (hW : ∀ m : Mode d L C, conjHom W h1 h2 (ann m) = ann (toL m)) (θ : ℝ) (x : Torus d L)
    (j : Fin d) : (loopSystem G hμ hW).hopFlux θ x j =
      conjHom W h1 h2 (hop S x j (twist d L (θ / L) (x, j))) := by
  classical
  have hunit : ∀ u : ℤˣ, star ((u : ℤ) : ℂ) = ((u : ℤ) : ℂ) := fun u => by simp
  have hpart : (loopSystem G hμ hW).hopPart x j = ∑ i : C, ∑ σ : Spin,
      (((bondSign x j : ℤ) : ℂ) * ((S.kappa i : ℤ) : ℂ)) •
        (cre (toL ⟨x, i, σ⟩) * ann (toL (⟨x + unitVec j, i, σ⟩ : Mode d L C))) := by
    unfold LoopSystem.hopPart
    rw [← Fintype.sum_prod_type (f := fun a : C × Spin =>
      (((bondSign x j : ℤ) : ℂ) * ((S.kappa a.1 : ℤ) : ℂ)) •
        (cre (toL ⟨x, a.1, a.2⟩) * ann (toL (⟨x + unitVec j, a.1, a.2⟩ : Mode d L C))))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [loopSystem, amps, toL]
    · intro b _ hb
      simp [loopSystem, amps, Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hadj : ((loopSystem G hμ hW).hopPart x j)ᴴ = ∑ i : C, ∑ σ : Spin,
      (((bondSign x j : ℤ) : ℂ) * ((S.kappa i : ℤ) : ℂ)) •
        (cre (toL (⟨x + unitVec j, i, σ⟩ : Mode d L C)) * ann (toL ⟨x, i, σ⟩)) := by
    rw [hpart, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.conjTranspose_smul, star_mul', hunit, hunit, Matrix.conjTranspose_mul]
    unfold cre
    rw [Matrix.conjTranspose_conjTranspose]
  have hhop : ∀ A : ℝ, conjHom W h1 h2 (hop S x j A) =
      Complex.exp (Complex.I * A) • (loopSystem G hμ hW).hopPart x j +
        Complex.exp (-(Complex.I * A)) • ((loopSystem G hμ hW).hopPart x j)ᴴ := by
    intro A
    rw [hadj, hpart]
    unfold hop
    simp only [map_smul, map_sum, map_add, map_mul, c, cd, hW, conj_cre hW, Finset.smul_sum,
      ← Finset.sum_add_distrib, smul_add, smul_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
    congr 2 <;> ring
  rw [hhop]
  unfold LoopSystem.hopFlux twist
  by_cases hj : j = 0
  · rw [if_pos hj, if_pos hj]
  · rw [if_neg hj, if_neg hj]
    simp

/-- The Hamiltonian of Section 11 is the one of the Hubbard cells. -/
theorem loopSystem_ham (G : GoodCell S) {μ : ℝ} (hμ : 4 * (|μ| * ‖Exc.numDev C‖) ≤ G.g₀)
    (hW : ∀ m : Mode d L C, conjHom W h1 h2 (ann m) = ann (toL m)) (t' θ : ℝ) :
    (loopSystem G hμ hW).ham t' θ =
      conjHom W h1 h2 (hamTwist (S.shift μ) d L t' (θ / L)) := by
  rw [Exc.hamTwist_expand, map_add, map_sum, map_smul, map_sum]
  unfold LoopSystem.ham
  congr 2
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  exact hopFlux_eq G hμ hW θ x j

end FluxCells

open FluxCells

/-- `L² 2^{-L} ≤ (2 / c²) e^{-cL}` with `c = (log 2) / 2`. -/
private theorem sq_mul_half_pow_le (L : ℕ) : (L : ℝ) ^ 2 * (1 / 2) ^ L ≤
    2 / (Real.log 2 / 2) ^ 2 * Real.exp (-(Real.log 2 / 2) * L) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := Real.log 2 / 2 with hc
  have hcpos : 0 < c := by positivity
  have h1 : ((1 : ℝ) / 2) ^ L = Real.exp (-c * L) * Real.exp (-c * L) := by
    rw [← Real.exp_add]
    have h2 : -c * (L : ℝ) + -c * L = (L : ℝ) * -Real.log 2 := by rw [hc]; ring
    rw [h2, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have h2 := Real.pow_div_factorial_le_exp (c * L) (by positivity) 2
  have h3 : (L : ℝ) ^ 2 * Real.exp (-c * L) ≤ 2 / c ^ 2 := by
    have h4 : Real.exp (-c * L) = (Real.exp (c * L))⁻¹ := by rw [neg_mul, Real.exp_neg]
    rw [h4, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h5 : ((2).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [h5] at h2
    calc (L : ℝ) ^ 2 = 2 / c ^ 2 * ((c * L) ^ 2 / 2) := by
          field_simp
      _ ≤ _ := by gcongr
  rw [h1, ← mul_assoc]
  gcongr

/-- **Theorem 1.5 (a).** -/
theorem flux_period {S : CellData C} (G : GoodCell S) (Cν : ℝ) :
    ∃ c > 0, ∃ t₁ > 0, ∃ ϑ₀ > 0, ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → K ≤ L →
      ∀ t' μ T θ : ℝ, 0 < t' → t' ≤ t₁ → |μ| ≤ Cν * t' ^ 2 → 0 ≤ T → T ≤ ϑ₀ * t' ^ 2 →
        |fluxEnergy (S.shift μ) 3 L T t' (θ + Real.pi) - fluxEnergy (S.shift μ) 3 L T t' θ| ≤
          K * t' ^ 2 * Real.exp (-c * L) := by
  have hCcard : 0 < Fintype.card C := lt_of_lt_of_le (by norm_num) G.two_le_card
  have hCne : Nonempty C := Fintype.card_pos_iff.1 hCcard
  have : Nonempty (C × Spin) := ⟨(hCne.some, Spin.up)⟩
  have hg0 := G.g₀_pos
  set g : ℝ := G.g₀ / 2 with hg
  have hgpos : 0 < g := half_pos hg0
  set kap : ℝ := 4 * Fintype.card C with hkap
  have hkappos : 0 < kap := by positivity
  set ρ : ℝ := 24 * kap / g with hρ
  have hρpos : 0 < ρ := by positivity
  set lg : ℝ := Real.log (2 ^ Fintype.card (C × Spin)) with hlg
  have hlgpos : 0 < lg := by
    refine Real.log_pos (one_lt_pow₀ (by norm_num) ?_)
    exact Fintype.card_ne_zero
  set c := Real.log 2 / 2 with hc
  have hcpos : 0 < c := half_pos (Real.log_pos (by norm_num))
  set b : ℝ := 4 * ((|Cν| + 1) * (‖Exc.numDev C‖ + 1)) with hb
  have hbpos : 0 < b := by positivity
  refine ⟨c, hcpos, min 1 (min (1 / (2 * ρ)) (G.g₀ / b)), by positivity, g / (2 * lg), by positivity,
    g / 3 * (4 * ρ ^ 2) * (2 / c ^ 2), by positivity, ?_⟩
  intro L _ hL hL4 _ t' μ T θ ht ht1 hμ hT hT1
  have ht11 : t' ≤ 1 := ht1.trans (min_le_left _ _)
  have htρ : t' ≤ 1 / (2 * ρ) := ht1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htb : t' ≤ G.g₀ / b := ht1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht2 : t' ^ 2 ≤ 1 := pow_le_one₀ ht.le ht11
  have ht2' : t' ^ 2 ≤ t' := by nlinarith
  have hμg : 4 * (|μ| * ‖Exc.numDev C‖) ≤ G.g₀ := by
    have h1 : |μ| ≤ (|Cν| + 1) * t' := by
      calc |μ| ≤ Cν * t' ^ 2 := hμ
        _ ≤ (|Cν| + 1) * t' ^ 2 := by
          gcongr
          linarith [le_abs_self Cν]
        _ ≤ _ := by gcongr
    calc 4 * (|μ| * ‖Exc.numDev C‖) ≤ 4 * ((|Cν| + 1) * t' * (‖Exc.numDev C‖ + 1)) := by
          gcongr
          linarith
      _ = b * t' := by rw [hb]; ring
      _ ≤ G.g₀ := by
        rw [le_div_iff₀ hbpos] at htb
        linarith
  obtain ⟨W, h1, h2, hW⟩ := exists_conj 3 L C
  set Sys := loopSystem G hμg hW with hSys
  have hSg : Sys.g = g := rfl
  have hF : ∀ θ, fluxEnergy (S.shift μ) 3 L T t' θ = freeEnergyAt T (Sys.ham t' θ) := by
    intro θ
    have hH : (hamTwist (S.shift μ) 3 L t' (θ / L)).IsHermitian := hamGen_isHermitian _ _ _ _
    rw [hSys, loopSystem_ham, freeEnergyAt_conjHom h1 h2 hH hT, fluxEnergy, hamTwist_eq]
  have hr : 8 * ((3 : ℕ) : ℝ) * kap * t' / Sys.g = ρ * t' := by
    rw [hSg, hρ]
    push_cast
    ring
  have hr2 : ρ * t' ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at htρ
    linarith
  have key := period_pi (d := 3) (by omega : 3 ≤ L) Sys (t' := t') (κ := kap) ht
    (fun θ x j => by
      rw [hSys, hopFlux_eq, norm_conjHom]
      exact Exc.norm_hop_le S x j _)
    (by rw [hr]; exact hr2) θ T hT (by
      rw [hSg]
      calc T * (2 / g * lg) ≤ g / (2 * lg) * t' ^ 2 * (2 / g * lg) := by gcongr
        _ = t' ^ 2 := by field_simp
        _ ≤ 1 := ht2)
  rw [← hF, ← hF, hr, hSg] at key
  refine key.trans ?_
  have hpow : (ρ * t') ^ L ≤ 4 * ρ ^ 2 * t' ^ 2 * (1 / 2) ^ L := by
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
    calc (ρ * t') ^ (m + 2) = (ρ * t') ^ m * (ρ * t') ^ 2 := pow_add _ _ _
      _ ≤ (1 / 2) ^ m * (ρ * t') ^ 2 := by gcongr
      _ = _ := by
        rw [pow_add]
        ring
  calc g / ((3 : ℕ) : ℝ) * (L : ℝ) ^ (3 - 1) * (ρ * t') ^ L ≤
        g / ((3 : ℕ) : ℝ) * (L : ℝ) ^ (3 - 1) * (4 * ρ ^ 2 * t' ^ 2 * (1 / 2) ^ L) := by gcongr
    _ = g / 3 * (4 * ρ ^ 2) * t' ^ 2 * ((L : ℝ) ^ 2 * (1 / 2) ^ L) := by
      norm_num
      ring
    _ ≤ g / 3 * (4 * ρ ^ 2) * t' ^ 2 * (2 / c ^ 2 * Real.exp (-c * L)) :=
      mul_le_mul_of_nonneg_left (sq_mul_half_pow_le L) (by positivity)
    _ = _ := by ring

end MeissnerFlux
