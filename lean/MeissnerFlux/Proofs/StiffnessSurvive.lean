-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Law
public import MeissnerFlux.Proofs.FluxCells
public import MeissnerFlux.Proofs.LongRangeState

/-!
# Long-range order survives a small flux (Step 2 of Section 4.3)
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator

namespace Survive

open FluxCells

section State

variable {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {W : Matrix n' n ℂ} (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1)

theorem gibbs_conjHom (β : ℝ) (H X : Matrix n n ℂ) :
    gibbs β (conjHom W h1 h2 H) (conjHom W h1 h2 X) = gibbs β H X := by
  unfold gibbs
  rw [← map_smul, ← conjHom_exp, ← map_mul, trace_conjHom, trace_conjHom]

theorem thermal_eq_gibbs {β : ℝ} (hβ : 0 < β) (H X : Matrix n n ℂ) :
    thermal (1 / β) H X = gibbs β H X := by
  rw [thermal, if_neg (by positivity), one_div_one_div]

theorem gibbs_add (β : ℝ) (H X Y : Matrix n n ℂ) :
    gibbs β H (X + Y) = gibbs β H X + gibbs β H Y := by
  unfold gibbs
  rw [Matrix.add_mul, Matrix.trace_add, add_div]

theorem gibbs_smul (β : ℝ) (H X : Matrix n n ℂ) (z : ℂ) :
    gibbs β H (z • X) = z * gibbs β H X := by
  unfold gibbs
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

theorem gibbs_sum {ι : Type*} (β : ℝ) (H : Matrix n n ℂ) (s : Finset ι) (X : ι → Matrix n n ℂ) :
    gibbs β H (∑ i ∈ s, X i) = ∑ i ∈ s, gibbs β H (X i) := by
  unfold gibbs
  rw [Finset.sum_mul, Matrix.trace_sum, Finset.sum_div]

theorem norm_gibbs_le [Nonempty n] {β : ℝ} (hβ : 0 < β) {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (X : Matrix n n ℂ) : ‖gibbs β H X‖ ≤ ‖X‖ := by
  rw [← thermal_eq_gibbs hβ]
  exact norm_thermal_le hH X _

end State

section Lattice

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- The operator `Δ_x† Δ_y + Δ_y Δ_x†`. -/
noncomputable def pairX (S : CellData C) (x y : Torus d L) : Op (Mode d L C) :=
  (pairOp S x)ᴴ * pairOp S y + pairOp S y * (pairOp S x)ᴴ

theorem norm_pairOp (S : CellData C) (x : Torus d L) : ‖pairOp S x‖ = ‖cellPair S‖ := by
  rw [← cellMap_pairCell, norm_cellMap, norm_pairCell]

theorem norm_pairX_le (S : CellData C) (x y : Torus d L) :
    ‖pairX S x y‖ ≤ 2 * ‖cellPair S‖ ^ 2 := by
  have h1 : ‖(pairOp S x)ᴴ‖ = ‖cellPair S‖ := by rw [Matrix.l2_opNorm_conjTranspose, norm_pairOp]
  have h2 := norm_pairOp S y
  calc _ ≤ ‖(pairOp S x)ᴴ * pairOp S y‖ + ‖pairOp S y * (pairOp S x)ᴴ‖ := norm_add_le _ _
    _ ≤ ‖(pairOp S x)ᴴ‖ * ‖pairOp S y‖ + ‖pairOp S y‖ * ‖(pairOp S x)ᴴ‖ :=
      add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ = _ := by
      rw [h1, h2]
      ring

theorem pairOp_mem (S : CellData C) (x : Torus d L) :
    pairOp S x ∈ modeAlg (cellModes C {x}) := by
  rw [← cellMap_pairCell]
  exact cellMap_mem S x _

theorem pairOp_adjoint_mem (S : CellData C) (x : Torus d L) :
    (pairOp S x)ᴴ ∈ modeAlg (cellModes C {x}) := by
  rw [← cellMap_pairCell, ← cellMap_adjoint]
  exact cellMap_mem S x _

theorem isEvenOp_pairOp (S : CellData C) (x : Torus d L) : IsEvenOp (pairOp S x) := by
  rw [← cellMap_pairCell]
  exact cellMap_even S x (isEvenOp_pairCell S x)

theorem isEvenOp_mul {M : Type*} [Fintype M] [LinearOrder M] {X Y : Op M} (hX : IsEvenOp X)
    (hY : IsEvenOp Y) : IsEvenOp (X * Y) :=
  Exc.isEvenOp_iff_commute.2 ((Exc.isEvenOp_iff_commute.1 hX).mul_right
    (Exc.isEvenOp_iff_commute.1 hY))

theorem isEvenOp_pairX (S : CellData C) (x y : Torus d L) : IsEvenOp (pairX S x y) :=
  (isEvenOp_mul (isEvenOp_pairOp S x).adjoint (isEvenOp_pairOp S y)).add
    (isEvenOp_mul (isEvenOp_pairOp S y) (isEvenOp_pairOp S x).adjoint)

theorem pairX_mem (S : CellData C) {x y : Torus d L} {P : Set (Torus d L)} (hx : x ∈ P)
    (hy : y ∈ P) : pairX S x y ∈ modeAlg (cellModes C P) := by
  have h : ∀ z ∈ P, cellModes C {z} ⊆ cellModes C P := fun z hz m (hm : m.cell = z) => by
    change m.cell ∈ P
    rw [hm]
    exact hz
  have h1 := modeAlg_mono (h x hx) (pairOp_adjoint_mem S x)
  have h2 := modeAlg_mono (h y hy) (pairOp_mem S y)
  exact add_mem (mul_mem h1 h2) (mul_mem h2 h1)

/-- The mean value of the square of the pair field, written with the operators of two cells. -/
theorem gibbs_meanField_sq (S : CellData C) {β : ℝ} (hβ : 0 < β) {H : Op (Mode d L C)}
    (hH : H.IsHermitian) (hHr : ∀ z : ℂ, z * starRingEnd ℂ z = 1 → rot z H = H) :
    gibbs β H (meanField S d L * meanField S d L) =
      ((((L : ℝ) ^ d)⁻¹ * ((L : ℝ) ^ d)⁻¹ : ℝ) : ℂ) * ∑ x : Torus d L, ∑ y : Torus d L,
        (((eps x : ℤ) : ℂ) * ((eps y : ℤ) : ℂ)) * gibbs β H (pairX S x y) := by
  set A := cellMean S d L (pairCell S) with hA
  set z : ℂ := Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) with hz
  have hz1 : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj', hz, Complex.norm_exp_ofReal_mul_I]
    simp
  have hz4 : z ^ 4 = -1 := by
    rw [hz, ← Complex.exp_nat_mul]
    have : ((4 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_pi_mul_I]
  have hrotA : rot z A = starRingEnd ℂ z ^ 2 • A := by
    rw [hA]
    unfold cellMean
    rw [rot_smul, rot_sum, smul_comm (starRingEnd ℂ z ^ 2),
      Finset.smul_sum (r := starRingEnd ℂ z ^ 2)]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [rot_smul, cellMap_pairCell, rot_pairOp hz1, smul_comm]
  have hAA : gibbs β H (A * A) = 0 := by
    rw [← thermal_eq_gibbs hβ]
    refine thermal_eq_zero_of_rot hz1 hH (hHr z hz1) (w := -1) (by norm_num) ?_ _
    rw [rot_mul hz1, hrotA, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [← pow_add, ← map_pow, hz4]
    simp
  have hAA' : gibbs β H (Aᴴ * Aᴴ) = 0 := by
    rw [← thermal_eq_gibbs hβ, ← Matrix.conjTranspose_mul, Exc.thermal_adjoint hH,
      thermal_eq_gibbs hβ, hAA, map_zero]
  have e : meanField S d L * meanField S d L = (Aᴴ * A + A * Aᴴ) + (A * A + Aᴴ * Aᴴ) := by
    rw [meanField_eq_add, ← hA]
    noncomm_ring
  have e2 : Aᴴ * A + A * Aᴴ = ((((L : ℝ) ^ d)⁻¹ * ((L : ℝ) ^ d)⁻¹ : ℝ) : ℂ) •
      ∑ x : Torus d L, ∑ y : Torus d L,
        (((eps x : ℤ) : ℂ) * ((eps y : ℤ) : ℂ)) • pairX S x y := by
    rw [hA]
    unfold cellMean
    simp only [cellMap_pairCell]
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, ← Complex.ofReal_mul,
      ← smul_add, Matrix.conjTranspose_sum, Finset.sum_mul_sum, Finset.sum_mul_sum,
      Finset.sum_comm (f := fun x y => (((eps x : ℤ) : ℂ) • pairOp S x) *
        (((eps y : ℤ) : ℂ) • pairOp S y)ᴴ), ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold pairX
    rw [Matrix.conjTranspose_smul, RCLike.star_def, conj_eps, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_add, mul_comm ((eps y : ℤ) : ℂ)]
  rw [e, gibbs_add β H (Aᴴ * A + A * Aᴴ), gibbs_add β H (A * A), hAA, hAA', add_zero, add_zero, e2, gibbs_smul, gibbs_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [gibbs_sum]
  exact Finset.sum_congr rfl fun y _ => gibbs_smul _ _ _ _

/-- Two layers whose distance is not `L / 2` lie in one half. -/
theorem exists_leftHalf (hL : Even L) {x y : Torus d L} (h : y 0 ≠ x 0 + (L / 2 : ℕ)) :
    ∃ a : ZMod L, x ∈ leftHalf 0 a ∧ y ∈ leftHalf 0 a := by
  have hLpos : 0 < L := NeZero.pos L
  obtain ⟨m, hm⟩ := hL
  have hhalf : L / 2 = m := by omega
  have hzero : ((0 : ZMod L)).val < L / 2 := by
    rw [ZMod.val_zero]
    omega
  by_cases h1 : (x 0 - y 0).val < L / 2
  · refine ⟨x 0, ?_, h1⟩
    change (x 0 - x 0).val < L / 2
    rwa [sub_self]
  · refine ⟨y 0, ?_, ?_⟩
    · change (y 0 - x 0).val < L / 2
      by_contra h2
      push Not at h1 h2
      have hu := ZMod.val_lt (x 0 - y 0)
      have hv := ZMod.val_lt (y 0 - x 0)
      have hne : x 0 - y 0 ≠ 0 := by
        intro h0
        rw [h0, ZMod.val_zero] at h1
        omega
      have hneg : (y 0 - x 0).val = L - (x 0 - y 0).val := by
        rw [← neg_sub (x 0) (y 0)]
        haveI : NeZero (x 0 - y 0) := ⟨hne⟩
        exact ZMod.val_neg_of_ne_zero _
      have hval : (y 0 - x 0).val = L / 2 := by omega
      apply h
      have h3 : y 0 - x 0 = ((L / 2 : ℕ) : ZMod L) := by rw [← hval, ZMod.natCast_zmod_val]
      rw [← h3]
      ring
    · change (y 0 - y 0).val < L / 2
      rwa [sub_self]

/-- The cells of one layer are a fraction `1 / L` of all. -/
theorem card_layer (a : ZMod L) :
    ((Finset.univ.filter fun y : Torus d L => y 0 = a).card : ℝ) = (L : ℝ) ^ d / L := by
  classical
  have h1 : (Finset.univ.filter fun y : Torus d L => y 0 = a) =
      Fintype.piFinset fun j : Fin d => if j = 0 then {a} else Finset.univ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      by_cases hj : j = 0
      · subst hj
        simp [h]
      · simp [hj]
    · intro h
      simpa using h 0
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [h1, Fintype.card_piFinset, eq_div_iff hL0]
  have h2 : ∀ j : Fin d, ((if j = 0 then ({a} : Finset (ZMod L)) else Finset.univ).card : ℝ) *
      (if j = 0 then (L : ℝ) else 1) = L := by
    intro j
    split_ifs <;> simp [ZMod.card]
  have h3 : ∏ j : Fin d, (if j = 0 then (L : ℝ) else 1) = L := by
    rw [Finset.prod_ite_eq' Finset.univ (0 : Fin d)]
    simp
  push_cast
  calc (∏ j : Fin d, ((if j = 0 then ({a} : Finset (ZMod L)) else Finset.univ).card : ℝ)) * L =
        (∏ j : Fin d, ((if j = 0 then ({a} : Finset (ZMod L)) else Finset.univ).card : ℝ)) *
          ∏ j : Fin d, (if j = 0 then (L : ℝ) else 1) := by rw [h3]
    _ = ∏ _j : Fin d, (L : ℝ) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => h2 j
    _ = (L : ℝ) ^ d := by simp

/-- The pair operator after the gauge transformation. -/
theorem gauge_pairOp (S : CellData C) {U : Op (Mode d L C)} (h1 : Uᴴ * U = 1) (h2 : U * Uᴴ = 1)
    {r : Mode d L C → ℝ} (hr : ∀ m : Mode d L C, U * ann m * Uᴴ =
      Complex.exp (-(Complex.I * (r m : ℝ))) • ann m) {ρ : ℝ} {x : Torus d L}
    (hρ : ∀ i σ, r ⟨x, i, σ⟩ = ρ) :
    conjHom U h1 h2 (pairOp S x) = Complex.exp (-(Complex.I * (2 * ρ : ℝ))) • pairOp S x := by
  have h : ∀ m, conjHom U h1 h2 (ann m) = Complex.exp (-(Complex.I * (r m : ℝ))) • ann m := hr
  have hsq : Complex.exp (-(Complex.I * (ρ : ℝ))) * Complex.exp (-(Complex.I * (ρ : ℝ))) =
      Complex.exp (-(Complex.I * (2 * ρ : ℝ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold pairOp
  simp only [map_sum, map_smul, map_mul, c, h, hρ, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hsq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [← hsq]
  ring

/-- The change of one correlation of two cells of the same half. -/
theorem gibbs_pairX_sub_le (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) {β t' : ℝ} (hβ : 0 < β)
    (ht' : 0 < t') (θ : ℝ) (hz : 1 / 2 ≤ fluxRatio S d L β t' θ) {x y : Torus d L} {a : ZMod L}
    (hx : x ∈ leftHalf 0 a) (hy : y ∈ leftHalf 0 a) :
    ‖gibbs β (hamTwist S d L t' (θ / L)) (pairX S x y) -
        gibbs β (hamGen S t' 0 (0 : Bond d L → ℝ)) (pairX S x y)‖ ≤
      (4 * Real.sqrt (1 - fluxRatio S d L β t' θ) + 2 * |θ|) * (2 * ‖cellPair S‖ ^ 2) := by
  obtain ⟨U, hU, hUH, hUa⟩ := exists_gauge (d := d) S (by omega : 2 ≤ L) t' θ a
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  set ψ := conjHom U hU hU' with hψ
  let ρ : Torus d L → ℝ := fun x => θ / L * ((x 0 - a - 1).val : ℝ)
  have hpx : ∀ x, ψ (pairOp S x) = Complex.exp (-(Complex.I * (2 * ρ x : ℝ))) • pairOp S x :=
    fun x => gauge_pairOp S hU hU' (r := fun m => θ / L * ((m.cell 0 - a - 1).val : ℝ)) hUa
      fun _ _ => rfl
  set w : ℂ := Complex.exp (Complex.I * (2 * (ρ x - ρ y) : ℝ)) with hw
  have hX : ψ (pairX S x y) = w • pairX S x y := by
    have h1 : star (Complex.exp (-(Complex.I * (2 * ρ x : ℝ)))) *
        Complex.exp (-(Complex.I * (2 * ρ y : ℝ))) = w := by
      rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add, hw]
      congr 1
      simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    unfold pairX
    rw [map_add, map_mul, map_mul, conjHom_adjoint, hpx, hpx, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, h1,
      mul_comm (Complex.exp (-(Complex.I * (2 * ρ y : ℝ)))), h1, smul_add]
  have hgauge : gibbs β (hamTwist S d L t' (θ / L)) (pairX S x y) =
      w * gibbs β (hamGen S t' 0 (planeTwist a θ)) (pairX S x y) := by
    rw [← gibbs_conjHom hU hU' β, ← hψ, hX, gibbs_smul]
    congr 2
  have hplane := gibbs_planeTwist_sub_le S hL hL4 hβ ht' θ a hz (isEvenOp_pairX S x y)
    (Or.inl (pairX_mem S hx hy))
  have hn := norm_pairX_le S x y
  have hP : ‖gibbs β (hamGen S t' 0 (planeTwist a θ)) (pairX S x y)‖ ≤ 2 * ‖cellPair S‖ ^ 2 :=
    (norm_gibbs_le hβ (hamGen_isHermitian _ _ _ _) _).trans hn
  have hw1 : ‖w - 1‖ ≤ 2 * |θ| := by
    rw [hw]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h1 : ρ x - ρ y = θ * ((((x 0 - a - 1).val : ℝ) - ((y 0 - a - 1).val : ℝ)) / L) := by
      simp only [ρ]
      ring
    rw [h1, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    have hvx : ((x 0 - a - 1).val : ℝ) ≤ L := by exact_mod_cast (ZMod.val_lt _).le
    have hvy : ((y 0 - a - 1).val : ℝ) ≤ L := by exact_mod_cast (ZMod.val_lt _).le
    rw [abs_div, abs_of_pos hLpos, div_le_one hLpos, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (x 0 - a - 1).val,
      Nat.cast_nonneg (α := ℝ) (y 0 - a - 1).val]
  set G := gibbs β (hamGen S t' 0 (planeTwist a θ)) (pairX S x y) with hG
  set G₀ := gibbs β (hamGen S t' 0 (0 : Bond d L → ℝ)) (pairX S x y) with hG₀
  rw [hgauge]
  calc ‖w * G - G₀‖ = ‖(G - G₀) + (w - 1) * G‖ := by
        congr 1
        ring
    _ ≤ ‖G - G₀‖ + ‖w - 1‖ * ‖G‖ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
    _ ≤ 4 * Real.sqrt (1 - fluxRatio S d L β t' θ) * (2 * ‖cellPair S‖ ^ 2) +
        2 * |θ| * (2 * ‖cellPair S‖ ^ 2) := by
      refine add_le_add (hplane.trans ?_) ?_
      · gcongr
      · gcongr
    _ = _ := by ring

/-- **Equation (survive).** -/
theorem order_survives (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) {β t' : ℝ} (hβ : 0 < β)
    (ht' : 0 < t') (θ : ℝ) (hz : 1 / 2 ≤ fluxRatio S d L β t' θ) :
    (gibbs β (hamGen S t' 0 (0 : Bond d L → ℝ)) (meanField S d L * meanField S d L)).re -
        2 * ‖cellPair S‖ ^ 2 * (4 * Real.sqrt (1 - fluxRatio S d L β t' θ) + 2 * |θ| + 2 / L) ≤
      (gibbs β (hamTwist S d L t' (θ / L)) (meanField S d L * meanField S d L)).re := by
  classical
  have hN := volume_pos d L
  set N : ℝ := (L : ℝ) ^ d with hNdef
  set b := 2 * ‖cellPair S‖ ^ 2 with hb
  have hb0 : 0 ≤ b := by positivity
  set e := 4 * Real.sqrt (1 - fluxRatio S d L β t' θ) + 2 * |θ| with he
  have he0 : 0 ≤ e := by positivity
  set H := hamTwist S d L t' (θ / L) with hH
  set H₀ := hamGen S t' 0 (0 : Bond d L → ℝ) with hH₀
  have hHh : H.IsHermitian := hamGen_isHermitian _ _ _ _
  have hH₀h : H₀.IsHermitian := hamGen_isHermitian _ _ _ _
  have h1 := gibbs_meanField_sq S hβ hHh fun z hz => rot_hamGen hz S t' _
  have h2 := gibbs_meanField_sq S hβ hH₀h fun z hz => rot_hamGen hz S t' _
  have hterm : ∀ x y : Torus d L, ‖(((eps x : ℤ) : ℂ) * ((eps y : ℤ) : ℂ)) * gibbs β H (pairX S x y) -
      (((eps x : ℤ) : ℂ) * ((eps y : ℤ) : ℂ)) * gibbs β H₀ (pairX S x y)‖ ≤
        e * b + if y 0 = x 0 + (L / 2 : ℕ) then 2 * b else 0 := by
    intro x y
    rw [← mul_sub, norm_mul, norm_mul, Exc.norm_unit, Exc.norm_unit, one_mul, one_mul]
    split_ifs with h
    · have h3 : ‖gibbs β H (pairX S x y)‖ ≤ b := (norm_gibbs_le hβ hHh _).trans (norm_pairX_le S x y)
      have h4 : ‖gibbs β H₀ (pairX S x y)‖ ≤ b :=
        (norm_gibbs_le hβ hH₀h _).trans (norm_pairX_le S x y)
      have h5 := norm_sub_le (gibbs β H (pairX S x y)) (gibbs β H₀ (pairX S x y))
      have h6 : 0 ≤ e * b := mul_nonneg he0 hb0
      linarith
    · obtain ⟨a, hx, hy⟩ := exists_leftHalf hL h
      rw [add_zero]
      exact gibbs_pairX_sub_le S hL hL4 hβ ht' θ hz hx hy
  have hsum : ‖∑ x : Torus d L, ∑ y : Torus d L,
        (((eps x : ℤ) : ℂ) * ((eps y : ℤ) : ℂ)) * gibbs β H (pairX S x y) -
      ∑ x : Torus d L, ∑ y : Torus d L,
        (((eps x : ℤ) : ℂ) * ((eps y : ℤ) : ℂ)) * gibbs β H₀ (pairX S x y)‖ ≤
      N * (N * (e * b) + N / L * (2 * b)) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _x : Torus d L, (N * (e * b) + N / L * (2 * b)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => hterm x y).trans
            (le_of_eq ?_))
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_torus, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul, card_layer]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_torus]
  have hdiff : ‖gibbs β H (meanField S d L * meanField S d L) -
      gibbs β H₀ (meanField S d L * meanField S d L)‖ ≤ b * (e + 2 / L) := by
    rw [h1, h2, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    calc _ ≤ N⁻¹ * N⁻¹ * (N * (N * (e * b) + N / L * (2 * b))) := by gcongr
      _ = _ := by
        field_simp
  have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans hdiff)).1
  rw [Complex.sub_re] at h3
  linarith

end Lattice

end Survive

end MeissnerFlux
