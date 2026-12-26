-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.OneScaleSpectral

/-!
# The effective interaction of two cells (Lemma 7.1)

`kin x y` is the hopping between the cells `x` and `y` up to a sign, `wav x y` is the first order
of the wave operator, `eff x y` the effective interaction with the opposite sign.
-/

@[expose] public section

namespace MeissnerFlux.OneScale

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] {S : CellData C}

/-! ### Operators of two cells -/

theorem cellMap_adjoint (S : CellData C) (x : Torus d L) (X : CellOp C) :
    (cellMap S x X)ᴴ = cellMap S x Xᴴ := (map_star (cellMap S x) X).symm

theorem cellMap_comm (S : CellData C) {x y : Torus d L} (hxy : x ≠ y) {X : CellOp C}
    (hX : IsEvenOp X) (Y : CellOp C) :
    cellMap S x X * cellMap S y Y = cellMap S y Y * cellMap S x X :=
  cellMap_commute S hX (P := {y}) (by simpa using hxy) (cellMap_mem S y Y)

theorem cellMap_anticomm (S : CellData C) {x y : Torus d L} (hxy : x ≠ y) {X Y : CellOp C}
    (hX : IsOddOp X) (hY : IsOddOp Y) :
    cellMap S x X * cellMap S y Y = -(cellMap S y Y * cellMap S x X) := by
  have hsub : cellModes C {y} ⊆ (cellModes C {x})ᶜ := fun m (hm : m.cell = y)
    (hmx : m.cell = x) => hxy (hmx.symm.trans hm)
  exact anticommute_of_odd (cellMap_mem S x X) (modeAlg_mono hsub (cellMap_mem S y Y))
    (cellMap_odd S x hX) (cellMap_odd S y hY)

/-- The parity of the cell `x`. -/
noncomputable def cpar (S : CellData C) (x : Torus d L) : Op (Mode d L C) :=
  cellMap S x (parity (Mode 0 1 C))

theorem parity_even {M : Type*} [Fintype M] [LinearOrder M] : IsEvenOp (parity M) := by
  unfold IsEvenOp
  rw [parity_mul_parity, Matrix.one_mul]

theorem cpar_sq (x : Torus d L) : cpar S x * cpar S x = 1 := by
  unfold cpar
  rw [← map_mul, parity_mul_parity, map_one]

/-- An operator that anticommutes with the parity of the cell `x`. -/
def OddAt (S : CellData C) (x : Torus d L) (X : Op (Mode d L C)) : Prop :=
  cpar S x * X * cpar S x = -X

/-- An operator that commutes with the parity of the cell `x`. -/
def EvenAt (S : CellData C) (x : Torus d L) (X : Op (Mode d L C)) : Prop :=
  cpar S x * X * cpar S x = X

theorem cpar_conj_mul (x : Torus d L) (X Y : Op (Mode d L C)) :
    cpar S x * (X * Y) * cpar S x = (cpar S x * X * cpar S x) * (cpar S x * Y * cpar S x) := by
  calc cpar S x * (X * Y) * cpar S x = cpar S x * X * 1 * Y * cpar S x := by
        simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by rw [← cpar_sq (S := S) x]; simp only [Matrix.mul_assoc]

theorem OddAt.mul_even {x : Torus d L} {X Y : Op (Mode d L C)} (hX : OddAt S x X)
    (hY : EvenAt S x Y) : OddAt S x (X * Y) := by
  unfold OddAt EvenAt at *
  rw [cpar_conj_mul, hX, hY, Matrix.neg_mul]

theorem EvenAt.mul_odd {x : Torus d L} {X Y : Op (Mode d L C)} (hX : EvenAt S x X)
    (hY : OddAt S x Y) : OddAt S x (X * Y) := by
  unfold OddAt EvenAt at *
  rw [cpar_conj_mul, hX, hY, Matrix.mul_neg]

theorem EvenAt.mul {x : Torus d L} {X Y : Op (Mode d L C)} (hX : EvenAt S x X)
    (hY : EvenAt S x Y) : EvenAt S x (X * Y) := by
  unfold EvenAt at *
  rw [cpar_conj_mul, hX, hY]

theorem OddAt.smul {x : Torus d L} {X : Op (Mode d L C)} (z : ℂ) (hX : OddAt S x X) :
    OddAt S x (z • X) := by
  unfold OddAt at *
  rw [Matrix.mul_smul, Matrix.smul_mul, hX, smul_neg]

theorem OddAt.sum {ι : Type*} (s : Finset ι) {x : Torus d L} {X : ι → Op (Mode d L C)}
    (hX : ∀ i ∈ s, OddAt S x (X i)) : OddAt S x (∑ i ∈ s, X i) := by
  unfold OddAt at *
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl hX

theorem OddAt.adjoint {x : Torus d L} {X : Op (Mode d L C)} (hX : OddAt S x X) :
    OddAt S x Xᴴ := by
  unfold OddAt at *
  have h := congrArg Matrix.conjTranspose hX
  have hp : (cpar S x)ᴴ = cpar S x := by
    unfold cpar
    rw [cellMap_adjoint, parity_adjoint]
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hp, Matrix.conjTranspose_neg,
    ← Matrix.mul_assoc] at h

theorem oddAt_cellMap (x : Torus d L) {X : CellOp C} (hX : IsOddOp X) :
    OddAt S x (cellMap S x X) := by
  unfold OddAt cpar
  rw [← map_mul, ← map_mul, hX, map_neg]

theorem evenAt_cellMap_self (x : Torus d L) {X : CellOp C} (hX : IsEvenOp X) :
    EvenAt S x (cellMap S x X) := by
  unfold EvenAt cpar
  rw [← map_mul, ← map_mul, hX]

theorem evenAt_cellMap {x y : Torus d L} (hxy : x ≠ y) (Y : CellOp C) :
    EvenAt S x (cellMap S y Y) := by
  unfold EvenAt
  have h : cpar S x * cellMap S y Y = cellMap S y Y * cpar S x := cellMap_comm S hxy parity_even Y
  rw [h, Matrix.mul_assoc, cpar_sq, Matrix.mul_one]

/-! ### Hopping, wave operator, effective interaction -/

/-- The hopping between two cells, without its signs. -/
noncomputable def kin (S : CellData C) (x y : Torus d L) : Op (Mode d L C) :=
  ∑ q : LIdx C, lsg q • (cellMap S x (lett q) * cellMap S y (lett q))

variable (G : GoodCell S)

/-- The projection onto the doublet of the cell `x`. -/
noncomputable def dbl (x : Torus d L) : Op (Mode d L C) := cellMap S x G.proj

/-- The operators `P_i ℓ Π` of one cell. -/
noncomputable def half (q : LIdx C) (i : Finset (Mode 0 1 C)) : CellOp C :=
  spec G i * lett q * G.proj

/-- The first order of the wave operator of a bond. -/
noncomputable def wav (x y : Torus d L) : Op (Mode d L C) :=
  ∑ q : LIdx C, ∑ i, ∑ k, (lsg q * (((lam G i + lam G k)⁻¹ : ℝ) : ℂ)) •
    (cellMap S x (half G q i) * cellMap S y (half G q k))

/-- The effective interaction, with the opposite sign. -/
noncomputable def eff (x y : Torus d L) : Op (Mode d L C) :=
  -∑ r, ∑ s, ∑ r', ∑ s', cpl G r s r' s' •
    (cellMap S x (munit G r s) * cellMap S y (munit G r' s'))

theorem odd_mul_even {M : Type*} [Fintype M] [LinearOrder M] {X Y : Op M} (hX : IsOddOp X)
    (hY : IsEvenOp Y) : IsOddOp (X * Y) := by
  unfold IsOddOp IsEvenOp at *
  rw [parity_conj_mul, hX, hY, Matrix.neg_mul]

theorem even_mul_odd {M : Type*} [Fintype M] [LinearOrder M] {X Y : Op M} (hX : IsEvenOp X)
    (hY : IsOddOp Y) : IsOddOp (X * Y) := by
  unfold IsOddOp IsEvenOp at *
  rw [parity_conj_mul, hX, hY, Matrix.mul_neg]

theorem half_odd (q : LIdx C) (i) : IsOddOp (half G q i) :=
  odd_mul_even (even_mul_odd (spec_even G i) (lett_odd q)) (proj_even G)

theorem half_mul_proj (q : LIdx C) (i) : half G q i * G.proj = half G q i := by
  unfold half
  rw [Matrix.mul_assoc, proj_mul_proj]

theorem proj_mul_half (q : LIdx C) (i) : G.proj * half G q i = 0 := by
  unfold half
  rw [← Matrix.mul_assoc]
  exact proj_odd_proj G (even_mul_odd (spec_even G i) (lett_odd q))

theorem h₀_mul_half (q : LIdx C) (i) : G.h₀ * half G q i = (lam G i : ℂ) • half G q i := by
  unfold half
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₀_mul_spec, Matrix.smul_mul, Matrix.smul_mul]

theorem half_eq_zero (q : LIdx C) {i} (h : lam G i = 0) : half G q i = 0 := by
  have h1 := proj_mul_half G q i
  unfold half at *
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, spec_of_lam_zero G h] at h1

theorem sum_half (q : LIdx C) : ∑ i, half G q i = lett q * G.proj := by
  unfold half
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_spec, Matrix.one_mul]

theorem dbl_adjoint (x : Torus d L) : (dbl G x)ᴴ = dbl G x := by
  unfold dbl
  rw [cellMap_adjoint, proj_adjoint]

theorem dbl_sq (x : Torus d L) : dbl G x * dbl G x = dbl G x := by
  unfold dbl
  rw [← map_mul, proj_mul_proj]

theorem dbl_comm {x y : Torus d L} (hxy : x ≠ y) (Y : CellOp C) :
    dbl G x * cellMap S y Y = cellMap S y Y * dbl G x :=
  cellMap_comm S hxy (proj_even G) Y

section Bond

variable {x y : Torus d L} (hxy : x ≠ y)

include hxy

/-- `(h_x + h_y) B = K Π Π`. -/
theorem h₀_mul_wav : (cellMap S x G.h₀ + cellMap S y G.h₀) * wav G x y =
    kin S x y * (dbl G x * dbl G y) := by
  have hterm : ∀ (q : LIdx C) i k, (cellMap S x G.h₀ + cellMap S y G.h₀) *
      ((lsg q * (((lam G i + lam G k)⁻¹ : ℝ) : ℂ)) •
        (cellMap S x (half G q i) * cellMap S y (half G q k))) =
      lsg q • (cellMap S x (half G q i) * cellMap S y (half G q k)) := by
    intro q i k
    have h1 : cellMap S x G.h₀ * (cellMap S x (half G q i) * cellMap S y (half G q k)) =
        (lam G i : ℂ) • (cellMap S x (half G q i) * cellMap S y (half G q k)) := by
      rw [← Matrix.mul_assoc, ← map_mul, h₀_mul_half, map_smul, Matrix.smul_mul]
    have h2 : cellMap S y G.h₀ * (cellMap S x (half G q i) * cellMap S y (half G q k)) =
        (lam G k : ℂ) • (cellMap S x (half G q i) * cellMap S y (half G q k)) := by
      rw [← Matrix.mul_assoc, cellMap_comm S hxy.symm (h₀_even G), Matrix.mul_assoc, ← map_mul,
        h₀_mul_half, map_smul, Matrix.mul_smul]
    rw [Matrix.mul_smul, Matrix.add_mul, h1, h2, ← add_smul, smul_smul]
    by_cases h0 : lam G i + lam G k = 0
    · have h3 : lam G i = 0 := by
        have := lam_nonneg G i
        have := lam_nonneg G k
        linarith
      simp [half_eq_zero G q h3]
    · congr 1
      have h3 : ((lam G i : ℂ) + lam G k) ≠ 0 := by exact_mod_cast h0
      push_cast
      field_simp
  unfold wav kin
  simp only [Finset.mul_sum, Finset.sum_mul, hterm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h4 : ∑ i, ∑ k, lsg q • (cellMap S x (half G q i) * cellMap S y (half G q k)) =
      lsg q • (cellMap S x (∑ i, half G q i) * cellMap S y (∑ k, half G q k)) := by
    rw [map_sum, map_sum, Finset.sum_mul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.smul_sum.symm
  rw [h4, sum_half, map_mul, map_mul, Matrix.smul_mul]
  congr 1
  change cellMap S x (lett q) * dbl G x * (cellMap S y (lett q) * dbl G y) = _
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (dbl G x), dbl_comm G hxy]
  simp only [Matrix.mul_assoc]

theorem wav_mul_dbl_right : wav G x y * dbl G y = wav G x y := by
  unfold wav
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_assoc]
  unfold dbl
  rw [← map_mul, half_mul_proj]

theorem wav_mul_dbl_left : wav G x y * dbl G x = wav G x y := by
  unfold wav
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_assoc, ← dbl_comm G hxy, ← Matrix.mul_assoc]
  unfold dbl
  rw [← map_mul, half_mul_proj]

theorem dbl_mul_wav_left : dbl G x * wav G x y = 0 := by
  unfold wav
  simp only [Finset.mul_sum]
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun i _ =>
    Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.mul_smul, ← Matrix.mul_assoc]
  unfold dbl
  rw [← map_mul, proj_mul_half, map_zero, Matrix.zero_mul, smul_zero]

theorem dbl_mul_wav_right : dbl G y * wav G x y = 0 := by
  unfold wav
  simp only [Finset.mul_sum]
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun i _ =>
    Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, dbl_comm G hxy.symm, Matrix.mul_assoc]
  unfold dbl
  rw [← map_mul, proj_mul_half, map_zero, Matrix.mul_zero, smul_zero]

/-- The effective interaction is `Π K B`. -/
theorem kin_mul_wav : dbl G x * dbl G y * (kin S x y * wav G x y) = eff G x y := by
  have hterm : ∀ (q' q : LIdx C) i k, dbl G x * dbl G y *
      (cellMap S x (lett q') * cellMap S y (lett q') *
        (cellMap S x (half G q i) * cellMap S y (half G q k))) =
      -∑ r, ∑ s, ∑ r', ∑ s', (sp G q' q r s i * sp G q' q r' s' k) •
        (cellMap S x (munit G r s) * cellMap S y (munit G r' s')) := by
    intro q' q i k
    have h1 : dbl G x * dbl G y * (cellMap S x (lett q') * cellMap S y (lett q') *
        (cellMap S x (half G q i) * cellMap S y (half G q k))) =
        -(cellMap S x (G.proj * lett q' * half G q i) *
          cellMap S y (G.proj * lett q' * half G q k)) := by
      have h2 := cellMap_anticomm S hxy.symm (even_mul_odd (proj_even G) (lett_odd q'))
        (half_odd G q i)
      calc _ = dbl G x * (dbl G y * cellMap S x (lett q')) * cellMap S y (lett q') *
            (cellMap S x (half G q i) * cellMap S y (half G q k)) := by
              simp only [Matrix.mul_assoc]
        _ = cellMap S x (G.proj * lett q') * (cellMap S y (G.proj * lett q') *
            cellMap S x (half G q i)) * cellMap S y (half G q k) := by
              rw [dbl_comm G hxy.symm, map_mul, map_mul]
              simp only [dbl, Matrix.mul_assoc]
        _ = _ := by
              rw [h2, map_mul _ _ (half G q i), map_mul _ _ (half G q k)]
              simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
    have h3 : ∀ i, G.proj * lett q' * half G q i =
        ∑ r, ∑ s, sp G q' q r s i • munit G r s := by
      intro i
      have h4 := proj_mul_mul_proj G (lett q' * spec G i * lett q)
      unfold sp half
      rw [← h4]
      simp only [Matrix.mul_assoc]
    rw [h1, h3, h3]
    simp only [map_sum, map_smul, Finset.sum_mul]
    simp only [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ => ?_)
    rw [mul_comm]
  have conv4 : ∀ F : Bool → Bool → Bool → Bool → Op (Mode d L C), ∑ r, ∑ s, ∑ r', ∑ s', F r s r' s' =
      ∑ p : Bool × Bool × Bool × Bool, F p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    intro F
    simp only [Fintype.sum_prod_type]
  have hleft : dbl G x * dbl G y * (kin S x y * wav G x y) =
      ∑ q' : LIdx C, ∑ q : LIdx C, ∑ i, ∑ k,
        (lsg q' * (lsg q * (((lam G i + lam G k)⁻¹ : ℝ) : ℂ))) • (dbl G x * dbl G y *
          (cellMap S x (lett q') * cellMap S y (lett q') *
            (cellMap S x (half G q i) * cellMap S y (half G q k)))) := by
    unfold kin wav
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1
    ring
  rw [hleft]
  simp only [hterm, conv4, smul_neg, Finset.smul_sum, smul_smul, Finset.sum_neg_distrib]
  unfold eff
  rw [conv4]
  congr 1
  simp only [← coup_sum, wsum, Finset.mul_sum, Finset.sum_smul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
  congr 1
  ring

theorem oddAt_prod_left {X Y : CellOp C} (hX : IsOddOp X) :
    OddAt S x (cellMap S x X * cellMap S y Y) :=
  (oddAt_cellMap x hX).mul_even (evenAt_cellMap hxy Y)

theorem oddAt_prod_right {X Y : CellOp C} (hY : IsOddOp Y) :
    OddAt S y (cellMap S x X * cellMap S y Y) :=
  (evenAt_cellMap hxy.symm X).mul_odd (oddAt_cellMap y hY)

theorem wav_oddAt_left : OddAt S x (wav G x y) :=
  OddAt.sum _ fun q _ => OddAt.sum _ fun i _ => OddAt.sum _ fun k _ =>
    (oddAt_prod_left hxy (half_odd G q i)).smul _

theorem wav_oddAt_right : OddAt S y (wav G x y) :=
  OddAt.sum _ fun q _ => OddAt.sum _ fun i _ => OddAt.sum _ fun k _ =>
    (oddAt_prod_right hxy (half_odd G q k)).smul _

theorem kin_oddAt_left : OddAt S x (kin S x y) :=
  OddAt.sum _ fun q _ => (oddAt_prod_left hxy (lett_odd q)).smul _

theorem kin_oddAt_right : OddAt S y (kin S x y) :=
  OddAt.sum _ fun q _ => (oddAt_prod_right hxy (lett_odd q)).smul _

end Bond

/-! ### Support, parity and norm -/

theorem prod_mem (x y : Torus d L) (X Y : CellOp C) :
    cellMap S x X * cellMap S y Y ∈ modeAlg (cellModes C {x, y}) :=
  have h1 : cellModes C {x} ⊆ cellModes C {x, y} := fun _ hm => Or.inl hm
  have h2 : cellModes C {y} ⊆ cellModes C {x, y} := fun _ hm => Or.inr hm
  mul_mem (modeAlg_mono h1 (cellMap_mem S x X)) (modeAlg_mono h2 (cellMap_mem S y Y))

theorem wav_mem (x y : Torus d L) : wav G x y ∈ modeAlg (cellModes C {x, y}) :=
  sum_mem fun _ _ => sum_mem fun _ _ => sum_mem fun _ _ =>
    Subalgebra.smul_mem _ (prod_mem x y _ _) _

theorem kin_mem (x y : Torus d L) : kin S x y ∈ modeAlg (cellModes C {x, y}) :=
  sum_mem fun _ _ => Subalgebra.smul_mem _ (prod_mem x y _ _) _

theorem wav_even (x y : Torus d L) : IsEvenOp (wav G x y) :=
  IsEvenOp.sum _ _ fun q _ => IsEvenOp.sum _ _ fun i _ => IsEvenOp.sum _ _ fun k _ =>
    IsEvenOp.smul _ ((cellMap_odd S x (half_odd G q i)).mul (cellMap_odd S y (half_odd G q k)))

theorem kin_even (x y : Torus d L) : IsEvenOp (kin S x y) :=
  IsEvenOp.sum _ _ fun q _ =>
    IsEvenOp.smul _ ((cellMap_odd S x (lett_odd q)).mul (cellMap_odd S y (lett_odd q)))

theorem norm_prod_le (x y : Torus d L) (X Y : CellOp C) :
    ‖cellMap S x X * cellMap S y Y‖ ≤ ‖X‖ * ‖Y‖ := by
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [norm_cellMap, norm_cellMap]

/-- The bound for the wave operator. -/
noncomputable def wavC : ℝ := ∑ q : LIdx C, ∑ i, ∑ k,
  ‖lsg q * (((lam G i + lam G k)⁻¹ : ℝ) : ℂ)‖ * (‖half G q i‖ * ‖half G q k‖)

/-- The bound for the hopping. -/
noncomputable def kinC (C : Type) [Fintype C] : ℝ :=
  ∑ q : LIdx C, ‖lsg q‖ * (‖(lett q : CellOp C)‖ * ‖(lett q : CellOp C)‖)

theorem norm_wav_le (x y : Torus d L) : ‖wav G x y‖ ≤ wavC G := by
  refine norm_sum_le_of_le _ fun q _ => norm_sum_le_of_le _ fun i _ =>
    norm_sum_le_of_le _ fun k _ => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_prod_le x y _ _) (norm_nonneg _)

theorem norm_kin_le (x y : Torus d L) : ‖kin S x y‖ ≤ kinC C := by
  refine norm_sum_le_of_le _ fun q _ => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_prod_le x y _ _) (norm_nonneg _)

theorem wavC_nonneg : 0 ≤ wavC G := by unfold wavC; positivity

theorem kinC_nonneg : 0 ≤ kinC C := by unfold kinC; positivity

/-! ### The hopping of the model -/

theorem eps_add_unitVec (hL : Even L) (x : Torus d L) (j : Fin d) :
    eps (x + unitVec j) = -eps x := by
  rw [← refl_eq_add_unitVec hL j (x j) x (Or.inl rfl), eps_refl hL]

/-- The signs of a bond. -/
noncomputable def bsn (x : Torus d L) (j : Fin d) : ℂ :=
  ((eps x : ℤ) : ℂ) * ((bondSign x j : ℤ) : ℂ)

theorem bsn_sq (x : Torus d L) (j : Fin d) : bsn x j * bsn x j = 1 := by
  unfold bsn
  linear_combination unit_sq (eps x) * ((bondSign x j : ℤ) : ℂ) ^ 2 + unit_sq (bondSign x j)

theorem bsn_star (x : Torus d L) (j : Fin d) : star (bsn x j) = bsn x j := by
  simp [bsn]

theorem norm_bsn (x : Torus d L) (j : Fin d) : ‖bsn x j‖ = 1 := by
  have h := congrArg norm (bsn_sq x j)
  rw [norm_mul, norm_one] at h
  nlinarith [norm_nonneg (bsn x j)]

theorem hop_eq_kin (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) (x : Torus d L) (j : Fin d) :
    hop S x j 0 = bsn x j • kin S x (x + unitVec j) := by
  have hne := ne_add_unitVec hL4 x j
  have hy := eps_add_unitVec hL x j
  obtain ⟨y, hyy⟩ : ∃ y, y = x + unitVec j := ⟨_, rfl⟩
  rw [← hyy] at hne hy ⊢
  have hanti : ∀ (i : C) (σ : Spin), c x i σ * cd y i σ = -(cd y i σ * c x i σ) := by
    intro i σ
    refine ann_mul_cre_of_ne fun h => hne ?_
    exact congrArg Mode.cell h
  have hsgn : ((-1 : ℤˣ) = 1) = False := by simp
  have hterm : ∀ (i : C) (σ : Spin),
      cellMap S x (cre ⟨0, i, σ⟩) * cellMap S y (cre ⟨0, i, σ⟩) -
        cellMap S x (ann ⟨0, i, σ⟩) * cellMap S y (ann ⟨0, i, σ⟩) =
      (((eps x : ℤ) : ℂ) * ((S.kappa i : ℤ) : ℂ)) •
        (cd x i σ * c y i σ + cd y i σ * c x i σ) := by
    intro i σ
    rcases eps_eq_or x with hx | hx
    · have hy1 : eps y ≠ 1 := by rw [hy, hx]; simp
      rw [cellMap_cre_of_even S hx, cellMap_ann_of_even S hx, cellMap_cre_of_odd S hy1,
        cellMap_ann_of_odd S hy1, Matrix.mul_smul, Matrix.mul_smul, hanti, hx]
      simp only [Units.val_one, Int.cast_one, one_mul]
      module
    · have hy1 : eps y = 1 := by rw [hy, hx]; simp
      have hx1 : eps x ≠ 1 := by rw [hx]; simp
      rw [cellMap_cre_of_odd S hx1, cellMap_ann_of_odd S hx1, cellMap_cre_of_even S hy1,
        cellMap_ann_of_even S hy1, Matrix.smul_mul, Matrix.smul_mul, hanti, hx]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      module
  have hkin : kin S x y = ∑ i : C, ∑ σ : Spin,
      (((eps x : ℤ) : ℂ) * ((S.kappa i : ℤ) : ℂ)) •
        (cd x i σ * c y i σ + cd y i σ * c x i σ) := by
    unfold kin
    rw [Fintype.sum_prod_type, sum_singleCell_mode]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
    rw [← hterm, Fintype.sum_bool]
    simp [lsg, lett, sub_eq_add_neg]
  rw [hkin]
  unfold hop
  rw [← hyy, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  · unfold bsn
    linear_combination (-((bondSign x j : ℤ) : ℂ) * ((S.kappa i : ℤ) : ℂ)) * unit_sq (eps x)
  · simp

end MeissnerFlux.OneScale
