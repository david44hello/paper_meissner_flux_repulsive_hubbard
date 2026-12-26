-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.InfraredCell
public import MeissnerFlux.Proofs.Excited

/-!
# The commutators of the pair field with the Hamiltonian (Section 6)
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

namespace IR

open scoped Matrix Matrix.Norms.L2Operator

/-! ### A double commutator of sums of local operators -/

theorem norm_dbl_local {n X : Type*} [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X]
    (Φ : X → Matrix n n ℂ) (hΦ : ∀ x y, Commute (Φ x)ᴴ (Φ y)) {B : ℝ} (hB : ∀ x, ‖Φ x‖ ≤ B)
    (A : Matrix n n ℂ) (R : Finset X) (hA : ∀ y, y ∉ R → Commute A (Φ y))
    (hA' : ∀ y, y ∉ R → Commute A (Φ y)ᴴ) :
    ‖(∑ x, Φ x)ᴴ * (A * ∑ x, Φ x - (∑ x, Φ x) * A) -
        (A * ∑ x, Φ x - (∑ x, Φ x) * A) * (∑ x, Φ x)ᴴ‖ ≤ 4 * ‖A‖ * (R.card * B) ^ 2 := by
  set OR := ∑ x ∈ R, Φ x with hOR
  set O' := ∑ x ∈ Rᶜ, Φ x with hO'
  have hsum : ∑ x, Φ x = OR + O' := (Finset.sum_add_sum_compl R Φ).symm
  have hAO : Commute A O' := Commute.sum_right _ _ _ fun y hy => hA y (Finset.mem_compl.1 hy)
  have hAO' : Commute A O'ᴴ := by
    rw [hO', Matrix.conjTranspose_sum]
    exact Commute.sum_right _ _ _ fun y hy => hA' y (Finset.mem_compl.1 hy)
  have hOO : Commute OR O'ᴴ := by
    rw [hO', Matrix.conjTranspose_sum]
    exact Commute.sum_right _ _ _ fun y _ => Commute.sum_left _ _ _ fun x _ => (hΦ y x).symm
  have hcom : ∀ x y, Commute (Φ x)ᴴ (Φ y) := hΦ
  set D := A * OR - OR * A with hD
  have hDO : Commute D O'ᴴ := (hAO'.mul_left hOO).sub_left (hOO.mul_left hAO')
  have h1 : A * (OR + O') - (OR + O') * A = D := by
    rw [Matrix.mul_add, Matrix.add_mul, hAO.eq, hD]
    abel
  have h2 : (OR + O')ᴴ * D - D * (OR + O')ᴴ = ORᴴ * D - D * ORᴴ := by
    rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul, hDO.eq]
    abel
  rw [hsum, h1, h2]
  have hOn : ‖OR‖ ≤ R.card * B := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hB x).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul]
  have hDn : ‖D‖ ≤ 2 * ‖A‖ * ‖OR‖ := by
    calc ‖D‖ ≤ ‖A * OR‖ + ‖OR * A‖ := norm_sub_le _ _
      _ ≤ ‖A‖ * ‖OR‖ + ‖OR‖ * ‖A‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ = _ := by ring
  calc ‖ORᴴ * D - D * ORᴴ‖ ≤ ‖ORᴴ * D‖ + ‖D * ORᴴ‖ := norm_sub_le _ _
    _ ≤ ‖ORᴴ‖ * ‖D‖ + ‖D‖ * ‖ORᴴ‖ :=
      add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ = 2 * ‖OR‖ * ‖D‖ := by rw [Matrix.l2_opNorm_conjTranspose]; ring
    _ ≤ 2 * ‖OR‖ * (2 * ‖A‖ * ‖OR‖) := by gcongr
    _ = 4 * ‖A‖ * ‖OR‖ ^ 2 := by ring
    _ ≤ _ := by gcongr

section Lattice

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] {S : CellData C}

/-- `[T_k†, [A, T_k]]`. -/
noncomputable def dbl (G : GoodCell S) (k : Torus d L) (A : Op (Mode d L C)) : Op (Mode d L C) :=
  (fourierOp (pairP G) k)ᴴ * (A * fourierOp (pairP G) k - fourierOp (pairP G) k * A) -
    (A * fourierOp (pairP G) k - fourierOp (pairP G) k * A) * (fourierOp (pairP G) k)ᴴ

theorem dbl_add (G : GoodCell S) (k : Torus d L) (X Y : Op (Mode d L C)) :
    dbl G k (X + Y) = dbl G k X + dbl G k Y := by
  simp only [dbl, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem dbl_smul (G : GoodCell S) (k : Torus d L) (z : ℂ) (X : Op (Mode d L C)) :
    dbl G k (z • X) = z • dbl G k X := by
  simp only [dbl, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]

theorem dbl_sum (G : GoodCell S) (k : Torus d L) {ι : Type*} (s : Finset ι)
    (X : ι → Op (Mode d L C)) : dbl G k (∑ i ∈ s, X i) = ∑ i ∈ s, dbl G k (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dbl]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dbl_add, ih]

theorem dbl_of_commute (G : GoodCell S) (k : Torus d L) {X : Op (Mode d L C)}
    (h : ∀ y : Torus d L, Commute X (pairP G y)) : dbl G k X = 0 := by
  have h1 : Commute X (fourierOp (pairP G) k) := by
    unfold fourierOp
    exact (Commute.sum_right _ _ _ fun y _ => (h y).smul_right _).smul_right _
  unfold dbl
  rw [h1.eq, sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_self]

/-- The double commutator with an operator of few cells is of the order `1 / N`. -/
theorem norm_dbl_le (G : GoodCell S) (k : Torus d L) (A : Op (Mode d L C))
    (R : Finset (Torus d L)) (hA : ∀ y, y ∉ R → Commute A (pairP G y)) :
    ‖dbl G k A‖ ≤ 4 * ‖A‖ * (R.card * ‖G.flip‖) ^ 2 / (L : ℝ) ^ d := by
  classical
  have hN := volume_pos d L
  set r : ℝ := Real.sqrt ((L : ℝ) ^ d)⁻¹ with hr
  have hr2 : r ^ 2 = ((L : ℝ) ^ d)⁻¹ := Real.sq_sqrt (inv_nonneg.2 hN.le)
  have h := norm_dbl_local (fun x : Torus d L => ((r : ℂ) * SpinOrder.torusChar k x) • pairP G x)
    (fun x y => by
      rw [Matrix.conjTranspose_smul, pairP_adjoint]
      exact ((pairP_commute_pairP G x y).smul_left _).smul_right _)
    (B := r * ‖G.flip‖) (fun x => by
      rw [norm_smul, norm_mul, norm_torusChar, mul_one, norm_pairP, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)])
    A R (fun y hy => (hA y hy).smul_right _) (fun y hy => by
      rw [Matrix.conjTranspose_smul, pairP_adjoint]
      exact (hA y hy).smul_right _)
  have hsum : ∑ x : Torus d L, ((r : ℂ) * SpinOrder.torusChar k x) • pairP G x =
      fourierOp (pairP G) k := by
    rw [fourierOp_eq, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => (smul_smul _ _ _).symm
  rw [hsum] at h
  refine h.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, ← hr2]
  ring

theorem cellPar_commute_pairP (G : GoodCell S) (x y : Torus d L) :
    Commute (Exc.cellPar S x) (pairP G y) := by
  unfold Exc.cellPar pairP
  refine Commute.smul_right ?_ _
  by_cases hxy : x = y
  · subst hxy
    exact (Exc.isEvenOp_iff_commute.1 (isEvenOp_flip G)).map (cellMap S x)
  · exact Exc.cellMap_commute_of_ne S hxy Exc.isEvenOp_parity _

theorem dbl_odd (G : GoodCell S) (k x : Torus d L) {A : Op (Mode d L C)}
    (hA : Exc.cellPar S x * A * Exc.cellPar S x = -A) :
    Exc.cellPar S x * dbl G k A * Exc.cellPar S x = -dbl G k A := by
  have hsq := Exc.cellPar_sq S x
  have hT : Commute (Exc.cellPar S x) (fourierOp (pairP G) k) := by
    unfold fourierOp
    exact (Commute.sum_right _ _ _ fun y _ => (cellPar_commute_pairP G x y).smul_right _).smul_right _
  have hT' : Commute (Exc.cellPar S x) (fourierOp (pairP G) k)ᴴ := by
    rw [fourierOp_adjoint]
    refine (Commute.sum_right _ _ _ fun y _ => ?_).smul_right _
    rw [pairP_adjoint]
    exact (cellPar_commute_pairP G x y).smul_right _
  have h1 : Exc.cellPar S x * fourierOp (pairP G) k * Exc.cellPar S x = fourierOp (pairP G) k := by
    rw [hT.eq, Matrix.mul_assoc, hsq, Matrix.mul_one]
  have h2 : Exc.cellPar S x * (fourierOp (pairP G) k)ᴴ * Exc.cellPar S x =
      (fourierOp (pairP G) k)ᴴ := by
    rw [hT'.eq, Matrix.mul_assoc, hsq, Matrix.mul_one]
  unfold dbl
  simp only [Matrix.mul_sub, Matrix.sub_mul, Exc.cellPar_conj_mul, h1, h2, hA, Matrix.mul_neg,
    Matrix.neg_mul]
  abel

/-! ### The commutators with the Hamiltonian -/

theorem h₀_mul_flip (G : GoodCell S) : G.h₀ * G.flip = 0 := by
  rw [← proj_mul_flip, ← Matrix.mul_assoc, Exc.h₀_mul_proj, Matrix.zero_mul]

theorem flip_mul_h₀ (G : GoodCell S) : G.flip * G.h₀ = 0 := by
  rw [← flip_mul_proj, Matrix.mul_assoc, Exc.proj_mul_h₀, Matrix.mul_zero]

theorem bigK_commute_pairP (G : GoodCell S) (y : Torus d L) :
    Commute (Exc.bigK G d L) (pairP G y) := by
  unfold Exc.bigK
  refine Commute.sum_left _ _ _ fun x _ => ?_
  by_cases hxy : x = y
  · subst hxy
    unfold pairP
    refine Commute.smul_right ?_ _
    change cellMap S x G.h₀ * cellMap S x G.flip = cellMap S x G.flip * cellMap S x G.h₀
    rw [← map_mul, ← map_mul, h₀_mul_flip, flip_mul_h₀]
  · exact (pairP_commute G (P := {x}) (by simpa using Ne.symm hxy) (cellMap_mem S x _)).symm

theorem num_commute_pairP (G : GoodCell S) {x y : Torus d L} (hxy : y ≠ x) :
    Commute (cellMap S x (Exc.numDev C)) (pairP G y) :=
  (pairP_commute G (P := {x}) (by simpa using hxy) (cellMap_mem S x _)).symm

theorem hop_commute_pairP (G : GoodCell S) (b : Bond d L) (A : ℝ) {y : Torus d L}
    (h1 : y ≠ b.1) (h2 : y ≠ b.1 + unitVec b.2) : Commute (hop S b.1 b.2 A) (pairP G y) :=
  (pairP_commute G (P := {b.1, b.1 + unitVec b.2}) (by simp [h1, h2]) (hop_mem S b.1 b.2 A)).symm

/-- The mean value of the double commutator is of the order `t'²`. -/
theorem dbl_mean_le (G : GoodCell S) (d : ℕ) [NeZero d] (Cν : ℝ) :
    ∃ K > 0, ∃ t₁ > 0, ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → ∀ t' μ T α : ℝ, 0 < t' → t' ≤ t₁ →
      |μ| ≤ Cν * t' ^ 2 → 0 ≤ T → T ≤ t' ^ 2 → ∀ k : Torus d L,
        (thermal T (hamTwist (S.shift μ) d L t' α)
          (dbl G k (hamTwist (S.shift μ) d L t' α))).re ≤ K * t' ^ 2 := by
  classical
  obtain ⟨K, hK, t₁, ht₁, h⟩ := odd_mean_le G d Cν
  set B : ℝ := ‖G.flip‖ with hB
  set c₁ : ℝ := 4 * (4 * Fintype.card C) * (2 * B) ^ 2 with hc₁
  set c₂ : ℝ := 4 * ‖Exc.numDev C‖ * B ^ 2 with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  refine ⟨d * (K * c₁) + |Cν| * c₂ + 1, by positivity, t₁, ht₁, ?_⟩
  intro L _ hL hL4 t' μ T α ht' ht1 hμ hT hTt k
  have hN := volume_pos d L
  set H := hamTwist (S.shift μ) d L t' α with hHdef
  have hH : H.IsHermitian := hamGen_isHermitian _ t' 0 _
  have hhop : ∀ b : Bond d L, ‖thermal T H (dbl G k (hop S b.1 b.2 (twist d L α b)))‖ ≤
      K * t' * (c₁ / (L : ℝ) ^ d) := by
    intro b
    refine (h L hL hL4 t' μ T α ht' ht1 hμ hT hTt b.1 _
      (dbl_odd G k b.1 (Exc.cellPar_hop S hL4 b.1 b.2 _))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_dbl_le G k _ {b.1, b.1 + unitVec b.2} fun y hy => ?_).trans ?_
    · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      exact hop_commute_pairP G b _ hy.1 hy.2
    · have hc : ((({b.1, b.1 + unitVec b.2} : Finset (Torus d L)).card : ℕ) : ℝ) ≤ 2 := by
        exact_mod_cast Finset.card_le_two
      have hn := Exc.norm_hop_le S b.1 b.2 (twist d L α b)
      rw [hc₁]
      gcongr
  have hnum : ∀ x : Torus d L, ‖thermal T H (dbl G k (cellMap S x (Exc.numDev C)))‖ ≤
      c₂ / (L : ℝ) ^ d := by
    intro x
    refine (norm_thermal_le hH _ T).trans ?_
    refine (norm_dbl_le G k _ {x} fun y hy => ?_).trans (le_of_eq ?_)
    · exact num_commute_pairP G (by simpa using hy)
    · rw [norm_cellMap, Finset.card_singleton, Nat.cast_one, one_mul]
  have hexp : dbl G k H = (t' : ℂ) • ∑ b : Bond d L, dbl G k (hop S b.1 b.2 (twist d L α b)) +
      (-μ : ℂ) • ∑ x : Torus d L, dbl G k (cellMap S x (Exc.numDev C)) := by
    rw [hHdef, Exc.hamTwist_shift G, dbl_add, dbl_add, dbl_add,
      dbl_of_commute G k (bigK_commute_pairP G), dbl_smul, dbl_smul, dbl_smul,
      dbl_of_commute G k (X := 1) fun y => Commute.one_left _, smul_zero, add_zero, zero_add]
    unfold Exc.bigV Exc.bigM
    rw [dbl_sum, dbl_sum]
  refine (Complex.re_le_norm _).trans ?_
  rw [hexp, Exc.thermal_add, Exc.thermal_smul, Exc.thermal_smul, Exc.thermal_sum, Exc.thermal_sum]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg ht'.le, norm_neg, Complex.norm_real,
    Real.norm_eq_abs]
  have h1 : ‖∑ b : Bond d L, thermal T H (dbl G k (hop S b.1 b.2 (twist d L α b)))‖ ≤
      d * (K * t' * c₁) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ => hhop b).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul, ← Finset.card_univ, card_torus]
    field_simp
  have h2 : ‖∑ x : Torus d L, thermal T H (dbl G k (cellMap S x (Exc.numDev C)))‖ ≤ c₂ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ => hnum b).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul, card_torus]
    field_simp
  have h3 : |μ| ≤ |Cν| * t' ^ 2 :=
    hμ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have h4 := mul_le_mul_of_nonneg_left h1 ht'.le
  have h5 : |μ| * ‖∑ x : Torus d L, thermal T H (dbl G k (cellMap S x (Exc.numDev C)))‖ ≤
      |Cν| * t' ^ 2 * c₂ := mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
  nlinarith [sq_nonneg t']

/-- The commutator of the Hamiltonian with the pair field of one cell. -/
theorem norm_comm_pairP_le (G : GoodCell S) {L : ℕ} [NeZero L] (t' μ α : ℝ) (y : Torus d L) :
    ‖hamTwist (S.shift μ) d L t' α * pairP G y - pairP G y * hamTwist (S.shift μ) d L t' α‖ ≤
      |t'| * (2 * d * (2 * (4 * Fintype.card C) * ‖G.flip‖)) +
        |μ| * (2 * ‖Exc.numDev C‖ * ‖G.flip‖) := by
  classical
  set P := pairP G y with hP
  have hcn : ∀ X : Op (Mode d L C), ‖X * P - P * X‖ ≤ 2 * ‖X‖ * ‖G.flip‖ := by
    intro X
    have h1 := Matrix.l2_opNorm_mul X P
    have h2 := Matrix.l2_opNorm_mul P X
    rw [hP, norm_pairP] at h1 h2
    refine (norm_sub_le _ _).trans ?_
    rw [hP]
    linarith
  set R : Finset (Bond d L) := (Finset.univ.image fun l : Fin d => ((y, l) : Bond d L)) ∪
    Finset.univ.image fun l : Fin d => ((y - unitVec l, l) : Bond d L) with hR
  have hcard : (R.card : ℝ) ≤ 2 * d := by
    have h1 : R.card ≤ d + d := by
      refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
      · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
    have h2 : (R.card : ℝ) ≤ ((d + d : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hexp : hamTwist (S.shift μ) d L t' α * P - P * hamTwist (S.shift μ) d L t' α =
      (t' : ℂ) • ∑ b ∈ R, (hop S b.1 b.2 (twist d L α b) * P - P * hop S b.1 b.2 (twist d L α b)) +
        (-μ : ℂ) • (cellMap S y (Exc.numDev C) * P - P * cellMap S y (Exc.numDev C)) := by
    have hV : Exc.bigV S d L α * P - P * Exc.bigV S d L α =
        ∑ b ∈ R, (hop S b.1 b.2 (twist d L α b) * P - P * hop S b.1 b.2 (twist d L α b)) := by
      unfold Exc.bigV
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
      rw [hR, Finset.mem_union, not_or] at hb
      have h1 : y ≠ b.1 := fun h => hb.1 (Finset.mem_image.2 ⟨b.2, Finset.mem_univ _, by rw [h]⟩)
      have h2 : y ≠ b.1 + unitVec b.2 := fun h =>
        hb.2 (Finset.mem_image.2 ⟨b.2, Finset.mem_univ _, by rw [h, add_sub_cancel_right]⟩)
      rw [(hop_commute_pairP G b _ h1 h2).eq, sub_self]
    have hM : Exc.bigM S d L * P - P * Exc.bigM S d L =
        cellMap S y (Exc.numDev C) * P - P * cellMap S y (Exc.numDev C) := by
      unfold Exc.bigM
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single y]
      · intro x _ hx
        rw [(num_commute_pairP G (Ne.symm hx)).eq, sub_self]
      · intro h
        exact absurd (Finset.mem_univ y) h
    have hK := (bigK_commute_pairP G y).eq
    rw [← hP] at hK
    rw [← hV, ← hM, Exc.hamTwist_shift G]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hK, smul_sub]
    abel
  rw [hexp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have hF := norm_nonneg G.flip
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  · refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _b ∈ R, 2 * (4 * Fintype.card C) * ‖G.flip‖ := by
          refine Finset.sum_le_sum fun b _ => (hcn _).trans ?_
          have := Exc.norm_hop_le S b.1 b.2 (twist d L α b)
          gcongr
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
  · refine (hcn _).trans (le_of_eq ?_)
    rw [norm_cellMap]

end Lattice

end IR

end MeissnerFlux
