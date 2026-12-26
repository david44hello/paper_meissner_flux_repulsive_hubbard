-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.BarrierPairs
public import MeissnerFlux.Proofs.BarrierFourier

/-!
# The mean over all translations (Lemma 12.7)
-/

@[expose] public section

namespace MeissnerFlux.Barrier

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- The operator `∑ f(x) A_x`. -/
noncomputable def linOp (A : Torus d L → Op (Mode d L C)) (f : Torus d L → ℂ) : Op (Mode d L C) :=
  ∑ x, f x • A x

omit [NeZero d] in
theorem linOp_adj (A : Torus d L → Op (Mode d L C)) (f : Torus d L → ℂ) :
    (linOp A f)ᴴ = linOp (fun x => (A x)ᴴ) fun x => starRingEnd ℂ (f x) := by
  unfold linOp
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_smul]
  rfl

omit [NeZero d] in
theorem linOp_add (A A' : Torus d L → Op (Mode d L C)) (f : Torus d L → ℂ) :
    linOp (fun x => A x + A' x) f = linOp A f + linOp A' f := by
  unfold linOp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => smul_add _ _ _

omit [NeZero d] in
theorem linOp_smul (z : ℂ) (A : Torus d L → Op (Mode d L C)) (f : Torus d L → ℂ) :
    linOp (fun x => z • A x) f = z • linOp A f := by
  unfold linOp
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => smul_comm _ _ _

omit [NeZero d] in
theorem linOp_gr {A : Torus d L → Op (Mode d L C)} {z : ℝ}
    (hA : ∀ x, IsGr (totalNum d L C) z (A x)) (f : Torus d L → ℂ) :
    IsGr (totalNum d L C) z (linOp A f) :=
  IsGr.sum _ _ fun x _ => (hA x).smul _

/-- The weight `⟨(∑ e^{ik·x} A_x)† (∑ e^{ik·x} A_x)⟩`. -/
noncomputable def waveSq (T : ℝ) (H : Op (Mode d L C)) (A : Torus d L → Op (Mode d L C))
    (k : Torus d L) : ℝ := (thermal T H ((linOp A (chr k))ᴴ * linOp A (chr k))).re

omit [NeZero d] in
theorem waveSq_nonneg {H : Op (Mode d L C)} (hH : H.IsHermitian) (T : ℝ)
    (A : Torus d L → Op (Mode d L C)) (k : Torus d L) : 0 ≤ waveSq T H A k :=
  thermal_sq_nonneg hH T _

omit [NeZero d] in
private lemma linOp_mul_apply (A : Torus d L → Op (Mode d L C)) (f : Torus d L → ℂ)
    (B : Op (Mode d L C)) (i j : Finset (Mode d L C)) :
    (linOp A f * B) i j = ∑ x, f x * (A x * B) i j := by
  unfold linOp
  rw [Finset.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

omit [NeZero d] in
/-- The sum over all translations. -/
theorem sum_translate_op {H : Op (Mode d L C)} (hH : H.IsHermitian) (T : ℝ)
    (A : Torus d L → Op (Mode d L C)) (f : Torus d L → ℂ) :
    ∑ r : Torus d L, (thermal T H ((linOp A fun x => f (x - r))ᴴ * linOp A fun x => f (x - r))).re =
      ((L : ℝ) ^ d)⁻¹ * ∑ k, ‖fhat f k‖ ^ 2 * waveSq T H A k := by
  obtain ⟨B, hB, -⟩ := thermal_sq hH T
  unfold waveSq
  simp only [hB, frob, linOp_mul_apply]
  have h1 := fun i j => sum_translate f fun x => (A x * B) i j
  calc ∑ r : Torus d L, ∑ i, ∑ j, ‖∑ x, f (x - r) * (A x * B) i j‖ ^ 2
      = ∑ i, ∑ j, ∑ r : Torus d L, ‖∑ x, f (x - r) * (A x * B) i j‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ((L : ℝ) ^ d)⁻¹ *
          ∑ k, ‖fhat f k‖ ^ 2 * ‖∑ x, chr k x * (A x * B) i j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [h1]
        simp only [mul_comm]
    _ = _ := by
        simp only [← Finset.mul_sum]
        congr 1
        simp only [Finset.mul_sum]
        calc _ = ∑ i, ∑ k, ∑ j, ‖fhat f k‖ ^ 2 * ‖∑ x, chr k x * (A x * B) i j‖ ^ 2 :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_comm

omit [NeZero d] in
/-- The sum over all wave vectors. -/
theorem sum_waveSq {H : Op (Mode d L C)} (hH : H.IsHermitian) (T : ℝ)
    (A : Torus d L → Op (Mode d L C)) :
    ∑ k, waveSq T H A k = (L : ℝ) ^ d * ∑ x, (thermal T H ((A x)ᴴ * A x)).re := by
  obtain ⟨B, hB, -⟩ := thermal_sq hH T
  unfold waveSq
  simp only [hB, frob, linOp_mul_apply]
  have h1 := fun i j => parseval fun x : Torus d L => (A x * B) i j
  calc ∑ k : Torus d L, ∑ i, ∑ j, ‖∑ x, chr k x * (A x * B) i j‖ ^ 2
      = ∑ i, ∑ j, ∑ k : Torus d L, ‖∑ x, chr k x * (A x * B) i j‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, (L : ℝ) ^ d * ∑ x, ‖(A x * B) i j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← h1]
        simp only [mul_comm]
    _ = _ := by
        simp only [← Finset.mul_sum]
        congr 1
        calc _ = ∑ i, ∑ x, ∑ j, ‖(A x * B) i j‖ ^ 2 :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_comm

/-! ### The field operator -/

variable {S : CellData C}

theorem isGr_pairMin (G : GoodCell S) (x : Torus d L) :
    IsGr (totalNum d L C) (-2) (pairMin G x) := isGr_lowOp S x G.bar_isGr_lower

theorem fieldOp_eq (G : GoodCell S) (f : Torus d L → ℂ) :
    fieldOp G f = linOp (pairMin G) f + (linOp (pairMin G) f)ᴴ := by
  rw [linOp_adj]
  unfold fieldOp oTerm linOp
  rw [Finset.sum_add_distrib]

theorem fieldOp_isHermitian (G : GoodCell S) (f : Torus d L → ℂ) : (fieldOp G f).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [fieldOp_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

omit [NeZero d] in
theorem totalNum_isHermitian : (totalNum d L C).IsHermitian := num_isHermitian

omit [NeZero d] in
/-- The mean value of `(A + A†)²` if `A` lowers the number of electrons by two. -/
theorem thermal_sq_split {H A : Op (Mode d L C)} (hH : H.IsHermitian)
    (hN : Commute (totalNum d L C) H) (hA : IsGr (totalNum d L C) (-2) A) (T : ℝ) :
    thermal T H ((A + Aᴴ) * (A + Aᴴ)) = thermal T H (Aᴴ * A) + thermal T H (Aᴴᴴ * Aᴴ) := by
  have h1 : (A + Aᴴ) * (A + Aᴴ) = Aᴴ * A + Aᴴᴴ * Aᴴ + A * A + Aᴴ * Aᴴ := by
    rw [Matrix.conjTranspose_conjTranspose]
    noncomm_ring
  have h2 : thermal T H (A * A) = 0 := (hA.mul hA).thermal_eq_zero hH hN (by norm_num) T
  have hA' := hA.adjoint totalNum_isHermitian
  have h3 : thermal T H (Aᴴ * Aᴴ) = 0 := (hA'.mul hA').thermal_eq_zero hH hN (by norm_num) T
  rw [h1, thermal_add, thermal_add, thermal_add, h2, h3, add_zero, add_zero]

/-- The weight `⟨T_k† T_k⟩` as a sum of two weights. -/
theorem pairWeight_eq (G : GoodCell S) (T t' μ α : ℝ) (k : Torus d L) :
    pairWeight G T t' μ α k = ((L : ℝ) ^ d)⁻¹ *
      (waveSq T (hamTwist (S.shift μ) d L t' α) (pairMin G) k +
        waveSq T (hamTwist (S.shift μ) d L t' α) (fun x => (pairMin G x)ᴴ) k) := by
  set H := hamTwist (S.shift μ) d L t' α with hH
  have hHh : H.IsHermitian := hamTwist_isHermitian _ _ _
  have hN : Commute (totalNum d L C) H := commute_num_hamTwist _ _ _
  set A := linOp (pairMin G) (chr k) with hA
  set A' := linOp (fun x => (pairMin G x)ᴴ) (chr k) with hA'
  have hgA : IsGr (totalNum d L C) (-2) A := linOp_gr (isGr_pairMin G) _
  have hgA' : IsGr (totalNum d L C) (-(-2)) A' :=
    linOp_gr (fun x => (isGr_pairMin G x).adjoint totalNum_isHermitian) _
  have h1 : fourierOp (pairP G) k = (((L : ℝ) ^ d)⁻¹.sqrt : ℂ) • (A + A') := by
    unfold fourierOp
    congr 1
    rw [hA, hA', ← linOp_add]
    unfold linOp
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [exp_dotK, pairP_eq]
  have hL : (0 : ℝ) ≤ ((L : ℝ) ^ d)⁻¹ := by positivity
  have h2 : (fourierOp (pairP G) k)ᴴ * fourierOp (pairP G) k =
      ((((L : ℝ) ^ d)⁻¹ : ℝ) : ℂ) • ((Aᴴ * A + A'ᴴ * A') + (Aᴴ * A' + A'ᴴ * A)) := by
    rw [h1, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hL]
    · rw [Matrix.conjTranspose_add]
      noncomm_ring
  have h3 : thermal T H (Aᴴ * A') = 0 :=
    ((hgA.adjoint totalNum_isHermitian).mul hgA').thermal_eq_zero hHh hN (by norm_num) T
  have h4 : thermal T H (A'ᴴ * A) = 0 :=
    ((hgA'.adjoint totalNum_isHermitian).mul hgA).thermal_eq_zero hHh hN (by norm_num) T
  unfold pairWeight
  rw [← hH, h2, thermal_smul, thermal_add, thermal_add, thermal_add, h3, h4, add_zero,
    add_zero, Complex.re_ofReal_mul, Complex.add_re]
  rfl

theorem pairWeight_nonneg (G : GoodCell S) (T t' μ α : ℝ) (k : Torus d L) :
    0 ≤ pairWeight G T t' μ α k := thermal_sq_nonneg (hamTwist_isHermitian _ _ _) T _

/-- **Lemma 12.7**, the lower bound for the mean of `⟨O²⟩` over all translations. -/
theorem mean_field_ge (G : GoodCell S) (T t' μ α : ℝ) (f : Torus d L → ℂ) {b : ℝ} (hb : 0 ≤ b)
    (𝒦 : Finset (Torus d L)) (h𝒦 : ∀ k ∈ 𝒦, b ≤ ‖fhat f k‖ ∧ b ≤ ‖fhat f (-k)‖) :
    b ^ 2 * ∑ k ∈ 𝒦, pairWeight G T t' μ α k ≤
      ∑ r : Torus d L, (thermal T (hamTwist (S.shift μ) d L t' α)
        (fieldOp G (fun x => f (x - r)) * fieldOp G fun x => f (x - r))).re := by
  set H := hamTwist (S.shift μ) d L t' α with hH
  have hHh : H.IsHermitian := hamTwist_isHermitian _ _ _
  have hN : Commute (totalNum d L C) H := commute_num_hamTwist _ _ _
  have h1 : ∀ r : Torus d L, (thermal T H
      (fieldOp G (fun x => f (x - r)) * fieldOp G fun x => f (x - r))).re =
      (thermal T H ((linOp (pairMin G) fun x => f (x - r))ᴴ *
        linOp (pairMin G) fun x => f (x - r))).re +
      (thermal T H ((linOp (fun x => (pairMin G x)ᴴ) fun x => starRingEnd ℂ (f (x - r)))ᴴ *
        linOp (fun x => (pairMin G x)ᴴ) fun x => starRingEnd ℂ (f (x - r)))).re := by
    intro r
    rw [fieldOp_eq, thermal_sq_split hHh hN (linOp_gr (isGr_pairMin G) _), Complex.add_re, linOp_adj]
  simp only [h1]
  rw [Finset.sum_add_distrib, sum_translate_op hHh,
    sum_translate_op hHh T (fun x => (pairMin G x)ᴴ) fun x => starRingEnd ℂ (f x), ← mul_add,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  simp only [fhat_conj, RCLike.norm_conj]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun k hk => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ 𝒦) fun k _ _ => ?_)
  · rw [pairWeight_eq, ← hH]
    have h2 := pow_le_pow_left₀ hb (h𝒦 k hk).1 2
    have h3 := pow_le_pow_left₀ hb (h𝒦 k hk).2 2
    have h4 := waveSq_nonneg hHh T (pairMin G) k
    have h5 := waveSq_nonneg hHh T (fun x => (pairMin G x)ᴴ) k
    have h6 : (0 : ℝ) ≤ ((L : ℝ) ^ d)⁻¹ := by positivity
    calc b ^ 2 * (((L : ℝ) ^ d)⁻¹ * (waveSq T H (pairMin G) k +
          waveSq T H (fun x => (pairMin G x)ᴴ) k))
        = ((L : ℝ) ^ d)⁻¹ * (b ^ 2 * waveSq T H (pairMin G) k +
          b ^ 2 * waveSq T H (fun x => (pairMin G x)ᴴ) k) := by ring
      _ ≤ _ := by gcongr
  · have h4 := waveSq_nonneg hHh T (pairMin G) k
    have h5 := waveSq_nonneg hHh T (fun x => (pairMin G x)ᴴ) k
    positivity

end MeissnerFlux.Barrier
