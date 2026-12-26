-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SourcesStar

/-!
# The algebra of the symbols of one window

The operators on the Fock space over the events, with the norm of operators on bounded functions.
Every row of an operator is absolutely summable with this norm, and annihilation operators have norm
at most one.
-/

@[expose] public section

namespace MeissnerFlux.Src

open scoped Matrix

variable {Λ : Type*} [Fintype Λ] [LinearOrder Λ] {M : ℕ}

/-- The operators on the events, with the norm of the rows. -/
def Sym (M : ℕ) (Λ : Type*) : Type _ := Op (Event M Λ)

noncomputable instance : NormedRing (Sym M Λ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Op (Event M Λ)))

noncomputable instance : NormedAlgebra ℂ (Sym M Λ) :=
  (Matrix.linftyOpNormedAlgebra : @NormedAlgebra ℂ (Op (Event M Λ)) _
    Matrix.linftyOpNormedRing.toSeminormedRing)

instance : FiniteDimensional ℂ (Sym M Λ) :=
  inferInstanceAs (FiniteDimensional ℂ (Op (Event M Λ)))

instance : CompleteSpace (Sym M Λ) := FiniteDimensional.complete ℂ _

/-- An operator on the events as a symbol. -/
noncomputable def toSym : Op (Event M Λ) ≃ₐ[ℂ] Sym M Λ :=
  (AlgEquiv.refl : Op (Event M Λ) ≃ₐ[ℂ] Op (Event M Λ))

theorem sym_row_le (D : Op (Event M Λ)) (ω : Finset (Event M Λ)) :
    ∑ ω', ‖D ω ω'‖ ≤ ‖toSym D‖ := by
  have h1 : ‖toSym D‖ = _ := Matrix.linfty_opNorm_def D
  rw [h1]
  have h2 := Finset.le_sup (f := fun ω : Finset (Event M Λ) =>
    ∑ ω', ‖D ω ω'‖₊) (Finset.mem_univ ω)
  have h3 := NNReal.coe_le_coe.2 h2
  push_cast at h3
  exact h3

theorem sym_norm_le (D : Op (Event M Λ)) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ ω, ∑ ω', ‖D ω ω'‖ ≤ r) : ‖toSym D‖ ≤ r := by
  have h1 : ‖toSym D‖ = _ := Matrix.linfty_opNorm_def D
  rw [h1]
  have h2 : (Finset.univ.sup fun ω : Finset (Event M Λ) =>
      ∑ ω', ‖D ω ω'‖₊) ≤ (⟨r, hr⟩ : NNReal) := by
    refine Finset.sup_le fun ω _ => ?_
    refine NNReal.coe_le_coe.1 ?_
    push_cast
    exact h ω
  exact NNReal.coe_le_coe.2 h2

instance : NormOneClass (Sym M Λ) := by
  refine ⟨?_⟩
  rw [← map_one (toSym (M := M) (Λ := Λ))]
  refine le_antisymm (sym_norm_le _ zero_le_one fun ω => ?_) ?_
  · rw [Finset.sum_eq_single ω]
    · simp
    · intro ω' _ h
      rw [Matrix.one_apply_ne h.symm, norm_zero]
    · simp
  · refine le_trans ?_ (sym_row_le 1 ∅)
    refine le_trans ?_ (Finset.single_le_sum (f := fun ω' => ‖(1 : Op (Event M Λ)) ∅ ω'‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ ∅))
    simp

theorem sym_norm_ann_le (e : Event M Λ) : ‖toSym (ann e)‖ ≤ 1 := by
  refine sym_norm_le _ zero_le_one fun ω => ?_
  rw [Finset.sum_eq_single (insert e ω)]
  · unfold ann
    split_ifs
    · simp [jwSign]
    · simp
  · intro ω' _ hne
    unfold ann
    rw [ite_eq_right, norm_zero]
    rintro ⟨h1, rfl⟩
    exact hne (Finset.insert_erase h1).symm
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem sym_norm_pair_le (e e' : Event M Λ) : ‖toSym (ann e * ann e')‖ ≤ 1 := by
  rw [map_mul]
  exact (norm_mul_le _ _).trans (mul_le_one₀ (sym_norm_ann_le e) (norm_nonneg _) (sym_norm_ann_le e'))

/-- Pairs commute. -/
theorem commute_pair (e₁ e₂ e₃ e₄ : Event M Λ) :
    Commute (ann e₁ * ann e₂ : Op (Event M Λ)) (ann e₃ * ann e₄) := by
  have h : ∀ i j : Event M Λ, (ann i * ann j : Op (Event M Λ)) = -(ann j * ann i) := fun i j =>
    eq_neg_of_add_eq_zero_left (isCar_ann.anti i j)
  change ann e₁ * ann e₂ * (ann e₃ * ann e₄) = ann e₃ * ann e₄ * (ann e₁ * ann e₂)
  calc _ = ann e₁ * (ann e₂ * ann e₃) * ann e₄ := by simp only [mul_assoc]
    _ = -(ann e₁ * ann e₃) * (ann e₂ * ann e₄) := by rw [h e₂ e₃]; noncomm_ring
    _ = -(ann e₃ * (ann e₁ * ann e₄) * ann e₂) := by rw [h e₁ e₃, h e₂ e₄]; noncomm_ring
    _ = _ := by rw [h e₁ e₄]; noncomm_ring

/-! ### Counting events with a weight -/

/-- The weighted number of the events. -/
noncomputable def cnt (g : Event M Λ → ℝ) : Op (Event M Λ) :=
  Matrix.diagonal fun ω => ((∑ e ∈ ω, g e : ℝ) : ℂ)

theorem ann_mul_cnt (g : Event M Λ → ℝ) (e : Event M Λ) :
    ann e * cnt g - cnt g * ann e = (g e : ℂ) • (ann e : Op (Event M Λ)) := by
  ext ω ω'
  unfold cnt
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  unfold ann
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    rw [← Finset.add_sum_erase _ _ h1]
    push_cast
    ring
  · simp

theorem pair_mul_cnt (g : Event M Λ → ℝ) (e e' : Event M Λ) {r : ℝ} (h : g e = r) (h' : g e' = r) :
    ann e * ann e' * cnt g - cnt g * (ann e * ann e') =
      ((2 * r : ℝ) : ℂ) • (ann e * ann e' : Op (Event M Λ)) := by
  have h1 := ann_mul_cnt g e
  have h2 := ann_mul_cnt g e'
  rw [h] at h1
  rw [h'] at h2
  have h3 : ann e * ann e' * cnt g - cnt g * (ann e * ann e') =
      ann e * (ann e' * cnt g - cnt g * ann e') + (ann e * cnt g - cnt g * ann e) * ann e' := by
    noncomm_ring
  rw [h3, h1, h2]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← add_smul]
  congr 1
  push_cast
  ring

theorem row_comm_cnt (g : Event M Λ → ℝ) (hg : ∀ e, 0 ≤ g e) (D : Op (Event M Λ)) :
    ∑ ω, ‖D ∅ ω‖ * ∑ e ∈ ω, g e ≤ ‖toSym (D * cnt g - cnt g * D)‖ := by
  refine le_trans (le_of_eq ?_) (sym_row_le _ ∅)
  refine Finset.sum_congr rfl fun ω _ => ?_
  unfold cnt
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Finset.sum_empty,
    Complex.ofReal_zero, zero_mul, sub_zero, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun e _ => hg e)]

/-! ### Sums of pairs -/

section Pairs

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℂ 𝔸]

theorem norm_win_sym_le {a : Event M Λ → 𝔸} (ha : ∀ e, ‖a e‖ ≤ 1) (D : Op (Event M Λ)) :
    ‖win a D‖ ≤ ‖toSym D‖ := (norm_win_le ha D).trans (sym_row_le D ∅)

theorem norm_win_mul_sum_sub_le {a : Event M Λ → 𝔸} (ha : ∀ e, ‖a e‖ ≤ 1) {ι : Type*}
    (I : Finset ι) (z : ι → ℂ) (e₁ e₂ : ι → Event M Λ) {g : Event M Λ → ℝ} (hg : ∀ e, 0 ≤ g e)
    (hcost : ∀ e, ∑ i ∈ I, ‖z i‖ * pairCost a (e₁ i) (e₂ i) e ≤ g e) (D : Op (Event M Λ)) :
    ‖win a (D * ∑ i ∈ I, z i • (ann (e₁ i) * ann (e₂ i))) -
        win a (∑ i ∈ I, z i • (ann (e₁ i) * ann (e₂ i))) * win a D‖ ≤
      ‖toSym (D * cnt g - cnt g * D)‖ := by
  refine le_trans ?_ (row_comm_cnt g hg D)
  have h1 : win a (D * ∑ i ∈ I, z i • (ann (e₁ i) * ann (e₂ i))) -
        win a (∑ i ∈ I, z i • (ann (e₁ i) * ann (e₂ i))) * win a D =
      ∑ i ∈ I, z i • (win a (D * (ann (e₁ i) * ann (e₂ i))) -
        win a (ann (e₁ i) * ann (e₂ i)) * win a D) := by
    change winL a _ - winL a _ * _ = ∑ i ∈ I, z i • (winL a _ - winL a _ * _)
    simp only [Finset.mul_sum, map_sum, Matrix.mul_smul, map_smul, Finset.sum_mul, smul_mul_assoc,
      smul_sub, Finset.sum_sub_distrib]
  rw [h1]
  calc _ ≤ ∑ i ∈ I, ‖z i‖ * ∑ ω, ‖D ∅ ω‖ * ∑ e ∈ ω, pairCost a (e₁ i) (e₂ i) e := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (norm_win_mul_pair_sub_le ha _ _ D) (norm_nonneg _)
    _ = ∑ ω, ‖D ∅ ω‖ * ∑ e ∈ ω, ∑ i ∈ I, ‖z i‖ * pairCost a (e₁ i) (e₂ i) e := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ _ := by
        refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact Finset.sum_le_sum fun e _ => hcost e

/-! ### Rescaled letters -/

/-- The operator `D` with the annihilation operators multiplied by `K`. -/
noncomputable def scl (K : ℝ) (D : Op (Event M Λ)) : Op (Event M Λ) :=
  fun ω ω' => (K : ℂ) ^ ω'.card * ((K : ℂ) ^ ω.card)⁻¹ * D ω ω'

theorem scl_add (K : ℝ) (D D' : Op (Event M Λ)) : scl K (D + D') = scl K D + scl K D' := by
  ext ω ω'
  simp only [scl, Matrix.add_apply]
  ring

theorem scl_smul (K : ℝ) (z : ℂ) (D : Op (Event M Λ)) : scl K (z • D) = z • scl K D := by
  ext ω ω'
  simp only [scl, Matrix.smul_apply, smul_eq_mul]
  ring

theorem scl_zero (K : ℝ) : scl K (0 : Op (Event M Λ)) = 0 := by
  ext ω ω'
  simp [scl]

theorem scl_sum (K : ℝ) {ι : Type*} (I : Finset ι) (D : ι → Op (Event M Λ)) :
    scl K (∑ i ∈ I, D i) = ∑ i ∈ I, scl K (D i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [scl_zero]
  | insert i I hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, scl_add, ih]

variable {K : ℝ} (hK : K ≠ 0)
include hK

theorem scl_one : scl K (1 : Op (Event M Λ)) = 1 := by
  ext ω ω'
  unfold scl
  by_cases h : ω = ω'
  · subst h
    have : (K : ℂ) ^ ω.card ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hK)
    rw [Matrix.one_apply_eq, mul_one, mul_inv_cancel₀ this]
  · rw [Matrix.one_apply_ne h, mul_zero]

theorem scl_mul (D D' : Op (Event M Λ)) : scl K (D * D') = scl K D * scl K D' := by
  ext ω ω'
  simp only [scl, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω'' _ => ?_
  have : (K : ℂ) ^ ω''.card ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hK)
  field_simp

theorem scl_ann (e : Event M Λ) : scl K (ann e) = (K : ℂ) • (ann e : Op (Event M Λ)) := by
  ext ω ω'
  simp only [scl, Matrix.smul_apply, smul_eq_mul]
  unfold ann
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    have : (K : ℂ) ^ (ω'.erase e).card ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hK)
    rw [← Finset.card_erase_add_one h1, pow_succ]
    field_simp
  · simp

theorem scl_pair (e e' : Event M Λ) :
    scl K (ann e * ann e') = ((K : ℂ) ^ 2) • (ann e * ann e' : Op (Event M Λ)) := by
  rw [scl_mul hK, scl_ann hK, scl_ann hK, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

theorem scl_list_prod {ι : Type*} (l : List ι) (D : ι → Op (Event M Λ)) :
    scl K (l.map D).prod = (l.map fun i => scl K (D i)).prod := by
  induction l with
  | nil => simp [scl_one hK]
  | cons i l ih => rw [List.map_cons, List.prod_cons, scl_mul hK, ih, List.map_cons, List.prod_cons]

omit [NormOneClass 𝔸] hK in
theorem ofFn_smul_prod' {k : ℕ} (z : Fin k → ℂ) (Y : Fin k → 𝔸) :
    (List.ofFn fun i => z i • Y i).prod = (∏ i, z i) • (List.ofFn Y).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih fun i => z i.succ, List.ofFn_succ, List.prod_cons,
      Fin.prod_univ_succ, smul_mul_smul_comm]

theorem vec_scale (a : Event M Λ → 𝔸) (ω : Finset (Event M Λ)) :
    vec a ω = (K : ℂ) ^ ω.card • vec (fun e => (K : ℂ)⁻¹ • a e) ω := by
  have hK' : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hK
  have h1 : slot a ω = fun τ => (K : ℂ) ^ (fib ω τ).card •
      slot (fun e => (K : ℂ)⁻¹ • a e) ω τ := by
    funext τ
    rcases fib_cases ω τ with h | ⟨l, h⟩ | h
    · rw [slot_empty _ h, slot_empty _ h, h]
      simp
    · rw [slot_singleton _ h, slot_singleton _ h, h, Finset.card_singleton, pow_one, smul_smul,
        mul_inv_cancel₀ hK', one_smul]
    · rw [slot_two _ h, slot_two _ h, smul_zero]
  have h2 : ω.card = ∑ τ, (fib ω τ).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := slice) (t := Finset.univ) fun _ _ =>
      Finset.mem_coe.2 (Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun τ _ => card_filter_slice ω τ
  unfold vec
  rw [h1, ofFn_smul_prod', Finset.prod_pow_eq_pow_sum, ← h2]

theorem win_scale (a : Event M Λ → 𝔸) (D : Op (Event M Λ)) :
    win a D = win (fun e => (K : ℂ)⁻¹ • a e) (scl K D) := by
  unfold win act
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [vec_scale hK a ω, smul_smul]
  congr 1
  simp only [scl, Finset.card_empty, pow_zero, inv_one, mul_one]
  ring

end Pairs

end MeissnerFlux.Src
