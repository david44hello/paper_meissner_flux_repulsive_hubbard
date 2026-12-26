-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.WindowBounds

/-!
# Products of slices: bounds, and the comparison of two ways to split the Hamiltonian
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux.Win

open scoped Matrix Matrix.Norms.L2Operator
open Filter Topology

section Norms

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped MatrixOrder ComplexOrder in
theorem norm_le_one_of_car {X : Matrix n n ℂ} (h : X * Xᴴ + Xᴴ * X = 1) : ‖X‖ ≤ 1 := by
  have h1 : (0 : Matrix n n ℂ) ≤ Xᴴ * X := (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have h2 : Xᴴ * X ≤ 1 := by
    rw [Matrix.le_iff, ← h, add_sub_cancel_right]
    exact Matrix.posSemidef_self_mul_conjTranspose X
  have h3 : ‖Xᴴ * X‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ h1).2 h2
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at h3
  nlinarith [norm_nonneg X]

variable {N : Type*} [Fintype N] [LinearOrder N]

instance normOneClass_op : NormOneClass (Op N) := ⟨CStarRing.norm_one⟩

theorem norm_ann_le (m : N) : ‖(ann m : Op N)‖ ≤ 1 :=
  norm_le_one_of_car (by rw [isCar_ann.mixed, ite_eq_left rfl])

theorem norm_cre_le (m : N) : ‖(cre m : Op N)‖ ≤ 1 := by
  unfold cre
  rw [Matrix.l2_opNorm_conjTranspose]
  exact norm_ann_le m

theorem norm_ofFn_prod_le {M : ℕ} (f : Fin M → Op N) {B : ℝ} (hf : ∀ τ, ‖f τ‖ ≤ B) :
    ‖(List.ofFn f).prod‖ ≤ B ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hB : 0 ≤ B := (norm_nonneg _).trans (hf 0)
    rw [List.ofFn_succ, List.prod_cons, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (hf 0) (ih _ fun τ => hf _) (norm_nonneg _) hB)

theorem norm_ofFn_prod_sub_le {M : ℕ} (f g : Fin M → Op N) {B : ℝ} (hB : 1 ≤ B)
    (hf : ∀ τ, ‖f τ‖ ≤ B) (hg : ∀ τ, ‖g τ‖ ≤ B) :
    ‖(List.ofFn f).prod - (List.ofFn g).prod‖ ≤ B ^ M * ∑ τ, ‖f τ - g τ‖ := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    have h1 := norm_ofFn_prod_le (fun τ : Fin M => g τ.succ) fun τ => hg _
    have h2 := ih (fun τ => f τ.succ) (fun τ => g τ.succ) (fun τ => hf _) fun τ => hg _
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.sum_univ_succ]
    set F := (List.ofFn fun τ : Fin M => f τ.succ).prod
    set G := (List.ofFn fun τ : Fin M => g τ.succ).prod
    set rest := ∑ τ : Fin M, ‖f τ.succ - g τ.succ‖
    have hS : 0 ≤ rest := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have e : f 0 * F - g 0 * G = f 0 * (F - G) + (f 0 - g 0) * G := by noncomm_ring
    rw [e]
    calc ‖f 0 * (F - G) + (f 0 - g 0) * G‖ ≤ ‖f 0‖ * ‖F - G‖ + ‖f 0 - g 0‖ * ‖G‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ B * (B ^ M * rest) + ‖f 0 - g 0‖ * B ^ M :=
          add_le_add (mul_le_mul (hf 0) h2 (norm_nonneg _) hB0)
            (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      _ ≤ B ^ (M + 1) * (‖f 0 - g 0‖ + rest) := by
          have h3 : B ^ M ≤ B ^ (M + 1) := pow_le_pow_right₀ hB M.le_succ
          have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (f 0 - g 0))
          rw [mul_add, pow_succ'] at *
          nlinarith

end Norms

/-! ### The events of one slice -/

section Fib

variable {Λ : Type*} [Fintype Λ] [LinearOrder Λ] {M : ℕ}

/-- The letters of the events in the slice `τ`. -/
def fib (ω : Finset (Event M Λ)) (τ : Fin M) : Finset Λ :=
  Finset.univ.filter fun l => toLex (τ, l) ∈ ω

theorem mem_fib {ω : Finset (Event M Λ)} {τ : Fin M} {l : Λ} :
    l ∈ fib ω τ ↔ (toLex (τ, l) : Event M Λ) ∈ ω := by simp [fib]

@[to_additive sum_event]
theorem prod_event {R : Type*} [CommMonoid R] (ω : Finset (Event M Λ)) (f : Event M Λ → R) :
    ∏ m ∈ ω, f m = ∏ τ, ∏ l ∈ fib ω τ, f (toLex (τ, l)) := by
  have h1 : ∏ m ∈ ω, f m = ∏ m, if m ∈ ω then f m else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have h2 : ∏ m : Event M Λ, (if m ∈ ω then f m else 1) =
      ∏ p : Fin M × Λ, if (toLex p : Event M Λ) ∈ ω then f (toLex p) else 1 :=
    (Fintype.prod_equiv toLex _ _ fun _ => rfl).symm
  rw [h1, h2, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun τ _ => ?_
  unfold fib
  rw [Finset.prod_filter]

theorem card_eq_sum_fib (ω : Finset (Event M Λ)) : ω.card = ∑ τ, (fib ω τ).card := by
  rw [Finset.card_eq_sum_ones, sum_event]
  simp

theorem sep_iff {ω : Finset (Event M Λ)} : Sep ω ↔ ∀ τ, (fib ω τ).card ≤ 1 := by
  constructor
  · intro h τ
    rw [Finset.card_le_one]
    intro l hl l' hl'
    have := h _ (mem_fib.1 hl) _ (mem_fib.1 hl') rfl
    exact congrArg (fun m : Event M Λ => (ofLex m).2) this
  · intro h m hm m' hm' e
    have h1 : (ofLex m).2 ∈ fib ω (ofLex m).1 := mem_fib.2 hm
    have h2 : (ofLex m').2 ∈ fib ω (ofLex m).1 := by
      rw [mem_fib]
      have : (ofLex m).1 = (ofLex m').1 := e
      rw [this]
      exact hm'
    have h3 := Finset.card_le_one.1 (h _) _ h1 _ h2
    exact ofLex.injective (Prod.ext e h3)

variable {N : Type*} [Fintype N] [LinearOrder N]

/-- The operator of a slice as a function of the set of its letters. -/
noncomputable def slOp (e I : Op N) (c : Λ → Op N) (u : Finset Λ) : Op N :=
  if u.card = 0 then e * I * e else if u.card = 1 then e * (∑ l ∈ u, c l) * e else 0

theorem sliceOp_eq (e I : Op N) (c : Λ → Op N) (ω : Finset (Event M Λ)) (τ : Fin M) :
    sliceOp e I c ω τ = slOp e I c (fib ω τ) := rfl

theorem slOp_empty (e I : Op N) (c : Λ → Op N) : slOp e I c ∅ = e * I * e := by simp [slOp]

theorem slOp_singleton (e I : Op N) (c : Λ → Op N) (l : Λ) :
    slOp e I c {l} = e * c l * e := by simp [slOp]

theorem slOp_of_two_le (e I : Op N) (c : Λ → Op N) {u : Finset Λ} (hu : 2 ≤ u.card) :
    slOp e I c u = 0 := by
  unfold slOp
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem finset_cases (u : Finset Λ) : u = ∅ ∨ (∃ l, u = {l}) ∨ 2 ≤ u.card := by
  rcases Nat.lt_or_ge u.card 2 with h | h
  · rcases (by omega : u.card = 0 ∨ u.card = 1) with h | h
    · exact Or.inl (Finset.card_eq_zero.1 h)
    · exact Or.inr (Or.inl (Finset.card_eq_one.1 h))
  · exact Or.inr (Or.inr h)

theorem windowVec_eq (e I : Op N) (c : Λ → Op N) (ω : Finset (Event M Λ)) :
    windowVec e I c M ω = (List.ofFn fun τ => slOp e I c (fib ω τ)).prod := rfl

theorem windowVec_of_not_sep (e I : Op N) (c : Λ → Op N) {ω : Finset (Event M Λ)}
    (hω : ¬Sep ω) : windowVec e I c M ω = 0 := by
  rw [sep_iff] at hω
  push Not at hω
  obtain ⟨τ, hτ⟩ := hω
  rw [windowVec_eq]
  exact List.prod_eq_zero (List.mem_ofFn.2 ⟨τ, slOp_of_two_le _ _ _ hτ⟩)

theorem norm_slOp_le {e I : Op N} {c : Λ → Op N} (hc : ∀ l, ‖c l‖ ≤ 1) {a b : ℝ}
    (he : ‖e‖ ≤ a) (hI : ‖I‖ ≤ b) (hb : 1 ≤ b) (u : Finset Λ) : ‖slOp e I c u‖ ≤ a * b * a := by
  have ha : 0 ≤ a := (norm_nonneg _).trans he
  have hmul : ∀ X : Op N, ‖X‖ ≤ b → ‖e * X * e‖ ≤ a * b * a := fun X hX =>
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul he hX (norm_nonneg _) ha)) he (norm_nonneg _) (by positivity))
  rcases finset_cases u with rfl | ⟨l, rfl⟩ | hu
  · rw [slOp_empty]
    exact hmul I hI
  · rw [slOp_singleton]
    exact hmul _ ((hc l).trans hb)
  · rw [slOp_of_two_le _ _ _ hu, norm_zero]
    positivity

theorem norm_windowVec_le {e I : Op N} {c : Λ → Op N} (hc : ∀ l, ‖c l‖ ≤ 1) {a b : ℝ}
    (he : ‖e‖ ≤ a) (hI : ‖I‖ ≤ b) (hb : 1 ≤ b) (ω : Finset (Event M Λ)) :
    ‖windowVec e I c M ω‖ ≤ (a * b * a) ^ M :=
  norm_ofFn_prod_le _ fun _ => norm_slOp_le hc he hI hb _

theorem norm_windowVec_sub_le {e I e' I' : Op N} {c : Λ → Op N} (hc : ∀ l, ‖c l‖ ≤ 1) {a b : ℝ}
    (ha : 1 ≤ a) (he : ‖e‖ ≤ a) (hI : ‖I‖ ≤ b) (hb : 1 ≤ b) (he' : ‖e'‖ ≤ a) (hI' : ‖I'‖ ≤ b)
    (ω : Finset (Event M Λ)) :
    ‖windowVec e I c M ω - windowVec e' I' c M ω‖ ≤ (a * b * a) ^ M *
      (M * ‖e * I * e - e' * I' * e'‖ + ω.card * ∑ l, ‖e * c l * e - e' * c l * e'‖) := by
  have hB : 1 ≤ a * b * a := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) ha
  refine (norm_ofFn_prod_sub_le _ _ hB (fun _ => norm_slOp_le hc he hI hb _)
    fun _ => norm_slOp_le hc he' hI' hb _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set η := ∑ l, ‖e * c l * e - e' * c l * e'‖ with hη
  have hη0 : 0 ≤ η := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hterm : ∀ τ : Fin M, ‖slOp e I c (fib ω τ) - slOp e' I' c (fib ω τ)‖ ≤
      ‖e * I * e - e' * I' * e'‖ + (fib ω τ).card * η := by
    intro τ
    rcases finset_cases (fib ω τ) with h | ⟨l, h⟩ | h
    · rw [h, slOp_empty, slOp_empty]
      simp
    · rw [h, slOp_singleton, slOp_singleton, Finset.card_singleton, Nat.cast_one, one_mul]
      have := Finset.single_le_sum (f := fun l => ‖e * c l * e - e' * c l * e'‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
      exact this.trans (le_add_of_nonneg_left (norm_nonneg _))
    · rw [slOp_of_two_le _ _ _ h, slOp_of_two_le _ _ _ h, sub_zero, norm_zero]
      positivity
  refine (Finset.sum_le_sum fun τ _ => hterm τ).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, card_eq_sum_fib ω]
  simp

/-! ### Two ways to split the Hamiltonian -/

theorem norm_exp_inv_le (X : Op N) (M : ℕ) :
    ‖NormedSpace.exp ((M : ℂ)⁻¹ • X)‖ ≤ Real.exp ((M : ℝ)⁻¹ * ‖X‖) := by
  refine (norm_exp_le_exp_norm _).trans_eq ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast]

theorem norm_one_add_inv_le (X : Op N) (M : ℕ) :
    ‖1 + (M : ℂ)⁻¹ • X‖ ≤ Real.exp ((M : ℝ)⁻¹ * ‖X‖) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_smul, norm_inv, Complex.norm_natCast, add_comm]
  exact Real.add_one_le_exp _

theorem exp_inv_pow_le (K : ℝ) (hK : 0 ≤ K) (M : ℕ) : Real.exp ((M : ℝ)⁻¹ * K) ^ M ≤ Real.exp K := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using hK
  · have : (M : ℝ) ≠ 0 := by positivity
    rw [mul_inv_cancel_left₀ this]

/-- The slices `exp(X/M) exp(Y/M) (1 + Z/M) exp(X/M) exp(Y/M)`. -/
noncomputable def splitVec (X Y Z : Op N) (c : Λ → Op N) (M : ℕ) (ω : Finset (Event M Λ)) : Op N :=
  windowVec (NormedSpace.exp ((M : ℂ)⁻¹ • X) * NormedSpace.exp ((M : ℂ)⁻¹ • Y))
    (1 + (M : ℂ)⁻¹ • Z) c M ω

theorem norm_split_le (X Y : Op N) (M : ℕ) :
    ‖NormedSpace.exp ((M : ℂ)⁻¹ • X) * NormedSpace.exp ((M : ℂ)⁻¹ • Y)‖ ≤
      Real.exp ((M : ℝ)⁻¹ * (‖X‖ + ‖Y‖)) := by
  refine (norm_mul_le _ _).trans ?_
  rw [mul_add, Real.exp_add]
  exact mul_le_mul (norm_exp_inv_le X M) (norm_exp_inv_le Y M) (norm_nonneg _) (Real.exp_pos _).le

theorem norm_splitVec_le (X Y Z : Op N) {c : Λ → Op N} (hc : ∀ l, ‖c l‖ ≤ 1) (M : ℕ)
    (ω : Finset (Event M Λ)) :
    ‖splitVec X Y Z c M ω‖ ≤ Real.exp (2 * (‖X‖ + ‖Y‖) + ‖Z‖) := by
  refine (norm_windowVec_le hc (norm_split_le X Y M) (norm_one_add_inv_le Z M)
    (Real.one_le_exp (by positivity)) ω).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine le_trans (le_of_eq ?_) (exp_inv_pow_le (2 * (‖X‖ + ‖Y‖) + ‖Z‖) (by positivity) M)
  congr 2
  ring

theorem tendsto_split_diff (X Y Z X' Y' Z' : Op N)
    (h : X + X + (Y + Y) + Z = X' + X' + (Y' + Y') + Z') :
    Tendsto (fun M : ℕ => (M : ℝ) *
      ‖NormedSpace.exp ((M : ℂ)⁻¹ • X) * NormedSpace.exp ((M : ℂ)⁻¹ • Y) * (1 + (M : ℂ)⁻¹ • Z) *
          (NormedSpace.exp ((M : ℂ)⁻¹ • X) * NormedSpace.exp ((M : ℂ)⁻¹ • Y)) -
        NormedSpace.exp ((M : ℂ)⁻¹ • X') * NormedSpace.exp ((M : ℂ)⁻¹ • Y') *
          (1 + (M : ℂ)⁻¹ • Z') *
          (NormedSpace.exp ((M : ℂ)⁻¹ • X') * NormedSpace.exp ((M : ℂ)⁻¹ • Y'))‖)
      atTop (𝓝 0) := by
  set f : Op N → Op N → Op N → ℂ → Op N := fun X Y Z t =>
    NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) * (1 + t • Z) *
      (NormedSpace.exp (t • X) * NormedSpace.exp (t • Y)) with hf
  have hexp : ∀ X : Op N, HasDerivAt (fun t : ℂ => NormedSpace.exp (t • X)) X 0 := fun X => by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℂ) X (0 : ℂ)
  have hlin : ∀ X : Op N, HasDerivAt (fun t : ℂ => 1 + t • X) X 0 := fun X =>
    HasDerivAt.const_add (1 : Op N) (by simpa using (hasDerivAt_id (0 : ℂ)).smul_const X)
  have hd : ∀ X Y Z : Op N, HasDerivAt (f X Y Z) (X + X + (Y + Y) + Z) 0 := fun X Y Z => by
    have h := (((hexp X).mul (hexp Y)).mul (hlin Z)).mul ((hexp X).mul (hexp Y))
    simp only [Pi.mul_apply, zero_smul, NormedSpace.exp_zero, add_zero, mul_one, one_mul] at h
    convert h using 1
    abel
  have hderiv : HasDerivAt (fun t : ℂ => f X Y Z t - f X' Y' Z' t) 0 0 := by
    have := (hd X Y Z).sub (hd X' Y' Z')
    rw [h, sub_self] at this
    exact this
  refine ((hasDerivAt_iff_tendsto.mp hderiv).comp
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ))).congr fun k => ?_
  simp [hf]

theorem tendsto_split_letter (X Y X' Y' c : Op N) :
    Tendsto (fun M : ℕ =>
      ‖NormedSpace.exp ((M : ℂ)⁻¹ • X) * NormedSpace.exp ((M : ℂ)⁻¹ • Y) * c *
          (NormedSpace.exp ((M : ℂ)⁻¹ • X) * NormedSpace.exp ((M : ℂ)⁻¹ • Y)) -
        NormedSpace.exp ((M : ℂ)⁻¹ • X') * NormedSpace.exp ((M : ℂ)⁻¹ • Y') * c *
          (NormedSpace.exp ((M : ℂ)⁻¹ • X') * NormedSpace.exp ((M : ℂ)⁻¹ • Y'))‖)
      atTop (𝓝 0) := by
  have hexp : ∀ X : Op N, Tendsto (fun M : ℕ => NormedSpace.exp ((M : ℂ)⁻¹ • X)) atTop (𝓝 1) :=
    fun X => by
      have h1 : HasDerivAt (fun t : ℂ => NormedSpace.exp (t • X)) X 0 := by
        simpa using hasDerivAt_exp_smul_const (𝕂 := ℂ) X (0 : ℂ)
      have h2 := h1.continuousAt.tendsto.comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ))
      rw [zero_smul, NormedSpace.exp_zero] at h2
      exact h2
  have hall : ∀ X Y : Op N, Tendsto (fun M : ℕ =>
      NormedSpace.exp ((M : ℂ)⁻¹ • X) * NormedSpace.exp ((M : ℂ)⁻¹ • Y) * c *
        (NormedSpace.exp ((M : ℂ)⁻¹ • X) * NormedSpace.exp ((M : ℂ)⁻¹ • Y))) atTop (𝓝 c) :=
    fun X Y => by
      simpa using (((hexp X).mul (hexp Y)).mul_const c).mul ((hexp X).mul (hexp Y))
  simpa using ((hall X Y).sub (hall X' Y')).norm

/-- Two splittings of the same operator give nearly the same vectors on small sets of events. -/
theorem exists_splitVec_sub_le (X Y Z X' Y' Z' : Op N)
    (h : X + X + (Y + Y) + Z = X' + X' + (Y' + Y') + Z') {c : Λ → Op N} (hc : ∀ l, ‖c l‖ ≤ 1)
    (k : ℕ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ (∀ M, 0 ≤ ε M) ∧ ∀ M (ω : Finset (Event M Λ)),
      ω.card ≤ k → ‖splitVec X Y Z c M ω - splitVec X' Y' Z' c M ω‖ ≤ ε M := by
  set a := ‖X‖ + ‖Y‖ + (‖X'‖ + ‖Y'‖) with ha
  set b := ‖Z‖ + ‖Z'‖ with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  refine ⟨fun M => Real.exp (2 * a + b) *
    ((M : ℝ) * ‖NormedSpace.exp ((M : ℂ)⁻¹ • X) * NormedSpace.exp ((M : ℂ)⁻¹ • Y) *
        (1 + (M : ℂ)⁻¹ • Z) *
          (NormedSpace.exp ((M : ℂ)⁻¹ • X) * NormedSpace.exp ((M : ℂ)⁻¹ • Y)) -
        NormedSpace.exp ((M : ℂ)⁻¹ • X') * NormedSpace.exp ((M : ℂ)⁻¹ • Y') *
          (1 + (M : ℂ)⁻¹ • Z') *
          (NormedSpace.exp ((M : ℂ)⁻¹ • X') * NormedSpace.exp ((M : ℂ)⁻¹ • Y'))‖ +
      k * ∑ l, ‖NormedSpace.exp ((M : ℂ)⁻¹ • X) * NormedSpace.exp ((M : ℂ)⁻¹ • Y) * c l *
          (NormedSpace.exp ((M : ℂ)⁻¹ • X) * NormedSpace.exp ((M : ℂ)⁻¹ • Y)) -
        NormedSpace.exp ((M : ℂ)⁻¹ • X') * NormedSpace.exp ((M : ℂ)⁻¹ • Y') * c l *
          (NormedSpace.exp ((M : ℂ)⁻¹ • X') * NormedSpace.exp ((M : ℂ)⁻¹ • Y'))‖),
    ?_, fun M => by positivity, fun M ω hω => ?_⟩
  · have h1 := tendsto_split_diff X Y Z X' Y' Z' h
    have h2 := (tendsto_finsetSum (Finset.univ : Finset Λ)
      fun l _ => tendsto_split_letter X Y X' Y' (c l)).const_mul (k : ℝ)
    simpa using (h1.add h2).const_mul (Real.exp (2 * a + b))
  · have hle : ∀ r r' : ℝ, r ≤ r' →
        Real.exp ((M : ℝ)⁻¹ * r) ≤ Real.exp ((M : ℝ)⁻¹ * r') := fun r r' hr =>
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr (by positivity))
    have hY0 := norm_nonneg X
    have hY1 := norm_nonneg Y
    have hY2 := norm_nonneg X'
    have hY3 := norm_nonneg Y'
    have hY4 := norm_nonneg Z
    have hY5 := norm_nonneg Z'
    refine (norm_windowVec_sub_le hc (a := Real.exp ((M : ℝ)⁻¹ * a)) (b := Real.exp ((M : ℝ)⁻¹ * b))
      (Real.one_le_exp (by positivity)) ((norm_split_le X Y M).trans (hle _ _ (by linarith)))
      ((norm_one_add_inv_le Z M).trans (hle _ _ (by linarith))) (Real.one_le_exp (by positivity))
      ((norm_split_le X' Y' M).trans (hle _ _ (by linarith)))
      ((norm_one_add_inv_le Z' M).trans (hle _ _ (by linarith))) ω).trans ?_
    have hpow : (Real.exp ((M : ℝ)⁻¹ * a) * Real.exp ((M : ℝ)⁻¹ * b) *
        Real.exp ((M : ℝ)⁻¹ * a)) ^ M ≤ Real.exp (2 * a + b) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine le_trans (le_of_eq ?_) (exp_inv_pow_le (2 * a + b) (by positivity) M)
      congr 2
      ring
    have hω' : (ω.card : ℝ) ≤ k := by exact_mod_cast hω
    beta_reduce
    gcongr

end Fib

end MeissnerFlux.Win
