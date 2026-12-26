-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.WindowDefs

/-!
# Bounds for the insertions into a window, uniform in the number of slices
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux.Win

open scoped Matrix Matrix.Norms.L2Operator
open Filter Topology

/-! ### Operators on the Fock space over the events act on vectors with values in operators -/

section Act

variable {N : Type*} [Fintype N] [LinearOrder N] {E : Type*} [Fintype E] [LinearOrder E]

/-- An operator on the Fock space over the events acts on the vectors with values in the operators
of the electrons. -/
noncomputable def act (D : Op E) (v : Finset E → Op N) : Finset E → Op N :=
  fun ω => ∑ ω', D ω ω' • v ω'

theorem act_apply (D : Op E) (v : Finset E → Op N) (ω : Finset E) :
    act D v ω = ∑ ω', D ω ω' • v ω' := rfl

theorem act_one (v : Finset E → Op N) : act 1 v = v := by
  funext ω
  simp [act, Matrix.one_apply, ite_smul]

theorem act_mul (D D' : Op E) (v : Finset E → Op N) : act (D * D') v = act D (act D' v) := by
  funext ω
  simp only [act, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem act_add (D D' : Op E) (v : Finset E → Op N) : act (D + D') v = act D v + act D' v := by
  funext ω
  simp [act, add_smul, Finset.sum_add_distrib]

theorem act_sub (D D' : Op E) (v : Finset E → Op N) : act (D - D') v = act D v - act D' v := by
  funext ω
  simp [act, sub_smul, Finset.sum_sub_distrib]

theorem act_smul (z : ℂ) (D : Op E) (v : Finset E → Op N) : act (z • D) v = z • act D v := by
  funext ω
  simp [act, Finset.smul_sum, smul_smul]

theorem act_zero (v : Finset E → Op N) : act (0 : Op E) v = 0 := by
  funext ω
  simp [act]

theorem act_sum {ι : Type*} (s : Finset ι) (D : ι → Op E) (v : Finset E → Op N) :
    act (∑ i ∈ s, D i) v = ∑ i ∈ s, act (D i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, act_add, ih]

theorem act_add_right (D : Op E) (v v' : Finset E → Op N) :
    act D (v + v') = act D v + act D v' := by
  funext ω
  simp [act, smul_add, Finset.sum_add_distrib]

theorem act_sub_right (D : Op E) (v v' : Finset E → Op N) :
    act D (v - v') = act D v - act D v' := by
  funext ω
  simp [act, smul_sub, Finset.sum_sub_distrib]

theorem act_smul_right (z : ℂ) (D : Op E) (v : Finset E → Op N) :
    act D (z • v) = z • act D v := by
  funext ω
  simp only [act, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun ω' _ => smul_comm _ _ _

theorem jwSign_insert_self (m : E) (ω : Finset E) : jwSign m (insert m ω) = jwSign m ω := by
  unfold jwSign
  rw [Finset.filter_insert, ite_eq_right (lt_irrefl m)]

theorem act_ann (m : E) (v : Finset E → Op N) (ω : Finset E) :
    act (ann m) v ω = if m ∈ ω then 0 else jwSign m ω • v (insert m ω) := by
  unfold act
  split_ifs with h
  · refine Finset.sum_eq_zero fun t _ => ?_
    unfold ann
    rw [ite_eq_right, zero_smul]
    rintro ⟨-, rfl⟩
    exact Finset.notMem_erase m t h
  · rw [Finset.sum_eq_single (insert m ω)]
    · unfold ann
      rw [ite_eq_left ⟨Finset.mem_insert_self m ω, (Finset.erase_insert h).symm⟩, jwSign_insert_self]
    · intro t _ ht
      unfold ann
      rw [ite_eq_right, zero_smul]
      rintro ⟨h1, h2⟩
      exact ht (by rw [h2, Finset.insert_erase h1])
    · intro h'
      exact absurd (Finset.mem_univ _) h'

theorem norm_jwSign (m : E) (ω : Finset E) : ‖jwSign m ω‖ = 1 := by
  simp [jwSign]

theorem windowOp_eq_act {Λ : Type*} [Fintype Λ] [LinearOrder Λ] (e I : Op N) (c : Λ → Op N)
    (M : ℕ) (D : Op (Event M Λ)) : windowOp e I c M D = act D (windowVec e I c M) ∅ := rfl

end Act

/-! ### Families of vectors that are small on configurations with at most one event per slice -/

section Small

variable {Λ : Type*} [Fintype Λ] [LinearOrder Λ]

/-- The slice of an event. -/
def evSlice {M : ℕ} (m : Event M Λ) : Fin M := (ofLex m).1

/-- The letter of an event. -/
def evLetter {M : ℕ} (m : Event M Λ) : Λ := (ofLex m).2

/-- No slice has two events. -/
def Sep {M : ℕ} (ω : Finset (Event M Λ)) : Prop :=
  ∀ m ∈ ω, ∀ m' ∈ ω, evSlice m = evSlice m' → m = m'

theorem Sep.insert {M : ℕ} {ω : Finset (Event M Λ)} (hω : Sep ω) {m : Event M Λ}
    (hm : ∀ m' ∈ ω, evSlice m' ≠ evSlice m) : Sep (insert m ω) := by
  intro m₁ h₁ m₂ h₂ h
  rcases Finset.mem_insert.1 h₁ with e₁ | h₁' <;> rcases Finset.mem_insert.1 h₂ with e₂ | h₂'
  · rw [e₁, e₂]
  · exact absurd (by rw [← h, e₁]) (hm _ h₂')
  · exact absurd (by rw [h, e₂]) (hm _ h₁')
  · exact hω _ h₁' _ h₂' h

theorem Sep.mono {M : ℕ} {ω ω' : Finset (Event M Λ)} (hω : Sep ω) (h : ω' ⊆ ω) : Sep ω' :=
  fun _ h₁ _ h₂ e => hω _ (h h₁) _ (h h₂) e

theorem sep_empty {M : ℕ} : Sep (∅ : Finset (Event M Λ)) := by
  intro m hm
  simp at hm

variable {N : Type*} [Fintype N] [LinearOrder N]

/-- The family is bounded on sets of at most `k` events, and it goes to zero uniformly on those of
them which have no two events in one slice. -/
def Small (k : ℕ) (v : ∀ M : ℕ, Finset (Event M Λ) → Op N) : Prop :=
  ∃ (ε : ℕ → ℝ) (K : ℝ), Tendsto ε atTop (𝓝 0) ∧ (∀ M, 0 ≤ ε M) ∧ 0 ≤ K ∧
    ∀ M (ω : Finset (Event M Λ)), ω.card ≤ k → ‖v M ω‖ ≤ ε M + K ∧ (Sep ω → ‖v M ω‖ ≤ ε M)

/-- The family is bounded. -/
def Bdd (v : ∀ M : ℕ, Finset (Event M Λ) → Op N) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ M ω, ‖v M ω‖ ≤ K

theorem Small.mono {k k' : ℕ} (h : k' ≤ k) {v : ∀ M : ℕ, Finset (Event M Λ) → Op N}
    (hv : Small k v) : Small k' v := by
  obtain ⟨ε, K, h1, h2, h3, h4⟩ := hv
  exact ⟨ε, K, h1, h2, h3, fun M ω hω => h4 M ω (hω.trans h)⟩

theorem Small.add {k : ℕ} {v v' : ∀ M : ℕ, Finset (Event M Λ) → Op N}
    (hv : Small k v) (hv' : Small k v') : Small k (fun M => v M + v' M) := by
  obtain ⟨ε, K, h1, h2, h3, h4⟩ := hv
  obtain ⟨ε', K', h1', h2', h3', h4'⟩ := hv'
  refine ⟨fun M => ε M + ε' M, K + K', by simpa using h1.add h1',
    fun M => add_nonneg (h2 M) (h2' M), add_nonneg h3 h3', fun M ω hω => ⟨?_, fun hs => ?_⟩⟩
  · refine (norm_add_le _ _).trans ?_
    linarith [(h4 M ω hω).1, (h4' M ω hω).1]
  · refine (norm_add_le _ _).trans ?_
    linarith [(h4 M ω hω).2 hs, (h4' M ω hω).2 hs]

theorem Small.smul {k : ℕ} (z : ℂ) {v : ∀ M : ℕ, Finset (Event M Λ) → Op N}
    (hv : Small k v) : Small k (fun M => z • v M) := by
  obtain ⟨ε, K, h1, h2, h3, h4⟩ := hv
  refine ⟨fun M => ‖z‖ * ε M, ‖z‖ * K, by simpa using h1.const_mul ‖z‖,
    fun M => mul_nonneg (norm_nonneg _) (h2 M), mul_nonneg (norm_nonneg _) h3,
    fun M ω hω => ⟨?_, fun hs => ?_⟩⟩
  · change ‖z • v M ω‖ ≤ ‖z‖ * ε M + ‖z‖ * K
    rw [norm_smul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h4 M ω hω).1 (norm_nonneg _)
  · change ‖z • v M ω‖ ≤ ‖z‖ * ε M
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((h4 M ω hω).2 hs) (norm_nonneg _)

theorem Bdd.add {v v' : ∀ M : ℕ, Finset (Event M Λ) → Op N}
    (hv : Bdd v) (hv' : Bdd v') : Bdd (fun M => v M + v' M) := by
  obtain ⟨K, h1, h2⟩ := hv
  obtain ⟨K', h1', h2'⟩ := hv'
  exact ⟨K + K', add_nonneg h1 h1', fun M ω =>
    (norm_add_le _ _).trans (add_le_add (h2 M ω) (h2' M ω))⟩

theorem Bdd.smul (z : ℂ) {v : ∀ M : ℕ, Finset (Event M Λ) → Op N}
    (hv : Bdd v) : Bdd (fun M => z • v M) := by
  obtain ⟨K, h1, h2⟩ := hv
  refine ⟨‖z‖ * K, mul_nonneg (norm_nonneg _) h1, fun M ω => ?_⟩
  change ‖z • v M ω‖ ≤ ‖z‖ * K
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h2 M ω) (norm_nonneg _)

theorem norm_act_ann_le {E : Type*} [Fintype E] [LinearOrder E] (m : E) (v : Finset E → Op N)
    (ω : Finset E) : ‖act (ann m) v ω‖ ≤ ‖v (insert m ω)‖ := by
  rw [act_ann]
  split_ifs
  · simp
  · rw [norm_smul, norm_jwSign, one_mul]

end Small

/-! ### The pair fields -/

section Pair

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] {N : Type*} [Fintype N]
  [LinearOrder N]

theorem fSum_nonneg (S : CellData C) : 0 ≤ fSum S :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The two events of `pairEvent`. -/
noncomputable def pairUp {M : ℕ} (x : Torus d L) (i : C) (b : Bool) (τ : Fin M) :
    Event M (PLetter d L C) := toLex (τ, toLex ((⟨x, i, Spin.up⟩ : Mode d L C), b))

/-- The two events of `pairEvent`. -/
noncomputable def pairDown {M : ℕ} (x : Torus d L) (i : C) (b : Bool) (τ : Fin M) :
    Event M (PLetter d L C) := toLex (τ, toLex ((⟨x, i, Spin.down⟩ : Mode d L C), b))

theorem act_pairEvent {M : ℕ} (x : Torus d L) (i j : C) (b : Bool) (τ₁ τ₂ : Fin M)
    (v : Finset (Event M (PLetter d L C)) → Op N) :
    act (pairEvent x i j b τ₁ τ₂) v = act (ann (pairDown x j b τ₂)) (act (ann (pairUp x i b τ₁)) v)
    := act_mul _ _ _

theorem act_pairSource (S : CellData C) (s : ℝ) (M : ℕ) (x : Torus d L) (b : Bool)
    (v : Finset (Event M (PLetter d L C)) → Op N) :
    act (pairSource S s M x b) v =
      ((((s / M) ^ 2 * (eps x : ℤ) * (if b then -1 else 1) : ℝ)) : ℂ) •
        ∑ τ₁ : Fin M, ∑ τ₂ : Fin M, ∑ i : C, ∑ j : C, (S.f i j : ℂ) •
          act (pairEvent x i j b τ₁ τ₂) v := by
  unfold pairSource
  simp only [act_smul, act_sum]

theorem norm_act_pairSource_le (S : CellData C) (s : ℝ) (M : ℕ) (x : Torus d L) (b : Bool)
    (v : Finset (Event M (PLetter d L C)) → Op N) (ω : Finset (Event M (PLetter d L C)))
    (g : Fin M → Fin M → ℝ)
    (hg : ∀ τ₁ τ₂ i j, ‖act (pairEvent x i j b τ₁ τ₂) v ω‖ ≤ g τ₁ τ₂) :
    ‖act (pairSource S s M x b) v ω‖ ≤ (s / M) ^ 2 * fSum S * ∑ τ₁, ∑ τ₂, g τ₁ τ₂ := by
  rw [act_pairSource, Pi.smul_apply, norm_smul]
  have h1 : ‖((((s / M) ^ 2 * (eps x : ℤ) * (if b then -1 else 1) : ℝ)) : ℂ)‖ = (s / M) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    rcases Int.units_eq_one_or (eps x) with h | h <;> cases b <;> simp [h]
  rw [h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp only [Finset.sum_apply]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ₁ _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ₂ _ => ?_)
  unfold fSum
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hg τ₁ τ₂ i j) (abs_nonneg _)

theorem sq_div_mul_le (s : ℝ) (M : ℕ) : (s / M) ^ 2 * ((M : ℝ) * M) ≤ s ^ 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using sq_nonneg s
  · have : (M : ℝ) ≠ 0 := by positivity
    apply le_of_eq
    field_simp

theorem Bdd.pairSource (S : CellData C) (s : ℝ) (x : Torus d L) (b : Bool)
    {v : ∀ M : ℕ, Finset (Event M (PLetter d L C)) → Op N} (hv : Bdd v) :
    Bdd (fun M => act (pairSource S s M x b) (v M)) := by
  obtain ⟨K, h1, h2⟩ := hv
  refine ⟨s ^ 2 * (fSum S * K), mul_nonneg (sq_nonneg _) (mul_nonneg (fSum_nonneg S) h1),
    fun M ω => ?_⟩
  refine (norm_act_pairSource_le S s M x b (v M) ω (fun _ _ => K) fun τ₁ τ₂ i j => ?_).trans ?_
  · rw [act_pairEvent]
    exact (norm_act_ann_le _ _ _).trans ((norm_act_ann_le _ _ _).trans (h2 M _))
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (s / M) ^ 2 * fSum S * (M * (M * K)) = (s / M) ^ 2 * (M * M) * (fSum S * K) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (sq_div_mul_le s M) (mul_nonneg (fSum_nonneg S) h1)

theorem Small.pairSource (S : CellData C) (s : ℝ) (x : Torus d L) (b : Bool) {k : ℕ}
    {v : ∀ M : ℕ, Finset (Event M (PLetter d L C)) → Op N} (hv : Small (k + 2) v) :
    Small k (fun M => act (pairSource S s M x b) (v M)) := by
  classical
  obtain ⟨ε, K, h1, h2, h3, h4⟩ := hv
  have hf := fSum_nonneg S
  refine ⟨fun M => s ^ 2 * (fSum S * (ε M + K * (1 + 2 * k) * (M : ℝ)⁻¹)), s ^ 2 * (fSum S * K),
    ?_, fun M => ?_, by positivity, fun M ω hω => ⟨?_, fun hs => ?_⟩⟩
  · have := ((h1.add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul
      (K * (1 + 2 * k)))).const_mul (fSum S)).const_mul (s ^ 2)
    simpa using this
  · have := h2 M
    positivity
  · refine (norm_act_pairSource_le S s M x b (v M) ω (fun _ _ => ε M + K)
      fun τ₁ τ₂ i j => ?_).trans ?_
    · rw [act_pairEvent]
      refine (norm_act_ann_le _ _ _).trans ((norm_act_ann_le _ _ _).trans (h4 M _ ?_).1)
      refine (Finset.card_insert_le _ _).trans ?_
      have := Finset.card_insert_le (pairDown x j b τ₂) ω
      omega
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h5 : 0 ≤ K * (1 + 2 * k) * (M : ℝ)⁻¹ := by positivity
      have h6 := h2 M
      calc (s / M) ^ 2 * fSum S * (M * (M * (ε M + K)))
          = (s / M) ^ 2 * (M * M) * (fSum S * (ε M + K)) := by ring
        _ ≤ s ^ 2 * (fSum S * (ε M + K)) :=
          mul_le_mul_of_nonneg_right (sq_div_mul_le s M) (by positivity)
        _ ≤ s ^ 2 * (fSum S * (ε M + K * (1 + 2 * k) * (M : ℝ)⁻¹ + K)) := by gcongr; linarith
        _ = _ := by ring
  · set T : Finset (Fin M) := ω.image evSlice with hT
    have hTk : (T.card : ℝ) ≤ k := by exact_mod_cast Finset.card_image_le.trans hω
    refine (norm_act_pairSource_le S s M x b (v M) ω (fun τ₁ τ₂ => ε M + K *
      ((if τ₁ = τ₂ then 1 else 0) + (if τ₁ ∈ T then 1 else 0) + (if τ₂ ∈ T then 1 else 0)))
      fun τ₁ τ₂ i j => ?_).trans ?_
    · rw [act_pairEvent]
      refine (norm_act_ann_le _ _ _).trans ((norm_act_ann_le _ _ _).trans ?_)
      have hc : (insert (pairUp x i b τ₁) (insert (pairDown x j b τ₂) ω)).card ≤ k + 2 := by
        refine (Finset.card_insert_le _ _).trans ?_
        have := Finset.card_insert_le (pairDown x j b τ₂) ω
        omega
      by_cases hgood : τ₁ ≠ τ₂ ∧ τ₁ ∉ T ∧ τ₂ ∉ T
      · obtain ⟨g1, g2, g3⟩ := hgood
        rw [ite_eq_right g1, ite_eq_right g2, ite_eq_right g3]
        simp only [add_zero, mul_zero]
        refine (h4 M _ hc).2 ((hs.insert fun m' hm' e => ?_).insert fun m' hm' e => ?_)
        · exact g3 (Finset.mem_image.2 ⟨m', hm', e⟩)
        · rcases Finset.mem_insert.1 hm' with rfl | hm'
          · exact g1 e.symm
          · exact g2 (Finset.mem_image.2 ⟨m', hm', e⟩)
      · refine (h4 M _ hc).1.trans ?_
        have : (1 : ℝ) ≤ (if τ₁ = τ₂ then 1 else 0) + (if τ₁ ∈ T then 1 else 0) +
            (if τ₂ ∈ T then 1 else 0) := by
          by_cases g1 : τ₁ = τ₂
          · rw [ite_eq_left g1]
            split_ifs <;> norm_num
          · by_cases g2 : τ₁ ∈ T
            · rw [ite_eq_left g2]
              split_ifs <;> norm_num
            · have g3 : τ₂ ∈ T := by
                by_contra g3
                exact hgood ⟨g1, g2, g3⟩
              rw [ite_eq_left g3]
              split_ifs <;> norm_num
        nlinarith
    · have hsum : ∑ τ₁ : Fin M, ∑ τ₂ : Fin M, (ε M + K *
          ((if τ₁ = τ₂ then 1 else 0) + (if τ₁ ∈ T then 1 else 0) + (if τ₂ ∈ T then 1 else 0))) =
          M * (M * ε M) + K * (M + 2 * (M * T.card)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          Finset.sum_ite_mem, Finset.univ_inter, mul_one]
        ring
      rw [hsum]
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · have := h2 0
        simp only [Nat.cast_zero, div_zero]
        norm_num
        positivity
      · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
        have e1 : (s / M) ^ 2 * fSum S * (M * (M * ε M) + K * (M + 2 * (M * T.card))) =
            s ^ 2 * (fSum S * (ε M + K * (1 + 2 * T.card) * (M : ℝ)⁻¹)) := by
          field_simp
        rw [e1]
        beta_reduce
        gcongr

/-! ### The factors of the bonds -/

theorem act_pairSourceAt (S : CellData C) (s : ℝ) (M : ℕ) (γ : ℝ) (x : Torus d L)
    (v : Finset (Event M (PLetter d L C)) → Op N) :
    act (pairSourceAt S s M γ x) v =
      Complex.exp (Complex.I * γ) • act (pairSource S s M x false) v +
        Complex.exp (-(Complex.I * γ)) • act (pairSource S s M x true) v := by
  unfold pairSourceAt
  rw [act_add, act_smul, act_smul]

theorem act_srcFactor (S : CellData C) (t' s γ : ℝ) (M : ℕ) (A φ : Bond d L → ℝ) (b : Bond d L)
    (v : Finset (Event M (PLetter d L C)) → Op N) :
    act (srcFactor S t' s γ M A φ b) v = (Real.cos (φ b) : ℂ) • v +
      ((Real.sin (φ b) / srcB S t' s : ℝ) : ℂ) • (act (pairSourceAt S s M (γ - A b) b.1) v +
        (-1 : ℂ) • act (pairSourceAt S s M (γ + A b) (bondEnd b)) v) := by
  unfold srcFactor
  rw [act_add, act_smul, act_smul, act_sub, act_one, neg_one_smul, ← sub_eq_add_neg]

theorem Bdd.srcFactor (S : CellData C) (t' s γ : ℝ) (A φ : Bond d L → ℝ) (b : Bond d L)
    {v : ∀ M : ℕ, Finset (Event M (PLetter d L C)) → Op N} (hv : Bdd v) :
    Bdd (fun M => act (srcFactor S t' s γ M A φ b) (v M)) := by
  simp only [act_srcFactor, act_pairSourceAt]
  exact (hv.smul _).add ((((hv.pairSource S s _ _).smul _).add
    ((hv.pairSource S s _ _).smul _)).add ((((hv.pairSource S s _ _).smul _).add
      ((hv.pairSource S s _ _).smul _)).smul _) |>.smul _)

theorem Small.srcFactor (S : CellData C) (t' s γ : ℝ) (A φ : Bond d L → ℝ) (b : Bond d L) {k : ℕ}
    {v : ∀ M : ℕ, Finset (Event M (PLetter d L C)) → Op N} (hv : Small (k + 2) v) :
    Small k (fun M => act (srcFactor S t' s γ M A φ b) (v M)) := by
  simp only [act_srcFactor, act_pairSourceAt]
  exact ((hv.mono (by omega)).smul _).add ((((hv.pairSource S s _ _).smul _).add
    ((hv.pairSource S s _ _).smul _)).add ((((hv.pairSource S s _ _).smul _).add
      ((hv.pairSource S s _ _).smul _)).smul _) |>.smul _)

theorem Bdd.srcList (S : CellData C) (t' s γ : ℝ) (A φ : Bond d L → ℝ) (l : List (Bond d L))
    {v : ∀ M : ℕ, Finset (Event M (PLetter d L C)) → Op N} (hv : Bdd v) :
    Bdd (fun M => act (l.map (MeissnerFlux.srcFactor S t' s γ M A φ)).prod (v M)) := by
  induction l with
  | nil => simpa [act_one] using hv
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, act_mul]
    exact ih.srcFactor S t' s γ A φ b

theorem Small.srcList (S : CellData C) (t' s γ : ℝ) (A φ : Bond d L → ℝ) (l : List (Bond d L))
    (k : ℕ) {v : ∀ M : ℕ, Finset (Event M (PLetter d L C)) → Op N}
    (hv : Small (k + 2 * l.length) v) :
    Small k (fun M => act (l.map (MeissnerFlux.srcFactor S t' s γ M A φ)).prod (v M)) := by
  induction l generalizing k with
  | nil => simpa [act_one] using hv
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, act_mul]
    refine Small.srcFactor S t' s γ A φ b (ih (k + 2) (hv.mono ?_))
    simp only [List.length_cons]
    omega

end Pair

end MeissnerFlux.Win
