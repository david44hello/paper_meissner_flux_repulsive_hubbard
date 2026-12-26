-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.WindowExact
public import MeissnerFlux.Proofs.WindowStar

/-!
# Reflection positivity of one window

The operator of a window, with the slices adapted to the two halves, is a sum with a contraction
between a vector of the left half and a vector of the right half.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux.Win

open scoped Matrix Matrix.Norms.L2Operator

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]
variable {S : CellData C} {j : Fin d} {a : ZMod L} {τ : Torus d L → ℤˣ} {W : Op (Mode d L C)}

/-! ### The three groups of bonds -/

open scoped Classical in
/-- The bonds inside of the left half. -/
noncomputable def innerBonds (j : Fin d) (a : ZMod L) : List (Bond d L) :=
  (Finset.univ.filter fun b : Bond d L => b.1 ∈ leftHalf j a ∧ bondEnd b ∈ leftHalf j a).toList

open scoped Classical in
/-- The bonds that are cut by the planes. -/
noncomputable def cutBonds (j : Fin d) (a : ZMod L) : List (Bond d L) :=
  (Finset.univ.filter fun b : Bond d L => IsCut j a b).toList

theorem mem_innerBonds {b : Bond d L} :
    b ∈ innerBonds j a ↔ b.1 ∈ leftHalf j a ∧ bondEnd b ∈ leftHalf j a := by simp [innerBonds]

theorem mem_cutBonds {b : Bond d L} : b ∈ cutBonds j a ↔ IsCut j a b := by simp [cutBonds]

theorem nodup_innerBonds : (innerBonds j a : List (Bond d L)).Nodup := Finset.nodup_toList _

theorem nodup_cutBonds : (cutBonds j a : List (Bond d L)).Nodup := Finset.nodup_toList _

theorem commute_srcFactor {M : ℕ} (S : CellData C) (t' s γ : ℝ) (A φ : Bond d L → ℝ)
    (b b' : Bond d L) :
    Commute (srcFactor S t' s γ M A φ b) (srcFactor S t' s γ M A φ b') := by
  have h := fun γ₁ γ₂ x x' => commute_pairSourceAt (M := M) (d := d) (L := L) S s γ₁ γ₂ x x'
  unfold srcFactor
  refine Commute.add_left ((Commute.one_left _).smul_left _) (Commute.smul_left ?_ _)
  refine Commute.add_right ((Commute.one_right _).smul_right _) (Commute.smul_right ?_ _)
  exact ((h _ _ _ _).sub_right (h _ _ _ _)).sub_left ((h _ _ _ _).sub_right (h _ _ _ _))

theorem srcProd_split (hL : Even L) (j : Fin d) (a : ZMod L) (S : CellData C) (t' s γ : ℝ) (M : ℕ)
    (A φ : Bond d L → ℝ) :
    srcProd S t' s γ M A φ = ((cutBonds j a).map (srcFactor S t' s γ M A φ)).prod *
      (((innerBonds j a).map (srcFactor S t' s γ M A φ)).prod *
        (((innerBonds j a).map (reflBond j a)).map (srcFactor S t' s γ M A φ)).prod) := by
  unfold srcProd
  rw [← List.prod_append, ← List.prod_append, ← List.map_append, ← List.map_append]
  have hinj : Function.Injective (reflBond j a : Bond d L → Bond d L) := fun b b' h => by
    rw [← reflBond_reflBond j a b, h, reflBond_reflBond]
  have hr : ∀ b : Bond d L, b ∈ (innerBonds j a).map (reflBond j a) ↔
      b.1 ∉ leftHalf j a ∧ bondEnd b ∉ leftHalf j a := by
    intro b
    rw [List.mem_map]
    constructor
    · rintro ⟨b', hb', rfl⟩
      exact (reflBond_notMem_iff hL j a b').2 (mem_innerBonds.1 hb')
    · intro h
      exact ⟨reflBond j a b, mem_innerBonds.2 ((reflBond_mem_iff hL j a b).2 h),
        reflBond_reflBond j a b⟩
  refine List.Perm.prod_eq' (List.Perm.map _ ?_) ?_
  · rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)]
    · intro b
      rw [List.mem_append, List.mem_append, mem_cutBonds, mem_innerBonds, hr]
      simp only [Finset.mem_toList, Finset.mem_univ, true_iff]
      unfold IsCut
      tauto
    · refine List.nodup_append.2 ⟨nodup_cutBonds, List.nodup_append.2 ⟨nodup_innerBonds,
        nodup_innerBonds.map hinj, ?_⟩, ?_⟩
      · intro b hb b' hb' e
        subst e
        exact ((hr b).1 hb').1 (mem_innerBonds.1 hb).1
      · intro b hb b' hb' e
        subst e
        have h1 := mem_cutBonds.1 hb
        rcases List.mem_append.1 hb' with h2 | h2
        · exact h1.1 (mem_innerBonds.1 h2)
        · exact h1.2 ((hr b).1 h2)
  · refine List.pairwise_map.2 (List.pairwise_of_forall fun b b' => ?_)
    exact commute_srcFactor S t' s γ A φ b b'

/-! ### Graded vectors -/

/-- All values are operators of the modes in `P`, with the parity of the set of events. -/
def GrV {N Λ : Type*} [Fintype N] [LinearOrder N] [Fintype Λ] [LinearOrder Λ] {M : ℕ}
    (P : Set N) (k : ℕ) (v : Finset (Event M Λ) → Op N) : Prop :=
  ∀ ω, v ω ∈ modeAlg P ∧ IsGraded (ω.card + k) (v ω)

section GrV

variable {N Λ : Type*} [Fintype N] [LinearOrder N] [Fintype Λ] [LinearOrder Λ] {M : ℕ}
  {P : Set N}

theorem GrV.ann {k : ℕ} {v : Finset (Event M Λ) → Op N} (hv : GrV P k v) (m : Event M Λ) :
    GrV P (k + 1) (act (MeissnerFlux.ann m) v) := by
  intro ω
  rw [act_ann]
  split_ifs with h
  · exact ⟨zero_mem _, isGraded_zero _⟩
  · refine ⟨Subalgebra.smul_mem _ (hv _).1 _, IsGraded.smul _ ?_⟩
    have := (hv (insert m ω)).2
    rw [Finset.card_insert_of_notMem h] at this
    rwa [show ω.card + (k + 1) = ω.card + 1 + k by ring]

theorem GrV.add {k : ℕ} {v v' : Finset (Event M Λ) → Op N} (hv : GrV P k v) (hv' : GrV P k v') :
    GrV P k (v + v') := fun ω => ⟨add_mem (hv ω).1 (hv' ω).1, (hv ω).2.add (hv' ω).2⟩

theorem GrV.smul {k : ℕ} (z : ℂ) {v : Finset (Event M Λ) → Op N} (hv : GrV P k v) :
    GrV P k (z • v) := fun ω => ⟨Subalgebra.smul_mem _ (hv ω).1 _, (hv ω).2.smul z⟩

theorem GrV.sum {k : ℕ} {ι : Type*} (t : Finset ι) (v : ι → Finset (Event M Λ) → Op N)
    (hv : ∀ i ∈ t, GrV P k (v i)) : GrV P k (∑ i ∈ t, v i) := by
  intro ω
  rw [Finset.sum_apply]
  exact ⟨Subalgebra.sum_mem _ fun i hi => (hv i hi ω).1,
    isGraded_finset_sum _ _ fun i hi => (hv i hi ω).2⟩

theorem GrV.congr {k : ℕ} {v : Finset (Event M Λ) → Op N} (hv : GrV P (k + 2) v) : GrV P k v :=
  fun ω => ⟨(hv ω).1, (hv ω).2.congr (by rw [← add_assoc, pow_add]; norm_num)⟩

theorem grV_windowVec (H : Halves N Λ) {e : Op N} (he : e ∈ modeAlg H.S) (hee : IsEvenOp e) :
    GrV H.S 0 (windowVec e 1 H.cL M) := by
  intro ω
  have h1 : ∀ τ, slOp e 1 H.cL (fib ω τ) = H.sliceL e ∅ (fib ω τ) := fun τ => by
    simp [Halves.sliceL]
  rw [windowVec_eq, add_zero, card_eq_sum_fib]
  refine ⟨ofFn_prod_mem _ fun τ => ?_, isGraded_ofFn_prod _ _ fun τ => ?_⟩
  · rw [h1]
    exact H.sliceL_mem he _ _
  · rw [h1]
    simpa using H.sliceL_graded hee ∅ (fib ω τ)

end GrV

theorem GrV.srcList {M : ℕ} {P : Set (Mode d L C)}
    {v : Finset (Event M (PLetter d L C)) → Op (Mode d L C)} (hv : GrV P 0 v) (S : CellData C)
    (t' s γ : ℝ) (A φ : Bond d L → ℝ) (l : List (Bond d L)) :
    GrV P 0 (act (l.map (srcFactor S t' s γ M A φ)).prod v) := by
  have h1 : ∀ (b : Bool) (x : Torus d L) (w : Finset (Event M (PLetter d L C)) → Op (Mode d L C)),
      GrV P 0 w → GrV P 0 (act (pairSource S s M x b) w) := fun b x w hw => by
    rw [act_pairSource]
    refine GrV.smul _ (GrV.sum _ _ fun τ₁ _ => GrV.sum _ _ fun τ₂ _ =>
      GrV.sum _ _ fun i _ => GrV.sum _ _ fun k _ => GrV.smul _ ?_)
    rw [act_pairEvent]
    exact ((hw.ann _).ann _).congr
  have h2 : ∀ (γ' : ℝ) (x : Torus d L) (w : Finset (Event M (PLetter d L C)) → Op (Mode d L C)),
      GrV P 0 w → GrV P 0 (act (pairSourceAt S s M γ' x) w) := fun γ' x w hw => by
    rw [act_pairSourceAt]
    exact ((h1 _ x w hw).smul _).add ((h1 _ x w hw).smul _)
  induction l with
  | nil => simpa [act_one] using hv
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, act_mul, act_srcFactor]
    exact (ih.smul _).add (((h2 _ _ _ ih).add ((h2 _ _ _ ih).smul _)).smul _)

/-! ### The window -/

/-- Half of a slice for the left half of the lattice. -/
noncomputable def halfE (S : CellData C) (t' h s : ℝ) (j : Fin d) (a : ZMod L) (M : ℕ)
    (A : Bond d L → ℝ) : Op (Mode d L C) :=
  NormedSpace.exp ((M : ℂ)⁻¹ • (((-(s / 2) : ℝ) : ℂ) • halfHam S t' h (leftHalf j a) A))

theorem halfE_mem (S : CellData C) (t' h s : ℝ) (j : Fin d) (a : ZMod L) (M : ℕ)
    (A : Bond d L → ℝ) : halfE S t' h s j a M A ∈ modeAlg (cellModes C (leftHalf j a)) :=
  exp_mem_modeAlg (Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (halfHam_mem S t' h _ A) _) _)

theorem halfE_even (S : CellData C) (t' h s : ℝ) (j : Fin d) (a : ZMod L) (M : ℕ)
    (A : Bond d L → ℝ) : IsEvenOp (halfE S t' h s j a M A) :=
  isEvenOp_exp_smul ((isEvenOp_halfHam S t' h _ A).smul _) _

/-- The vector of the left half without sources. -/
noncomputable def freeL (hW : IsMirrorMap S j a τ W) (hL : Even L) (t' h s : ℝ) (M : ℕ)
    (A : Bond d L → ℝ) : Finset (Event M (PLetter d L C)) → Op (Mode d L C) :=
  windowVec (halfE S t' h s j a M A) 1 (halvesOf hW hL).cL M

/-- The vector of the left half with the sources inside of it. -/
noncomputable def vecL (hW : IsMirrorMap S j a τ W) (hL : Even L) (t' h s γ : ℝ) (M : ℕ)
    (A φ : Bond d L → ℝ) : Finset (Event M (PLetter d L C)) → Op (Mode d L C) :=
  act ((innerBonds j a).map (srcFactor S t' s γ M A φ)).prod (freeL hW hL t' h s M A)

/-- The vector of the whole lattice, with slices that are adapted to the two halves. -/
noncomputable def liftV (hW : IsMirrorMap S j a τ W) (hL : Even L) (t' h s : ℝ) (M : ℕ)
    (A : Bond d L → ℝ) : Finset (Event M (PLetter d L C)) → Op (Mode d L C) :=
  (halvesOf hW hL).lift (hopG j a t' s M A) 1 (freeL hW hL t' h s M A)
    (freeL hW hL t' h s M (foldR j a A))

/-- The operator of a window with adapted slices. -/
noncomputable def winT (hW : IsMirrorMap S j a τ W) (hL : Even L) (t' h s γ : ℝ) (M : ℕ)
    (A φ : Bond d L → ℝ) : Op (Mode d L C) :=
  act (srcProd S t' s γ M A φ) (liftV hW hL t' h s M A) ∅

/-- The contraction on the Fock space over the hops through the planes. -/
noncomputable def winK (S : CellData C) (j : Fin d) (a : ZMod L) (t' s γ : ℝ) (M : ℕ)
    (A φ : Bond d L → ℝ) : Op (Event M (PLetter d L C)) :=
  gamNu C j a M A * ((cutBonds j a).map (cutCb S t' s γ M j a φ)).prod * gamNu C j a M A

theorem winT_eq (hW : IsMirrorMap S j a τ W) (hL : Even L) (hL4 : 4 ≤ L) {t' s : ℝ}
    (ht' : 0 < t') (hs : 0 < s) {M : ℕ} (hM : 0 < M) (h γ : ℝ) (A φ : Bond d L → ℝ) :
    winT hW hL t' h s γ M A φ =
      pairing W (act (winK S j a t' s γ M A φ)
          (act (gamMu C j a t' s M) (vecL hW hL t' h s γ M A φ)))
        (act (gamMu C j a t' s M) (vecL hW hL t' h s γ M (foldR j a A) (foldR j a φ))) := by
  have hfold : ∀ (B : Bond d L → ℝ) (b : Bond d L), b ∈ innerBonds j a →
      foldR j a B b = bondFlip j b.2 * B (reflBond j a b) := by
    intro B b hb
    have hb' := mem_innerBonds.1 hb
    unfold foldR
    rw [ite_eq_right fun h' => h'.1 hb'.1, ite_eq_left hb']
  have hsep : SepSupp (freeL hW hL t' h s M (foldR j a A)) := sepSupp_windowVec _ _ _
  unfold winT liftV
  rw [srcProd_split hL j a, act_mul, act_mul,
    lift_srcList_right hW hL _ t' s γ A φ (foldR j a A) (foldR j a φ) _
      (fun b hb => mem_innerBonds.1 hb) (hfold A) (hfold φ) _ hsep,
    lift_srcList_left hW hL _ t' s γ A φ _ (fun b hb => mem_innerBonds.1 hb),
    lift_cut hW hL hL4 ht' hs hM γ A φ _ (fun b hb => mem_cutBonds.1 hb) nodup_cutBonds _ _
      (hsep.srcList S t' s γ _ _ _)]
  rfl

theorem gam_one {E : Type*} [Fintype E] [LinearOrder E] : gam (fun _ : E => (1 : ℂ)) = 1 := by
  unfold gam
  simp

theorem winK_one (S : CellData C) (t' s γ : ℝ) (M : ℕ) {A φ : Bond d L → ℝ}
    (hA : ∀ b, IsCut j a b → A b = 0) (hφ : ∀ b, IsCut j a b → φ b = 0) :
    winK S j a t' s γ M A φ = 1 := by
  have h1 : gamNu C j a M A = 1 := by
    unfold gamNu hopNu
    simp only [cutPot_zero hA]
    simpa using gam_one
  have h2 : ((cutBonds j a).map (cutCb S t' s γ M j a φ)).prod = 1 := by
    refine List.prod_eq_one fun X hX => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hX
    unfold cutCb cutC
    rw [hφ b (mem_cutBonds.1 hb)]
    simp
  unfold winK
  rw [h1, h2, Matrix.one_mul, Matrix.one_mul]

theorem vecL_congr (hW : IsMirrorMap S j a τ W) (hL : Even L) (t' h s γ : ℝ) (M : ℕ)
    {A φ A' φ' : Bond d L → ℝ} (hA : ∀ b ∈ innerBonds j a, A b = A' b)
    (hφ : ∀ b ∈ innerBonds j a, φ b = φ' b) :
    vecL hW hL t' h s γ M A φ = vecL hW hL t' h s γ M A' φ' := by
  have h1 : freeL hW hL t' h s M A = freeL hW hL t' h s M A' := by
    unfold freeL halfE
    rw [halfHam_congr S t' h (leftHalf j a) fun b h1 h2 => hA b (mem_innerBonds.2 ⟨h1, h2⟩)]
  have h2 : (innerBonds j a).map (srcFactor S t' s γ M A φ) =
      (innerBonds j a).map (srcFactor S t' s γ M A' φ') := by
    refine List.map_congr_left fun b hb => ?_
    unfold srcFactor
    rw [hA b hb, hφ b hb]
  unfold vecL
  rw [h1, h2]

theorem isEvenOp_winK (S : CellData C) (j : Fin d) (a : ZMod L) (t' s γ : ℝ) (M : ℕ)
    (A φ : Bond d L → ℝ) : IsEvenOp (winK S j a t' s γ M A φ) := by
  unfold winK
  refine ((isEvenOp_gam _).mul' (isEvenOp_list_prod _ fun X hX => ?_)).mul' (isEvenOp_gam _)
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hX
  exact isEvenOp_cutC S t' s γ _ _ _

theorem norm_winK_le (S : CellData C) (j : Fin d) (a : ZMod L) {t' s : ℝ} (ht' : 0 < t')
    (hs : 0 < s) {M : ℕ} (hM : 0 < M) (γ : ℝ) (A φ : Bond d L → ℝ) :
    ‖winK S j a t' s γ M A φ‖ ≤ 1 := by
  have h1 : ‖gamNu C j a M A‖ ≤ 1 := norm_gam_le fun m => (norm_hopNu A _).le
  have h2 : ‖((cutBonds j a).map (cutCb S t' s γ M j a φ)).prod‖ ≤ 1 := by
    refine norm_list_prod_le_one _ fun X hX => ?_
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hX
    refine norm_cutC_le S ht' hs hM γ ?_ _ _
    unfold cutOrient
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  unfold winK
  exact (norm_mul_le _ _).trans (mul_le_one₀ ((norm_mul_le _ _).trans
    (mul_le_one₀ h1 (norm_nonneg _) h2)) (norm_nonneg _) h1)

/-- **Reflection positivity of a window.** -/
theorem isKer_winT (hW : IsMirrorMap S j a τ W) (hL : Even L) (hL4 : 4 ≤ L) {t' s : ℝ}
    (ht' : 0 < t') (hs : 0 < s) {M : ℕ} (hM : 0 < M) (h γ : ℝ) (A φ : Bond d L → ℝ) :
    IsKer (cellModes C (leftHalf j a)) W (winT hW hL t' h s γ M A φ)
      (winT hW hL t' h s γ M (foldL j a A) (foldL j a φ))
      (winT hW hL t' h s γ M (foldR j a A) (foldR j a φ)) := by
  have hgr : ∀ B ψ : Bond d L → ℝ, ∀ k : Finset (Event M (PLetter d L C)),
      act (gamMu C j a t' s M) (vecL hW hL t' h s γ M B ψ) k ∈
          modeAlg (cellModes C (leftHalf j a)) ∧
        IsGraded k.card (act (gamMu C j a t' s M) (vecL hW hL t' h s γ M B ψ) k) := by
    intro B ψ k
    have h1 := (GrV.srcList (grV_windowVec (M := M) (halvesOf hW hL) (halfE_mem S t' h s j a M B)
      (halfE_even S t' h s j a M B)) S t' s γ B ψ (innerBonds j a)) k
    unfold gamMu
    rw [act_gam]
    exact ⟨Subalgebra.smul_mem _ h1.1 _, h1.2.smul _⟩
  have hLL : ∀ (B : Bond d L → ℝ) (b : Bond d L), b ∈ innerBonds j a → foldL j a B b = B b :=
    fun B b hb => foldL_left j a B (mem_innerBonds.1 hb).1 (mem_innerBonds.1 hb).2
  have hR : ∀ (B : Bond d L → ℝ) (b : Bond d L), b ∈ innerBonds j a →
      foldR j a B b = bondFlip j b.2 * B (reflBond j a b) := by
    intro B b hb
    have hb' := mem_innerBonds.1 hb
    unfold foldR
    rw [ite_eq_right fun h' => h'.1 hb'.1, ite_eq_left hb']
  have hRL : ∀ (B : Bond d L → ℝ) (b : Bond d L), b ∈ innerBonds j a →
      foldR j a (foldL j a B) b = B b := by
    intro B b hb
    have h3 := (reflBond_notMem_iff hL j a b).2 (mem_innerBonds.1 hb)
    rw [hR _ b hb]
    unfold foldL
    rw [ite_eq_right (fun h4 => h3.1 h4.1), ite_eq_left h3, reflBond_reflBond, reflBond_snd,
      bondFlip_sq]
  have hRR : ∀ (B : Bond d L → ℝ) (b : Bond d L), b ∈ innerBonds j a →
      foldR j a (foldR j a B) b = foldR j a B b := by
    intro B b hb
    have h3 := (reflBond_notMem_iff hL j a b).2 (mem_innerBonds.1 hb)
    rw [hR _ b hb, hR _ b hb, foldR_right j a B h3.1 h3.2]
  refine ⟨Finset (Event M (PLetter d L C)), inferInstance, Finset.card, winK S j a t' s γ M A φ,
    act (gamMu C j a t' s M) (vecL hW hL t' h s γ M A φ),
    act (gamMu C j a t' s M) (vecL hW hL t' h s γ M (foldR j a A) (foldR j a φ)),
    contr_of_norm_le (norm_winK_le S j a ht' hs hM γ A φ),
    fun k k' hne => (isEvenOp_winK S j a t' s γ M A φ).apply hne, hgr A φ, hgr _ _, ?_, ?_, ?_⟩
  · rw [winT_eq hW hL hL4 ht' hs hM]
    rfl
  · rw [winT_eq hW hL hL4 ht' hs hM, winK_one S t' s γ M (fun b hb => foldL_cut j a A hb)
      (fun b hb => foldL_cut j a φ hb), act_one,
      vecL_congr hW hL t' h s γ M (hLL A) (hLL φ), vecL_congr hW hL t' h s γ M (hRL A) (hRL φ)]
    rfl
  · rw [winT_eq hW hL hL4 ht' hs hM, winK_one S t' s γ M (fun b hb => foldR_cut j a A hb)
      (fun b hb => foldR_cut j a φ hb), act_one, vecL_congr hW hL t' h s γ M (hRR A) (hRR φ)]
    rfl

end MeissnerFlux.Win
