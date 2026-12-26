-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.DefsLoops
public import MeissnerFlux.Proofs.ModeAlg
public import MeissnerFlux.Proofs.LoopsExp

/-!
# Operators of single cells: which matrix elements are not zero, and the energy of an odd cell
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

/-! ### Matrix elements of creation and annihilation operators -/

section Entries

variable {M : Type*} [Fintype M] [LinearOrder M]

omit [Fintype M] in
theorem ann_ne {m : M} {s t : Finset M} (h : ann m s t ≠ 0) : m ∈ t ∧ s = t.erase m := by
  by_contra h1
  exact h (ite_eq_right h1)

omit [Fintype M] in
theorem cre_ne {m : M} {s t : Finset M} (h : cre m s t ≠ 0) : m ∈ s ∧ t = s.erase m := by
  refine ann_ne (m := m) fun h1 => h ?_
  rw [cre, Matrix.conjTranspose_apply, h1, star_zero]

theorem mul_apply_ne {X Y : Op M} {s t : Finset M} (h : (X * Y) s t ≠ 0) :
    ∃ u, X s u ≠ 0 ∧ Y u t ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, left_ne_zero_of_mul hu, right_ne_zero_of_mul hu⟩

theorem cre_mul_ann_ne {m m' : M} {s t : Finset M} (h : (cre m * ann m') s t ≠ 0) :
    m ∈ s ∧ m' ∈ t ∧ s.erase m = t.erase m' := by
  obtain ⟨u, h1, h2⟩ := mul_apply_ne h
  obtain ⟨h3, h4⟩ := cre_ne h1
  obtain ⟨h5, h6⟩ := ann_ne h2
  exact ⟨h3, h5, h4.symm.trans h6⟩

/-- The number operator of a mode. -/
theorem cre_mul_ann_self (m : M) :
    cre m * ann m = Matrix.diagonal fun s : Finset M => if m ∈ s then (1 : ℂ) else 0 := by
  ext s t
  by_cases hst : s = t
  · subst hst
    rw [Matrix.diagonal_apply_eq]
    by_cases hm : m ∈ s
    · rw [ite_eq_left hm, Matrix.mul_apply, Finset.sum_eq_single (s.erase m)]
      · have h1 : ann m (s.erase m) s = jwSign m s := ite_eq_left ⟨hm, rfl⟩
        rw [cre, Matrix.conjTranspose_apply, h1, jwSign, star_pow, ← mul_pow]
        norm_num
      · intro u _ hu
        by_contra h1
        exact hu (ann_ne (right_ne_zero_of_mul h1)).2
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hm]
      by_contra h1
      exact hm (cre_mul_ann_ne h1).1
  · rw [Matrix.diagonal_apply_ne _ hst]
    by_contra h1
    obtain ⟨h2, h3, h4⟩ := cre_mul_ann_ne h1
    exact hst (by rw [← Finset.insert_erase h2, h4, Finset.insert_erase h3])

theorem ann_mem_modeAlg {S : Set M} {m : M} (hm : m ∈ S) : ann m ∈ modeAlg S :=
  Algebra.subset_adjoin ⟨m, hm, Or.inl rfl⟩

theorem cre_mem_modeAlg {S : Set M} {m : M} (hm : m ∈ S) : cre m ∈ modeAlg S :=
  Algebra.subset_adjoin ⟨m, hm, Or.inr rfl⟩

theorem modeAlg_mono {S S' : Set M} (h : S ⊆ S') : modeAlg S ≤ modeAlg S' :=
  Algebra.adjoin_mono fun _ ⟨m, hm, hY⟩ => ⟨m, h hm, hY⟩

theorem conjTranspose_mem_modeAlg {S : Set M} {X : Op M} (hX : X ∈ modeAlg S) :
    Xᴴ ∈ modeAlg S := by
  unfold modeAlg at hX
  induction hX using Algebra.adjoin_induction with
  | mem X h =>
    obtain ⟨m, hm, rfl | rfl⟩ := h
    · exact cre_mem_modeAlg hm
    · rw [cre, Matrix.conjTranspose_conjTranspose]
      exact ann_mem_modeAlg hm
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _
  | add X Y _ _ hX hY => rw [Matrix.conjTranspose_add]; exact Subalgebra.add_mem _ hX hY
  | mul X Y _ _ hX hY => rw [Matrix.conjTranspose_mul]; exact Subalgebra.mul_mem _ hY hX

theorem exp_mem_modeAlg {S : Set M} {X : Op M} (hX : X ∈ modeAlg S) :
    NormedSpace.exp X ∈ modeAlg S :=
  NormedSpace.exp_mem (R := ℂ) (s := modeAlg S)
    (Subalgebra.toSubmodule (modeAlg S)).isClosed_of_finiteDimensional hX

/-- Products of functions of the occupation numbers. -/
theorem diagonal_prod_mem {S : Set M} (a : ℂ) (F : Finset M) (hF : ∀ m ∈ F, m ∈ S) :
    (Matrix.diagonal fun s : Finset M => ∏ m ∈ F, if m ∈ s then a else 1) ∈ modeAlg S := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Matrix.diagonal_one]
    exact Subalgebra.one_mem _
  | insert m F hm ih =>
    have h1 : (Matrix.diagonal fun s : Finset M => ∏ m ∈ insert m F, if m ∈ s then a else 1) =
        (1 + (a - 1) • (cre m * ann m)) *
          Matrix.diagonal fun s : Finset M => ∏ m ∈ F, if m ∈ s then a else 1 := by
      rw [cre_mul_ann_self, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add,
        Matrix.diagonal_mul_diagonal]
      congr 1
      funext s
      rw [Finset.prod_insert hm]
      congr 1
      by_cases h : m ∈ s <;> simp [h]
    rw [h1]
    have hmS := hF m (Finset.mem_insert_self m F)
    exact Subalgebra.mul_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _)
      (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (cre_mem_modeAlg hmS) (ann_mem_modeAlg hmS)) _))
      (ih fun m' hm' => hF m' (Finset.mem_insert_of_mem hm'))

theorem isEvenOp_of_card {X : Op M} (h : ∀ s t, X s t ≠ 0 → s.card = t.card) : IsEvenOp X := by
  rw [IsEvenOp, parity]
  ext s t
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hst : X s t = 0
  · simp [hst]
  · rw [h s t hst, mul_comm, ← mul_assoc, ← mul_pow]
    norm_num

theorem isEvenOp_diagonal (f : Finset M → ℂ) : IsEvenOp (Matrix.diagonal f) :=
  isEvenOp_of_card fun s t h => by
    by_contra h1
    exact h (Matrix.diagonal_apply_ne _ fun h2 => h1 (by rw [h2]))

theorem isEvenOp_exp {X : Op M} (hX : IsEvenOp X) (a : ℂ) :
    IsEvenOp (NormedSpace.exp (a • X)) := by
  have hcomm : Commute (parity M) X := by
    have h : parity M * X = X * parity M := by
      have h' := congrArg (· * parity M) hX
      simpa only [Matrix.mul_assoc, parity_mul_parity, Matrix.mul_one] using h'
    exact h
  have h : parity M * NormedSpace.exp (a • X) = NormedSpace.exp (a • X) * parity M :=
    (hcomm.smul_right a).exp_right
  rw [IsEvenOp, h, Matrix.mul_assoc, parity_mul_parity, Matrix.mul_one]

end Entries

/-! ### The energy of an odd cell -/

namespace LoopSystem

variable {d L : ℕ} [NeZero d] [NeZero L] {ι : Type} [Fintype ι]

/-- The set of the cells with an odd number of electrons. -/
def oddCells (s : Finset (LMode d L ι)) : Finset (Torus d L) :=
  Finset.univ.filter fun x => Odd (s.filter fun m => m.cell = x).card

theorem mem_oddCells {s : Finset (LMode d L ι)} {x : Torus d L} :
    x ∈ oddCells s ↔ Odd (s.filter fun m => m.cell = x).card := by
  simp [oddCells]

theorem cellAlg_eq (x : Torus d L) :
    cellAlg x = modeAlg {m : LMode d L ι | m.cell = x} := by
  unfold cellAlg modeAlg
  congr 1
  ext Y
  constructor
  · rintro ⟨i, h⟩
    exact ⟨⟨x, i⟩, rfl, h⟩
  · rintro ⟨⟨y, i⟩, hy, h⟩
    obtain rfl : y = x := hy
    exact ⟨i, h⟩

theorem erase_filter_ne {x : Torus d L} {m : LMode d L ι} (hm : m.cell = x)
    (s : Finset (LMode d L ι)) :
    (s.erase m).filter (fun m => m.cell ≠ x) = s.filter fun m => m.cell ≠ x := by
  ext m'
  simp only [Finset.mem_filter, Finset.mem_erase]
  refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨?_, h.1⟩, h.2⟩⟩
  rintro rfl
  exact h.2 hm

/-- An operator of the cell `x` changes nothing in the other cells. -/
theorem cellAlg_ne {x : Torus d L} {X : Op (LMode d L ι)}
    (hX : X ∈ modeAlg {m : LMode d L ι | m.cell = x}) :
    ∀ s t, X s t ≠ 0 → (s.filter fun m => m.cell ≠ x) = t.filter fun m => m.cell ≠ x := by
  unfold modeAlg at hX
  induction hX using Algebra.adjoin_induction with
  | mem X h =>
    obtain ⟨m, hm, rfl | rfl⟩ := h
    · intro s t h
      rw [(ann_ne h).2, erase_filter_ne hm]
    · intro s t h
      rw [(cre_ne h).2, erase_filter_ne hm]
  | algebraMap r =>
    intro s t h
    have h1 : s = t := by
      by_contra h1
      exact h (by rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_ne h1,
        smul_zero])
    rw [h1]
  | add X Y _ _ hX hY =>
    intro s t h
    by_cases h1 : X s t = 0
    · exact hY s t fun h2 => h (by rw [Matrix.add_apply, h1, h2, add_zero])
    · exact hX s t h1
  | mul X Y _ _ hX hY =>
    intro s t h
    obtain ⟨u, h1, h2⟩ := mul_apply_ne h
    exact (hX s u h1).trans (hY u t h2)

theorem cellNumber_eq (x : Torus d L) : cellNumber x =
    Matrix.diagonal fun s : Finset (LMode d L ι) => ((s.filter fun m => m.cell = x).card : ℂ) := by
  unfold cellNumber
  simp only [cre_mul_ann_self]
  ext s t
  rw [Matrix.sum_apply]
  by_cases hst : s = t
  · subst hst
    simp only [Matrix.diagonal_apply_eq, Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun i _ => ⟨x, i⟩) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).2, rfl⟩
    · intro i _ i' _ h
      exact congrArg LMode.mode h
    · rintro ⟨y, i⟩ h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      obtain rfl : y = x := h2
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩
  · simp [Matrix.diagonal_apply_ne _ hst]

variable (S : LoopSystem d L ι)

theorem h_mem' (x : Torus d L) : S.h x ∈ modeAlg {m : LMode d L ι | m.cell = x} :=
  cellAlg_eq (ι := ι) x ▸ S.h_mem x

theorem h_ne {x : Torus d L} {s t : Finset (LMode d L ι)} (h : S.h x s t ≠ 0) :
    ((s.filter fun m => m.cell ≠ x) = t.filter fun m => m.cell ≠ x) ∧
      (s.filter fun m => m.cell = x).card = (t.filter fun m => m.cell = x).card := by
  refine ⟨cellAlg_ne (S.h_mem' x) s t h, ?_⟩
  have h1 := congrFun (congrFun (S.h_number x) s) t
  rw [cellNumber_eq, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at h1
  exact_mod_cast (mul_right_cancel₀ h h1).symm

theorem h_card {x : Torus d L} {s t : Finset (LMode d L ι)} (h : S.h x s t ≠ 0) :
    s.card = t.card := by
  obtain ⟨h1, h2⟩ := S.h_ne h
  rw [← Finset.card_filter_add_card_filter_not (s := s) (fun m => m.cell = x), h2, h1,
    Finset.card_filter_add_card_filter_not]

theorem h_oddCells {x : Torus d L} {s t : Finset (LMode d L ι)} (h : S.h x s t ≠ 0) :
    oddCells s = oddCells t := by
  obtain ⟨h1, h2⟩ := S.h_ne h
  ext y
  rw [mem_oddCells, mem_oddCells]
  by_cases hy : y = x
  · rw [hy, h2]
  · have h3 : ∀ s : Finset (LMode d L ι), (s.filter fun m => m.cell = y) =
        (s.filter fun m => m.cell ≠ x).filter fun m => m.cell = y := fun s => by
      rw [Finset.filter_filter]
      refine Finset.filter_congr fun m _ => ⟨fun h => ⟨by rw [h]; exact hy, h⟩, fun h => h.2⟩
    rw [h3 s, h3 t, h1]

theorem h_isEvenOp (x : Torus d L) : IsEvenOp (S.h x) := isEvenOp_of_card fun _ _ h => S.h_card h

/-- The projection onto the states with an odd cell `x`. -/
noncomputable def oddP (x : Torus d L) : Op (LMode d L ι) :=
  Matrix.diagonal fun s => if x ∈ oddCells s then 1 else 0

theorem oddProj_eq (x : Torus d L) : (oddProj x : Op (LMode d L ι)) = oddP x := by
  unfold oddProj oddP
  congr 1
  funext s
  simp only [mem_oddCells]

theorem oddP_mem (x : Torus d L) : (oddP x : Op (LMode d L ι)) ∈
    modeAlg {m : LMode d L ι | m.cell = x} := by
  classical
  have h1 := diagonal_prod_mem (S := {m : LMode d L ι | m.cell = x}) (-1)
    (Finset.univ.filter fun m => m.cell = x) (fun m hm => (Finset.mem_filter.1 hm).2)
  have h2 : (oddP x : Op (LMode d L ι)) = (1 / 2 : ℂ) • (1 - Matrix.diagonal
      fun s : Finset (LMode d L ι) => ∏ m ∈ Finset.univ.filter fun m : LMode d L ι => m.cell = x,
        if m ∈ s then (-1 : ℂ) else 1) := by
    rw [oddP, ← Matrix.diagonal_one, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
    congr 1
    funext s
    have h3 : (Finset.univ.filter fun m : LMode d L ι => m.cell = x).filter (· ∈ s) =
        s.filter fun m => m.cell = x := by
      ext m
      simp [and_comm]
    rw [Pi.smul_apply, ← Finset.prod_filter, h3, Finset.prod_const]
    simp only [mem_oddCells]
    split_ifs with h4
    · rw [h4.neg_one_pow]; norm_num
    · rw [(Nat.not_odd_iff_even.1 h4).neg_one_pow]; norm_num
  rw [h2]
  exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.one_mem _) h1) _

theorem oddP_mul_oddP (x : Torus d L) :
    (oddP x : Op (LMode d L ι)) * oddP x = oddP x := by
  rw [oddP, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  split_ifs <;> simp

theorem oddP_posSemidef (x : Torus d L) : (oddP x : Op (LMode d L ι)).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun s => ?_
  dsimp only [Pi.zero_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem oddP_commute_h (x y : Torus d L) : Commute (oddP y) (S.h x) := by
  change oddP y * S.h x = S.h x * oddP y
  ext s t
  rw [oddP, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : S.h x s t = 0
  · simp [h]
  · rw [S.h_oddCells h, mul_comm]

theorem trace_oddP_le (x : Torus d L) :
    (oddP x : Op (LMode d L ι)).trace.re ≤ 2 ^ Fintype.card (LMode d L ι) := by
  rw [oddP, Matrix.trace_diagonal, Complex.re_sum]
  have h1 : ∀ s : Finset (LMode d L ι),
      ((if x ∈ oddCells s then (1 : ℂ) else 0)).re ≤ 1 := fun s => by
    split_ifs <;> simp
  refine (Finset.sum_le_sum fun s _ => h1 s).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset]
  simp

/-- The upper bound for an odd cell. -/
theorem trace_odd_le (x : Torus d L) {β : ℝ} (hβ : 0 ≤ β) :
    (oddP x * NormedSpace.exp ((-β : ℂ) • S.h x)).trace.re ≤
      Real.exp (-β * (sInf (spectrum ℝ (S.h x)) + S.g)) * 2 ^ Fintype.card (LMode d L ι) := by
  have h1 := S.gap x
  rw [oddProj_eq] at h1
  refine (Loops.trace_proj_exp_le (oddP_posSemidef x) (oddP_mul_oddP x) (S.oddP_commute_h x x) hβ
    h1).trans ?_
  exact mul_le_mul_of_nonneg_left (trace_oddP_le x) (Real.exp_pos _).le

theorem card_cell (x : Torus d L) :
    (Finset.univ.filter fun m : LMode d L ι => m.cell = x).card = Fintype.card ι := by
  rw [← Finset.card_univ]
  refine (Finset.card_bij (fun i _ => (⟨x, i⟩ : LMode d L ι)) ?_ ?_ ?_).symm
  · intro i _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  · intro i _ i' _ h
    exact congrArg LMode.mode h
  · rintro ⟨y, i⟩ h
    obtain rfl : y = x := (Finset.mem_filter.1 h).2
    exact ⟨i, Finset.mem_univ _, rfl⟩

/-- The lower bound for the partition function of one cell. -/
theorem le_trace_cell (x : Torus d L) (β : ℝ) :
    Real.exp (-β * sInf (spectrum ℝ (S.h x))) * 2 ^ Fintype.card (LMode d L ι) ≤
      (NormedSpace.exp ((-β : ℂ) • S.h x)).trace.re * 2 ^ Fintype.card ι := by
  classical
  set C : Set (LMode d L ι) := {m | m.cell = x} with hC
  -- the projection onto the states without electrons in the other cells
  let V : Op (LMode d L ι) := Matrix.diagonal fun s =>
    ∏ m ∈ Finset.univ.filter fun m : LMode d L ι => m.cell ≠ x, if m ∈ s then (0 : ℂ) else 1
  have hVmem : V ∈ modeAlg Cᶜ := diagonal_prod_mem 0 _ fun m hm => (Finset.mem_filter.1 hm).2
  have hVeven : IsEvenOp V := isEvenOp_diagonal _
  have hV1 : ∀ s : Finset (LMode d L ι), (∏ m ∈ Finset.univ.filter fun m : LMode d L ι =>
      m.cell ≠ x, if m ∈ s then (0 : ℂ) else 1) =
        if s ⊆ Finset.univ.filter fun m : LMode d L ι => m.cell = x then 1 else 0 := by
    intro s
    by_cases h : s ⊆ Finset.univ.filter fun m : LMode d L ι => m.cell = x
    · rw [ite_eq_left h]
      refine Finset.prod_eq_one fun m hm => ite_eq_right fun hms => ?_
      exact (Finset.mem_filter.1 hm).2 (Finset.mem_filter.1 (h hms)).2
    · rw [ite_eq_right h]
      obtain ⟨m, hms, hm⟩ := Finset.not_subset.1 h
      refine Finset.prod_eq_zero (i := m) ?_ (ite_eq_left hms)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ m, fun h1 =>
        hm (Finset.mem_filter.2 ⟨Finset.mem_univ m, h1⟩)⟩
  have hVV : V * V = V := by
    simp only [V, hV1, Matrix.diagonal_mul_diagonal]
    congr 1
    funext s
    split_ifs <;> simp
  have hVH : Vᴴ = V := by
    simp only [V, hV1, Matrix.diagonal_conjTranspose]
    congr 1
    funext s
    simp only [Pi.star_apply]
    split_ifs <;> simp
  have hVtr : V.trace = 2 ^ Fintype.card ι := by
    simp only [V, hV1, Matrix.trace_diagonal]
    rw [Finset.sum_boole]
    have h1 : (Finset.univ.filter fun s : Finset (LMode d L ι) =>
        s ⊆ Finset.univ.filter fun m : LMode d L ι => m.cell = x) =
          (Finset.univ.filter fun m : LMode d L ι => m.cell = x).powerset := by
      ext s
      simp
    rw [h1, Finset.card_powerset, card_cell]
    push_cast
    rfl
  have hcomm : ∀ X ∈ modeAlg C, V * X = X * V := fun X hX =>
    commute_of_even hVmem (by rwa [compl_compl]) hVeven
  -- the eigenvectors with the lowest eigenvalue
  obtain ⟨f, hf0, hf⟩ := Loops.exists_eigen_polynomial
    (Loops.sInf_spectrum_mem (S.h_isHermitian x))
  set e₀ := sInf (spectrum ℝ (S.h x)) with he₀
  set G := Polynomial.aeval (S.h x) f with hG
  have hGmem : G ∈ modeAlg C := by
    rw [hG, Polynomial.aeval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (S.h_mem' x) i) _
  have hF : G * V ≠ 0 := by
    intro h0
    have h1 := trace_mul_of_disjoint (Subalgebra.mul_mem _ (conjTranspose_mem_modeAlg hGmem)
      hGmem) hVmem
    rw [Matrix.mul_assoc, h0, Matrix.mul_zero, Matrix.trace_zero, zero_mul, hVtr] at h1
    have h2 : (Gᴴ * G).trace = 0 := (mul_eq_zero.1 h1.symm).resolve_right (by positivity)
    exact hf0 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h2)
  set E := NormedSpace.exp (((-β / 2 : ℝ) : ℂ) • S.h x) with hE
  have hEmem : E ∈ modeAlg C := exp_mem_modeAlg (Subalgebra.smul_mem _ (S.h_mem' x) _)
  have hsq : NormedSpace.exp ((-β : ℂ) • S.h x) = Eᴴ * E := by
    have h1 := Loops.exp_eq_sq (S.h_isHermitian x) (-β)
    push_cast at h1 ⊢
    rw [h1, hE]
    push_cast
    rfl
  have hEV : (E * V)ᴴ * (E * V) = NormedSpace.exp ((-β : ℂ) • S.h x) * V := by
    rw [Matrix.conjTranspose_mul, hVH, hsq, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ,
      ← Matrix.mul_assoc V, hcomm _ (Subalgebra.mul_mem _ (conjTranspose_mem_modeAlg hEmem) hEmem),
      Matrix.mul_assoc, hVV]
  have heig : NormedSpace.exp ((-β : ℂ) • S.h x) * G =
      ((Real.exp (-β * e₀) : ℝ) : ℂ) • G := by
    rw [Loops.exp_mul_of_eigen (a := (-β * e₀ : ℂ)) (by rw [Matrix.smul_mul, hf, smul_smul])]
    push_cast
    rfl
  have h1 : Real.exp (-β * e₀) ≤ ((E * V)ᴴ * (E * V)).trace.re := by
    refine Loops.eigen_le_trace hF ?_
    rw [hEV, ← hcomm G hGmem, Matrix.mul_assoc, ← Matrix.mul_assoc V V, hVV, hcomm G hGmem,
      ← Matrix.mul_assoc, heig, Matrix.smul_mul]
  rw [hEV] at h1
  have h2 := trace_mul_of_disjoint (exp_mem_modeAlg (Subalgebra.smul_mem _ (S.h_mem' x) (-β : ℂ)))
    hVmem
  rw [hVtr] at h2
  have h3 := congrArg Complex.re h2
  have h4 : ∀ k : ℕ, (2 : ℂ) ^ k = ((2 ^ k : ℝ) : ℂ) := fun k => by push_cast; rfl
  rw [h4, h4, Complex.re_mul_ofReal, Complex.re_mul_ofReal] at h3
  rw [← h3]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- An odd cell has a small weight. -/
theorem cell_ratio (x : Torus d L) {β Q : ℝ} (hβ : 0 ≤ β)
    (hQ : 2 ^ Fintype.card ι * Real.exp (-(β * S.g)) ≤ Q) :
    (oddP x * NormedSpace.exp ((-β : ℂ) • S.h x)).trace.re ≤
      Q * (NormedSpace.exp ((-β : ℂ) • S.h x)).trace.re := by
  have h1 := S.trace_odd_le x hβ
  have h2 := S.le_trace_cell x β
  have h3 : 0 ≤ (NormedSpace.exp ((-β : ℂ) • S.h x)).trace.re := by
    have : 0 ≤ (NormedSpace.exp ((-β : ℂ) • S.h x)).trace.re * 2 ^ Fintype.card ι :=
      le_trans (by positivity) h2
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have h4 : Real.exp (-β * (sInf (spectrum ℝ (S.h x)) + S.g)) =
      Real.exp (-β * sInf (spectrum ℝ (S.h x))) * Real.exp (-(β * S.g)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc (oddP x * NormedSpace.exp ((-β : ℂ) • S.h x)).trace.re
      ≤ Real.exp (-(β * S.g)) *
          (Real.exp (-β * sInf (spectrum ℝ (S.h x))) * 2 ^ Fintype.card (LMode d L ι)) := by
        rw [h4] at h1
        linarith
    _ ≤ Real.exp (-(β * S.g)) *
          ((NormedSpace.exp ((-β : ℂ) • S.h x)).trace.re * 2 ^ Fintype.card ι) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = (2 ^ Fintype.card ι * Real.exp (-(β * S.g))) *
          (NormedSpace.exp ((-β : ℂ) • S.h x)).trace.re := by ring
    _ ≤ Q * (NormedSpace.exp ((-β : ℂ) • S.h x)).trace.re := mul_le_mul_of_nonneg_right hQ h3

end LoopSystem

end MeissnerFlux
