-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.RPFinal

/-!
# The maximizer argument: domination of twists and the chessboard estimate

Theorem 3.1 without sources, `Z(A) ≤ Z(0)`, and Proposition 4.1,
`F(a) ≥` the mean of the free energies of uniform twists.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

/-- Among finitely many configurations take one with the largest `g`, and among those one with
the largest `E`. If every configuration that is not trivial can be replaced by two others whose
mean of `g` is not smaller and whose mean of `E` is larger, then the maximizer is trivial. -/
theorem exists_trivial_maximizer {Φ : Type*} [Finite Φ] (good triv : Φ → Prop) (g : Φ → ℝ)
    (E : Φ → ℝ)
    (hstep : ∀ φ, good φ → ¬triv φ → ∃ φ₁ φ₂, good φ₁ ∧ good φ₂ ∧ 2 * g φ ≤ g φ₁ + g φ₂ ∧
      2 * E φ < E φ₁ + E φ₂) {φ : Φ} (hφ : good φ) : ∃ ψ, good ψ ∧ triv ψ ∧ g φ ≤ g ψ := by
  classical
  have hfin : ({ψ | good ψ} : Set Φ).Finite := Set.toFinite _
  obtain ⟨ψ₀, hψ₀, hmax₀⟩ := Set.exists_max_image {ψ | good ψ} g hfin ⟨φ, hφ⟩
  obtain ⟨ψ, ⟨hψ, hψg⟩, hmax⟩ := Set.exists_max_image {ψ | good ψ ∧ g ψ = g ψ₀} E
    (Set.toFinite _) ⟨ψ₀, hψ₀, rfl⟩
  refine ⟨ψ, hψ, ?_, hψg ▸ hmax₀ φ hφ⟩
  by_contra htriv
  obtain ⟨φ₁, φ₂, h1, h2, hg, hE⟩ := hstep ψ hψ htriv
  have k1 := hmax₀ φ₁ h1
  have k2 := hmax₀ φ₂ h2
  have e1 : g φ₁ = g ψ₀ := by linarith
  have e2 : g φ₂ = g ψ₀ := by linarith
  have m1 := hmax φ₁ ⟨h1, e1⟩
  have m2 := hmax φ₂ ⟨h2, e2⟩
  linarith

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-! ### Counting bonds -/

open scoped Classical in
/-- A function on the bonds, folded to the left half, with the value `1` on the cut. -/
noncomputable def countL (j : Fin d) (a : ZMod L) (u : Bond d L → ℝ) (b : Bond d L) : ℝ :=
  if b.1 ∈ leftHalf j a ∧ bondEnd b ∈ leftHalf j a then u b
  else if b.1 ∉ leftHalf j a ∧ bondEnd b ∉ leftHalf j a then u (reflBond j a b) else 1

open scoped Classical in
/-- A function on the bonds, folded to the right half, with the value `1` on the cut. -/
noncomputable def countR (j : Fin d) (a : ZMod L) (u : Bond d L → ℝ) (b : Bond d L) : ℝ :=
  if b.1 ∉ leftHalf j a ∧ bondEnd b ∉ leftHalf j a then u b
  else if b.1 ∈ leftHalf j a ∧ bondEnd b ∈ leftHalf j a then u (reflBond j a b) else 1

theorem sum_reflBond (hL : Even L) (j : Fin d) (a : ZMod L) (u : Bond d L → ℝ) :
    ∑ b, u (reflBond j a b) = ∑ b, u b :=
  Fintype.sum_equiv ⟨reflBond j a, reflBond j a, reflBond_reflBond j a, reflBond_reflBond j a⟩
    _ _ fun _ => rfl

theorem count_lt (hL : Even L) {j : Fin d} {a : ZMod L} {u : Bond d L → ℝ} (hu : ∀ b, u b ≤ 1)
    {b₀ : Bond d L} (hb₀ : IsCut j a b₀) (hlt : u b₀ < 1) :
    2 * ∑ b, u b < ∑ b, countL j a u b + ∑ b, countR j a u b := by
  have h1 : 2 * ∑ b, u b = ∑ b, (u b + u (reflBond j a b)) := by
    rw [Finset.sum_add_distrib, sum_reflBond hL]
    ring
  rw [h1, ← Finset.sum_add_distrib]
  have hle : ∀ b, u b + u (reflBond j a b) ≤ countL j a u b + countR j a u b := by
    intro b
    unfold countL countR
    by_cases h1 : b.1 ∈ leftHalf j a <;> by_cases h2 : bondEnd b ∈ leftHalf j a <;>
      simp only [h1, h2, not_true_eq_false, not_false_eq_true, and_self, and_true, true_and,
        and_false, false_and, ite_true, ite_false]
    · exact le_refl _
    · exact add_le_add (hu _) (hu _)
    · exact add_le_add (hu _) (hu _)
    · exact le_of_eq (add_comm _ _)
  refine Finset.sum_lt_sum (fun b _ => hle b) ⟨b₀, Finset.mem_univ _, ?_⟩
  unfold countL countR
  rw [ite_eq_right hb₀.1, ite_eq_right hb₀.2, ite_eq_right hb₀.2, ite_eq_right hb₀.1]
  exact add_lt_add_of_lt_of_le hlt (hu _)

/-- Each bond is cut by some pair of planes. -/
theorem isCut_self (hL : Even L) (hL4 : 4 ≤ L) (b : Bond d L) : IsCut b.2 (b.1 b.2) b := by
  have h := (leftHalf_bond_cases hL hL4 b.2 b.2 (b.1 b.2) b.1).1.2 ⟨rfl, rfl⟩
  exact ⟨fun h' => h.2 h'.2, fun h' => h'.1 h.1⟩

/-! ### Theorem 3.1 without sources -/

/-- Codes for the finitely many potentials that occur: on each bond zero, or plus or minus the
value of `A` at some bond. -/
abbrev Code (d L : ℕ) : Type := Bond d L → Option (Bond d L × Bool)

/-- The potential with a given code. -/
noncomputable def Code.pot (A : Bond d L → ℝ) (ψ : Code d L) (b : Bond d L) : ℝ :=
  match ψ b with
  | none => 0
  | some (b', s) => (if s then 1 else -1) * A b'

/-- The code of plus or minus a potential. -/
def flipCode (j l : Fin d) (o : Option (Bond d L × Bool)) : Option (Bond d L × Bool) :=
  if l = j then o.map fun p => (p.1, !p.2) else o

theorem flipCode_pot (A : Bond d L → ℝ) (j l : Fin d) (ψ : Code d L) (b b' : Bond d L)
    (h : ψ b = flipCode j l (ψ b')) : Code.pot A ψ b = bondFlip j l * Code.pot A ψ b' := by
  unfold Code.pot
  rw [h]
  unfold flipCode bondFlip
  rcases ψ b' with _ | ⟨b'', s⟩
  · split_ifs <;> simp
  · split_ifs <;> cases s <;> simp

theorem exists_code_foldL (A : Bond d L → ℝ) (j : Fin d) (a : ZMod L) (ψ : Code d L) :
    ∃ ψ' : Code d L, Code.pot A ψ' = foldL j a (Code.pot A ψ) := by
  classical
  refine ⟨fun b => if b.1 ∈ leftHalf j a ∧ bondEnd b ∈ leftHalf j a then ψ b
    else if b.1 ∉ leftHalf j a ∧ bondEnd b ∉ leftHalf j a then
      flipCode j b.2 (ψ (reflBond j a b)) else none, ?_⟩
  funext b
  unfold foldL
  split_ifs with h1 h2
  · simp only [Code.pot, h1, and_self, ite_true]
  · simp only [Code.pot, h1, h2, not_false_eq_true, and_self, ite_true, ite_false]
    unfold flipCode bondFlip
    rcases ψ (reflBond j a b) with _ | ⟨b'', s⟩
    · split_ifs <;> simp
    · split_ifs <;> cases s <;> simp
  · simp only [Code.pot, ite_eq_right h1, ite_eq_right h2]

theorem exists_code_foldR (A : Bond d L → ℝ) (j : Fin d) (a : ZMod L) (ψ : Code d L) :
    ∃ ψ' : Code d L, Code.pot A ψ' = foldR j a (Code.pot A ψ) := by
  classical
  refine ⟨fun b => if b.1 ∉ leftHalf j a ∧ bondEnd b ∉ leftHalf j a then ψ b
    else if b.1 ∈ leftHalf j a ∧ bondEnd b ∈ leftHalf j a then
      flipCode j b.2 (ψ (reflBond j a b)) else none, ?_⟩
  funext b
  unfold foldR
  split_ifs with h1 h2
  · simp only [Code.pot, h1, not_false_eq_true, and_self, ite_true]
  · simp only [Code.pot, ite_eq_right h1, ite_eq_left h2]
    unfold flipCode bondFlip
    rcases ψ (reflBond j a b) with _ | ⟨b'', s⟩
    · split_ifs <;> simp
    · split_ifs <;> cases s <;> simp
  · simp only [Code.pot, ite_eq_right h1, ite_eq_right h2]

open scoped Classical in
/-- `1` on the bonds without potential. -/
noncomputable def zeroInd (A : Bond d L → ℝ) (b : Bond d L) : ℝ := if A b = 0 then 1 else 0

theorem bondFlip_ne_zero (j l : Fin d) : bondFlip j l ≠ 0 := by
  unfold bondFlip
  split_ifs <;> norm_num

theorem zeroInd_foldL (j : Fin d) (a : ZMod L) (A : Bond d L → ℝ) :
    zeroInd (foldL j a A) = countL j a (zeroInd A) := by
  classical
  funext b
  have hne := bondFlip_ne_zero j b.2
  unfold zeroInd countL foldL
  split_ifs <;> simp_all

theorem zeroInd_foldR (j : Fin d) (a : ZMod L) (A : Bond d L → ℝ) :
    zeroInd (foldR j a A) = countR j a (zeroInd A) := by
  classical
  funext b
  have hne := bondFlip_ne_zero j b.2
  unfold zeroInd countR foldR
  split_ifs <;> simp_all

theorem two_log_le {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : x ^ 2 ≤ y * z) :
    2 * Real.log x ≤ Real.log y + Real.log z := by
  rw [← Real.log_mul hy.ne' hz.ne']
  have := Real.log_le_log (pow_pos hx 2) h
  rwa [Real.log_pow, Nat.cast_ofNat] at this

/-- **Theorem 3.1 without sources:** a vector potential can only lower the partition function. -/
theorem partitionGen_le_zero (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) (β t' h : ℝ)
    (A : Bond d L → ℝ) : partitionGen S β t' h A ≤
      partitionGen S β t' h (0 : Bond d L → ℝ) := by
  classical
  have hpos := fun A' : Bond d L → ℝ => partitionGen_pos S β t' h A'
  let ψ₀ : Code d L := fun b => some (b, true)
  have hψ₀ : Code.pot A ψ₀ = A := by
    funext b
    simp [ψ₀, Code.pot]
  obtain ⟨ψ, -, htriv, hle⟩ := exists_trivial_maximizer (fun _ : Code d L => True)
    (fun ψ => Code.pot A ψ = 0) (fun ψ => Real.log (partitionGen S β t' h (Code.pot A ψ)))
    (fun ψ => ∑ b, zeroInd (Code.pot A ψ) b) (fun ψ _ hψ => by
      obtain ⟨b₀, hb₀⟩ : ∃ b, Code.pot A ψ b ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hψ (funext hcon)
      obtain ⟨ψ₁, h₁⟩ := exists_code_foldL A b₀.2 (b₀.1 b₀.2) ψ
      obtain ⟨ψ₂, h₂⟩ := exists_code_foldR A b₀.2 (b₀.1 b₀.2) ψ
      refine ⟨ψ₁, ψ₂, trivial, trivial, ?_, ?_⟩
      · rw [h₁, h₂]
        exact two_log_le (hpos _) (hpos _) (hpos _) (partitionGen_sq_le S hL hL4 β t' h _ _ _)
      · rw [h₁, h₂, zeroInd_foldL, zeroInd_foldR]
        refine count_lt hL (fun b => ?_) (isCut_self hL hL4 b₀) ?_
        · unfold zeroInd
          split_ifs <;> norm_num
        · unfold zeroInd
          rw [ite_eq_right hb₀]
          norm_num) (φ := ψ₀) trivial
  rw [hψ₀, htriv] at hle
  exact (Real.log_le_log_iff (hpos _) (hpos _)).1 hle

/-! ### Proposition 4.1 -/

/-- A potential in the direction `e_1` as a potential on all bonds. -/
def firstDir (A : Torus d L → ℝ) (b : Bond d L) : ℝ := if b.2 = 0 then A b.1 else 0

theorem partition_eq (S : CellData C) (β t' h : ℝ) (A : Torus d L → ℝ) :
    partition S β t' h A = partitionGen S β t' h (firstDir A) := by
  unfold partition partitionGen firstDir
  rw [hamiltonian_eq_hamGen]

theorem partition_pos (S : CellData C) (β t' h : ℝ) (A : Torus d L → ℝ) :
    0 < partition S β t' h A := by
  rw [partition_eq]
  exact partitionGen_pos S β t' h _

open scoped Classical in
/-- The torus folded to its left half. -/
noncomputable def cellFoldL (j : Fin d) (a : ZMod L) (x : Torus d L) : Torus d L :=
  if x ∈ leftHalf j a then x else refl j a x

open scoped Classical in
/-- The torus folded to its right half. -/
noncomputable def cellFoldR (j : Fin d) (a : ZMod L) (x : Torus d L) : Torus d L :=
  if x ∉ leftHalf j a then x else refl j a x

theorem mem_leftHalf_add_unitVec {j l : Fin d} (hl : l ≠ j) (a : ZMod L) (x : Torus d L) :
    x + unitVec l ∈ leftHalf j a ↔ x ∈ leftHalf j a := by
  simp [leftHalf, unitVec, Ne.symm hl]

theorem cellFoldL_add {j : Fin d} (hj : (0 : Fin d) ≠ j) (a : ZMod L) (x : Torus d L) :
    cellFoldL j a (x + unitVec 0) = cellFoldL j a x + unitVec 0 := by
  have hm := mem_leftHalf_add_unitVec hj a x
  unfold cellFoldL
  by_cases hx : x ∈ leftHalf j a
  · rw [ite_eq_left (hm.2 hx), ite_eq_left hx]
  · rw [ite_eq_right (fun h => hx (hm.1 h)), ite_eq_right hx, refl_add_unitVec_of_ne hj]

theorem cellFoldR_add {j : Fin d} (hj : (0 : Fin d) ≠ j) (a : ZMod L) (x : Torus d L) :
    cellFoldR j a (x + unitVec 0) = cellFoldR j a x + unitVec 0 := by
  have hm := mem_leftHalf_add_unitVec hj a x
  unfold cellFoldR
  by_cases hx : x ∈ leftHalf j a
  · rw [ite_eq_right (not_not.2 (hm.2 hx)), ite_eq_right (not_not.2 hx),
      refl_add_unitVec_of_ne hj]
  · rw [ite_eq_left (fun h => hx (hm.1 h)), ite_eq_left hx]

theorem foldL_firstDir {j : Fin d} (hj : (0 : Fin d) ≠ j) (a : ZMod L) (A : Torus d L → ℝ) :
    foldL j a (firstDir A) = firstDir (A ∘ cellFoldL j a) := by
  classical
  funext ⟨x, l⟩
  by_cases hl : l = 0
  · subst hl
    have hm := mem_leftHalf_add_unitVec hj a x
    unfold foldL firstDir cellFoldL bondEnd bondFlip reflBond
    by_cases hx : x ∈ leftHalf j a <;> simp [hx, hm, hj]
  · unfold foldL firstDir
    simp [hl, reflBond_snd]

theorem foldR_firstDir {j : Fin d} (hj : (0 : Fin d) ≠ j) (a : ZMod L) (A : Torus d L → ℝ) :
    foldR j a (firstDir A) = firstDir (A ∘ cellFoldR j a) := by
  classical
  funext ⟨x, l⟩
  by_cases hl : l = 0
  · subst hl
    have hm := mem_leftHalf_add_unitVec hj a x
    unfold foldR firstDir cellFoldR bondEnd bondFlip reflBond
    by_cases hx : x ∈ leftHalf j a <;> simp [hx, hm, hj]
  · unfold foldR firstDir
    simp [hl, reflBond_snd]

theorem sum_cellFold (hL : Even L) (j : Fin d) (a : ZMod L) (u : Torus d L → ℝ) :
    ∑ x, u (cellFoldL j a x) + ∑ x, u (cellFoldR j a x) = 2 * ∑ x, u x := by
  have h1 : ∑ x, u (refl j a x) = ∑ x, u x :=
    Fintype.sum_equiv ⟨refl j a, refl j a, refl_refl j a, refl_refl j a⟩ _ _ fun _ => rfl
  rw [two_mul]
  nth_rewrite 2 [← h1]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold cellFoldL cellFoldR
  by_cases hx : x ∈ leftHalf j a <;> simp [hx, add_comm]

open scoped Classical in
/-- `1` on the bonds with equal values at both ends. -/
noncomputable def eqInd (A : Torus d L → ℝ) (b : Bond d L) : ℝ :=
  if A b.1 = A (bondEnd b) then 1 else 0

theorem eqInd_fold (hL : Even L) (hL4 : 4 ≤ L) (j : Fin d) (a : ZMod L) (A : Torus d L → ℝ) :
    eqInd (A ∘ cellFoldL j a) = countL j a (eqInd A) ∧
      eqInd (A ∘ cellFoldR j a) = countR j a (eqInd A) := by
  classical
  have hrefl : ∀ b : Bond d L, eqInd A (reflBond j a b) =
      if A (refl j a b.1) = A (refl j a (bondEnd b)) then 1 else 0 := by
    rintro ⟨x, l⟩
    unfold eqInd reflBond bondEnd
    by_cases hl : l = j
    · subst hl
      simp only [ite_true, reflBond_end]
      simp only [eq_comm]
    · simp only [hl, ite_false, refl_add_unitVec_of_ne hl]
  have hcut : ∀ b : Bond d L, IsCut j a b → refl j a b.1 = bondEnd b ∧
      refl j a (bondEnd b) = b.1 := by
    intro b hb
    obtain ⟨hj, hc⟩ := isCut_cases hL hL4 hb
    have h1 : refl j a b.1 = bondEnd b := by
      unfold bondEnd
      rw [hj]
      exact refl_eq_add_unitVec hL j a b.1 (hc.imp And.right And.right)
    exact ⟨h1, by rw [← h1, refl_refl]⟩
  constructor
  · funext b
    unfold countL
    rw [hrefl]
    by_cases h1 : b.1 ∈ leftHalf j a <;> by_cases h2 : bondEnd b ∈ leftHalf j a
    · simp [eqInd, cellFoldL, h1, h2]
    · have := (hcut b ⟨fun h => h2 h.2, fun h => h.1 h1⟩).2
      simp [eqInd, cellFoldL, h1, h2, this]
    · have := (hcut b ⟨fun h => h1 h.1, fun h => h.2 h2⟩).1
      simp [eqInd, cellFoldL, h1, h2, this]
    · simp [eqInd, cellFoldL, h1, h2]
  · funext b
    unfold countR
    rw [hrefl]
    by_cases h1 : b.1 ∈ leftHalf j a <;> by_cases h2 : bondEnd b ∈ leftHalf j a
    · simp [eqInd, cellFoldR, h1, h2]
    · have := (hcut b ⟨fun h => h2 h.2, fun h => h.1 h1⟩).1
      simp [eqInd, cellFoldR, h1, h2, this]
    · have := (hcut b ⟨fun h => h1 h.1, fun h => h.2 h2⟩).2
      simp [eqInd, cellFoldR, h1, h2, this]
    · simp [eqInd, cellFoldR, h1, h2]

/-- A function on the torus with equal values at the ends of all bonds is constant. -/
theorem eq_of_forall_bond {α : Type*} (A : Torus d L → α)
    (h : ∀ x l, A (x + unitVec l) = A x) (x y : Torus d L) : A x = A y := by
  have hn : ∀ (n : ℕ) (x : Torus d L) (l : Fin d), A (x + Pi.single l (n : ZMod L)) = A x := by
    intro n
    induction n with
    | zero => intro x l; simp
    | succ n ih =>
      intro x l
      rw [Nat.cast_succ, Pi.single_add, ← add_assoc]
      exact (h _ l).trans (ih x l)
  have hs : ∀ (s : Finset (Fin d)) (x v : Torus d L),
      A (x + ∑ l ∈ s, Pi.single l (v l)) = A x := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro x v; simp
    | insert l s hl ih =>
      intro x v
      rw [Finset.sum_insert hl, add_comm (Pi.single l (v l) : Torus d L), ← add_assoc]
      have := hn (v l).val (x + ∑ l ∈ s, Pi.single l (v l)) l
      rw [ZMod.natCast_zmod_val] at this
      rw [this, ih]
  have := hs Finset.univ y (x - y)
  rw [Finset.univ_sum_single] at this
  rwa [add_sub_cancel] at this

/-- **Proposition 4.1.** For a potential in the direction `e_1` that does not depend on `x_1`,
the free energy is at least the mean of the free energies of the uniform twists with its
values. -/
theorem chessboard (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) {β : ℝ} (hβ : 0 < β) (t' h : ℝ)
    (A : Torus d L → ℝ) (hA : ∀ x, A (x + unitVec 0) = A x) :
    (Fintype.card (Torus d L) : ℝ)⁻¹ * ∑ x, freeEnergy S β t' h (fun _ : Torus d L => A x) ≤
      freeEnergy S β t' h A := by
  classical
  have hpos := fun A' : Torus d L → ℝ => partition_pos S β t' h A'
  set N : ℝ := (Fintype.card (Torus d L) : ℝ) with hN
  have hNpos : 0 < N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  let u : ℝ → ℝ := fun v => Real.log (partition S β t' h fun _ : Torus d L => v)
  let g : (Torus d L → ℝ) → ℝ := fun A' =>
    Real.log (partition S β t' h A') - N⁻¹ * ∑ x, u (A' x)
  obtain ⟨ψ, -, htriv, hle⟩ := exists_trivial_maximizer
    (fun φ : Torus d L → Torus d L => ∀ x, A (φ (x + unitVec 0)) = A (φ x))
    (fun φ => ∀ x y, A (φ x) = A (φ y)) (fun φ => g (A ∘ φ)) (fun φ => ∑ b, eqInd (A ∘ φ) b)
    (fun φ hφ hnt => by
      obtain ⟨x, l, hxl⟩ : ∃ x l, A (φ (x + unitVec l)) ≠ A (φ x) := by
        by_contra hcon
        push Not at hcon
        exact hnt (eq_of_forall_bond (fun x => A (φ x)) hcon)
      have hl : (0 : Fin d) ≠ l := by
        rintro rfl
        exact hxl (hφ x)
      refine ⟨φ ∘ cellFoldL l (x l), φ ∘ cellFoldR l (x l), fun y => ?_, fun y => ?_, ?_, ?_⟩
      · simp only [Function.comp_apply, cellFoldL_add hl, hφ]
      · simp only [Function.comp_apply, cellFoldR_add hl, hφ]
      · have h1 := partitionGen_sq_le S hL hL4 β t' h l (x l) (firstDir (A ∘ φ))
        rw [foldL_firstDir hl, foldR_firstDir hl, ← partition_eq, ← partition_eq,
          ← partition_eq] at h1
        have h2 := two_log_le (hpos _) (hpos _) (hpos _) h1
        have h3 := sum_cellFold hL l (x l) fun y => u (A (φ y))
        have h4 : N⁻¹ * (∑ y, u (A (φ (cellFoldL l (x l) y))) +
            ∑ y, u (A (φ (cellFoldR l (x l) y)))) = N⁻¹ * (2 * ∑ y, u (A (φ y))) := by rw [h3]
        simp only [g, Function.comp_apply] at *
        rw [mul_add] at h4
        have h5 : (A ∘ φ) ∘ cellFoldL l (x l) = A ∘ (φ ∘ cellFoldL l (x l)) := rfl
        have h6 : (A ∘ φ) ∘ cellFoldR l (x l) = A ∘ (φ ∘ cellFoldR l (x l)) := rfl
        rw [h5, h6] at h2
        linarith
      · have h1 := eqInd_fold hL hL4 l (x l) (A ∘ φ)
        have h5 : A ∘ (φ ∘ cellFoldL l (x l)) = (A ∘ φ) ∘ cellFoldL l (x l) := rfl
        have h6 : A ∘ (φ ∘ cellFoldR l (x l)) = (A ∘ φ) ∘ cellFoldR l (x l) := rfl
        rw [h5, h6, h1.1, h1.2]
        refine count_lt hL (fun b => ?_) (isCut_self hL hL4 (x, l)) ?_
        · unfold eqInd
          split_ifs <;> norm_num
        · unfold eqInd bondEnd
          rw [ite_eq_right (fun h => hxl h.symm)]
          norm_num) (φ := id) hA
  have hconst : A ∘ ψ = fun _ => A (ψ 0) := funext fun x => htriv x 0
  have hg0 : g (A ∘ ψ) = 0 := by
    rw [hconst]
    simp only [g, u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hN, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul, sub_self]
  have hfin : g A ≤ 0 := by
    have := hle
    rw [Function.comp_id] at this
    exact this.trans hg0.le
  simp only [g, u] at hfin
  unfold freeEnergy
  rw [← Finset.mul_sum]
  have hb : 0 < 1 / β := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hfin hb.le]

end MeissnerFlux
