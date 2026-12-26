-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Window

/-!
# Domination of twists and sources (Theorem 3.1, and Lemmas 12.2 and 12.3)
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- The uniform twist `α`: the potential `α` on all bonds in the direction `e_1`. -/
def twist (d L : ℕ) [NeZero d] (α : ℝ) : Bond d L → ℝ := fun b => if b.2 = 0 then α else 0

/-! ### One maximizer argument for a potential together with all sources -/

open scoped Classical in
/-- `1` on the bonds with the empty code. -/
private noncomputable def noneInd (ψ : Code d L) (b : Bond d L) : ℝ := if ψ b = none then 1 else 0

private theorem flipCode_eq_none (j l : Fin d) (o : Option (Bond d L × Bool)) :
    flipCode j l o = none ↔ o = none := by
  unfold flipCode
  split_ifs <;> simp

/-- Folding a code to the left folds all potentials with this code. -/
private theorem exists_code_foldL_all (j : Fin d) (a : ZMod L) (ψ : Code d L) :
    ∃ ψ' : Code d L, (∀ A : Bond d L → ℝ, Code.pot A ψ' = foldL j a (Code.pot A ψ)) ∧
      noneInd ψ' = countL j a (noneInd ψ) ∧
      ∀ b, ψ b = none → ψ (reflBond j a b) = none → ψ' b = none := by
  classical
  refine ⟨fun b => if b.1 ∈ leftHalf j a ∧ bondEnd b ∈ leftHalf j a then ψ b
    else if b.1 ∉ leftHalf j a ∧ bondEnd b ∉ leftHalf j a then
      flipCode j b.2 (ψ (reflBond j a b)) else none, fun A => ?_, ?_, fun b h1 h2 => ?_⟩
  · funext b
    unfold foldL
    split_ifs with h1 h2
    · simp only [Code.pot, h1, and_self, ite_true]
    · simp only [Code.pot, ite_eq_right h1, ite_eq_left h2]
      unfold flipCode bondFlip
      rcases ψ (reflBond j a b) with _ | ⟨b'', s⟩
      · split_ifs <;> simp
      · split_ifs <;> cases s <;> simp
    · simp only [Code.pot, ite_eq_right h1, ite_eq_right h2]
  · funext b
    unfold noneInd countL
    split_ifs <;> simp_all [flipCode_eq_none]
  · simp only [h1, h2]
    split_ifs <;> simp [flipCode]

/-- Folding a code to the right folds all potentials with this code. -/
private theorem exists_code_foldR_all (j : Fin d) (a : ZMod L) (ψ : Code d L) :
    ∃ ψ' : Code d L, (∀ A : Bond d L → ℝ, Code.pot A ψ' = foldR j a (Code.pot A ψ)) ∧
      noneInd ψ' = countR j a (noneInd ψ) ∧
      ∀ b, ψ b = none → ψ (reflBond j a b) = none → ψ' b = none := by
  classical
  refine ⟨fun b => if b.1 ∉ leftHalf j a ∧ bondEnd b ∉ leftHalf j a then ψ b
    else if b.1 ∈ leftHalf j a ∧ bondEnd b ∈ leftHalf j a then
      flipCode j b.2 (ψ (reflBond j a b)) else none, fun A => ?_, ?_, fun b h1 h2 => ?_⟩
  · funext b
    unfold foldR
    split_ifs with h1 h2
    · simp only [Code.pot, ite_eq_left h1]
    · simp only [Code.pot, ite_eq_right h1, ite_eq_left h2]
      unfold flipCode bondFlip
      rcases ψ (reflBond j a b) with _ | ⟨b'', s⟩
      · split_ifs <;> simp
      · split_ifs <;> cases s <;> simp
    · simp only [Code.pot, ite_eq_right h1, ite_eq_right h2]
  · funext b
    unfold noneInd countR
    split_ifs <;> simp_all [flipCode_eq_none]
  · simp only [h1, h2]
    split_ifs <;> simp [flipCode]

private theorem pos_of_sq_le {x y z : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ^ 2 ≤ y * z) : 0 < y ∧ 0 < z := by
  have h1 : 0 < y * z := (pow_pos hx 2).trans_le h
  exact ⟨pos_of_mul_pos_left h1 hz, pos_of_mul_pos_right h1 hy⟩

/-- A function `G ≥ 0` of a family of potentials that satisfies the reflection inequality for the
planes perpendicular to `e_j`, `j ∈ J`, is largest at zero, among the families that live on the
bonds in directions of `J`. -/
private theorem le_zero_of_fold {W : Type*} (hL : Even L) (hL4 : 4 ≤ L) (J : Fin d → Prop)
    (G : (W → Bond d L → ℝ) → ℝ) (h0 : ∀ Φ, 0 ≤ G Φ)
    (hG : ∀ j, J j → ∀ a Φ,
      G Φ ^ 2 ≤ G (fun w => foldL j a (Φ w)) * G (fun w => foldR j a (Φ w)))
    (Φ : W → Bond d L → ℝ) (hΦ : ∀ w b, ¬J b.2 → Φ w b = 0) : G Φ ≤ G 0 := by
  classical
  rcases (h0 Φ).eq_or_lt with hz | hpos
  · exact hz ▸ h0 0
  let ψ₀ : Code d L := fun b => if J b.2 then some (b, true) else none
  have hψ₀ : (fun w => Code.pot (Φ w) ψ₀) = Φ := by
    funext w b
    by_cases hb : J b.2
    · simp [ψ₀, Code.pot, hb]
    · simp [ψ₀, Code.pot, hb, hΦ w b hb]
  obtain ⟨ψ, ⟨hψpos, -⟩, htriv, hle⟩ := exists_trivial_maximizer
    (fun ψ : Code d L => 0 < G (fun w => Code.pot (Φ w) ψ) ∧ ∀ b, ¬J b.2 → ψ b = none)
    (fun ψ => ∀ b, ψ b = none) (fun ψ => Real.log (G fun w => Code.pot (Φ w) ψ))
    (fun ψ => ∑ b, noneInd ψ b) (fun ψ hψ hnt => by
      obtain ⟨hp, hJ⟩ := hψ
      push Not at hnt
      obtain ⟨b₀, hb₀⟩ := hnt
      have hJb : J b₀.2 := by
        by_contra hcon
        exact hb₀ (hJ b₀ hcon)
      obtain ⟨ψ₁, h₁, c₁, n₁⟩ := exists_code_foldL_all b₀.2 (b₀.1 b₀.2) ψ
      obtain ⟨ψ₂, h₂, c₂, n₂⟩ := exists_code_foldR_all b₀.2 (b₀.1 b₀.2) ψ
      have key := hG b₀.2 hJb (b₀.1 b₀.2) fun w => Code.pot (Φ w) ψ
      simp only [← h₁, ← h₂] at key
      obtain ⟨p₁, p₂⟩ := pos_of_sq_le hp (h0 _) (h0 _) key
      refine ⟨ψ₁, ψ₂, ⟨p₁, fun b hb => n₁ b (hJ b hb) (hJ _ (by rwa [reflBond_snd]))⟩,
        ⟨p₂, fun b hb => n₂ b (hJ b hb) (hJ _ (by rwa [reflBond_snd]))⟩,
        two_log_le hp p₁ p₂ key, ?_⟩
      rw [c₁, c₂]
      refine count_lt hL (fun b => ?_) (isCut_self hL hL4 b₀) ?_
      · unfold noneInd
        split_ifs <;> norm_num
      · unfold noneInd
        rw [ite_eq_right hb₀]
        norm_num) (φ := ψ₀) ⟨by rwa [hψ₀], fun b hb => by simp [ψ₀, hb]⟩
  have hzero : (fun w => Code.pot (Φ w) ψ) = 0 := by
    funext w b
    simp [Code.pot, htriv b]
  rw [hψ₀, hzero] at hle
  rw [hzero] at hψpos
  exact (Real.log_le_log_iff hpos hψpos).1 hle

/-- **Theorem 3.1** for all potentials and sources. -/
theorem Zlim_le_zero (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) {t' s : ℝ} (ht' : 0 < t')
    (hs : 0 < s) (h γ : ℝ) (n : ℕ) (A : Bond d L → ℝ) (φ : Fin n → Bond d L → ℝ) :
    Zlim S t' h s γ n A φ ≤ partitionGen S (n * s) t' h (0 : Bond d L → ℝ) := by
  have key := le_zero_of_fold (d := d) (W := Option (Fin n)) hL hL4 (fun _ => True)
    (fun Φ => Zlim S t' h s γ n (Φ none) fun w => Φ (some w))
    (fun Φ => Zlim_nonneg S t' h s γ n _ _)
    (fun j _ a Φ => Zlim_sq_le S hL hL4 ht' hs h γ n j a _ _)
    (fun o => o.elim A φ) (fun _ _ hb => absurd trivial hb)
  exact key.trans_eq (Zlim_zero S t' h γ n 0)

private theorem twist_eq (α : ℝ) : twist d L α = firstDir fun _ : Torus d L => α := rfl

private theorem foldL_twist {j : Fin d} (hj : j ≠ 0) (a : ZMod L) (α : ℝ) :
    foldL j a (twist d L α) = twist d L α := by
  rw [twist_eq, foldL_firstDir hj.symm]
  rfl

private theorem foldR_twist {j : Fin d} (hj : j ≠ 0) (a : ZMod L) (α : ℝ) :
    foldR j a (twist d L α) = twist d L α := by
  rw [twist_eq, foldR_firstDir hj.symm]
  rfl

/-- **Lemma 12.2, first step.** Sources on the bonds perpendicular to `e_1` are dominated in the
presence of a uniform twist. -/
theorem Zlim_perp_le (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) {t' s : ℝ} (ht' : 0 < t')
    (hs : 0 < s) (h γ α : ℝ) (n : ℕ) (φ : Fin n → Bond d L → ℝ)
    (hφ : ∀ w b, b.2 = 0 → φ w b = 0) :
    Zlim S t' h s γ n (twist d L α) φ ≤ partitionGen S (n * s) t' h (twist d L α) := by
  have key := le_zero_of_fold hL hL4 (fun j => j ≠ 0)
    (fun Φ => Zlim S t' h s γ n (twist d L α) Φ) (fun Φ => Zlim_nonneg S t' h s γ n _ _)
    (fun j hj a Φ => by
      have := Zlim_sq_le S hL hL4 ht' hs h γ n j a (twist d L α) Φ
      rwa [foldL_twist hj, foldR_twist hj] at this)
    φ (fun w b hb => hφ w b (not_not.1 hb))
  exact key.trans_eq (Zlim_zero S t' h γ n _)

/-- The sources `y(x_1)` on the bonds in the direction `e_1` on the lines of `R`. -/
noncomputable def lineSource (R : Finset (Torus d L)) (y : ZMod L → ℝ) : Bond d L → ℝ :=
  open scoped Classical in fun b => if b.2 = 0 ∧ b.1 ∈ R then y (b.1 0) else 0

/-! ### Folding unions of lines -/

open scoped Classical in
/-- The points that a map sends into `R`. -/
private noncomputable def pre (q : Torus d L → Torus d L) (R : Finset (Torus d L)) :
    Finset (Torus d L) := Finset.univ.filter fun x => q x ∈ R

private theorem mem_pre (q : Torus d L → Torus d L) (R : Finset (Torus d L)) (x : Torus d L) :
    x ∈ pre q R ↔ q x ∈ R := by simp [pre]

open scoped Classical in
/-- `1` on `R`. -/
private noncomputable def setInd (R : Finset (Torus d L)) (x : Torus d L) : ℝ :=
  if x ∈ R then 1 else 0

private theorem setInd_pre (q : Torus d L → Torus d L) (R : Finset (Torus d L)) :
    setInd (pre q R) = setInd R ∘ q := by
  classical
  funext x
  simp only [setInd, mem_pre, Function.comp_apply]

private theorem sum_setInd (R : Finset (Torus d L)) : ∑ x, setInd R x = R.card := by
  classical
  simp [setInd]

private theorem setInd_eq_iff (R : Finset (Torus d L)) (x y : Torus d L) :
    setInd R x = setInd R y ↔ (x ∈ R ↔ y ∈ R) := by
  classical
  unfold setInd
  by_cases hx : x ∈ R <;> by_cases hy : y ∈ R <;> simp [hx, hy]

private theorem lineSource_eq (R : Finset (Torus d L)) (y : ZMod L → ℝ) :
    lineSource R y = firstDir fun x => setInd R x * y (x 0) := by
  classical
  funext b
  unfold lineSource firstDir setInd
  by_cases h1 : b.2 = 0 <;> by_cases h2 : b.1 ∈ R <;> simp [h1, h2]

private theorem cellFoldL_zero {j : Fin d} (hj : j ≠ 0) (a : ZMod L) (x : Torus d L) :
    cellFoldL j a x 0 = x 0 := by
  unfold cellFoldL refl
  split_ifs
  · rfl
  · rw [Function.update_of_ne hj.symm]

private theorem cellFoldR_zero {j : Fin d} (hj : j ≠ 0) (a : ZMod L) (x : Torus d L) :
    cellFoldR j a x 0 = x 0 := by
  unfold cellFoldR refl
  split_ifs
  · rw [Function.update_of_ne hj.symm]
  · rfl

private theorem foldL_lineSource {j : Fin d} (hj : j ≠ 0) (a : ZMod L) (R : Finset (Torus d L))
    (y : ZMod L → ℝ) : foldL j a (lineSource R y) = lineSource (pre (cellFoldL j a) R) y := by
  rw [lineSource_eq, lineSource_eq, foldL_firstDir hj.symm, setInd_pre]
  congr 1
  funext x
  simp only [Function.comp_apply, cellFoldL_zero hj]

private theorem foldR_lineSource {j : Fin d} (hj : j ≠ 0) (a : ZMod L) (R : Finset (Torus d L))
    (y : ZMod L → ℝ) : foldR j a (lineSource R y) = lineSource (pre (cellFoldR j a) R) y := by
  rw [lineSource_eq, lineSource_eq, foldR_firstDir hj.symm, setInd_pre]
  congr 1
  funext x
  simp only [Function.comp_apply, cellFoldR_zero hj]

private theorem card_pre_add (hL : Even L) (j : Fin d) (a : ZMod L) (R : Finset (Torus d L)) :
    ((pre (cellFoldL j a) R).card : ℝ) + ((pre (cellFoldR j a) R).card : ℝ) = 2 * R.card := by
  rw [← sum_setInd, ← sum_setInd, ← sum_setInd, setInd_pre, setInd_pre]
  exact sum_cellFold hL j a (setInd R)

/-- The maximizer argument of Lemma 12.3, for the logarithms. -/
private theorem log_lines_le (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) {t' s : ℝ}
    (ht' : 0 < t') (hs : 0 < s) (h γ α : ℝ) (n : ℕ) (R : Finset (Torus d L))
    (hR : ∀ x, x + unitVec 0 ∈ R ↔ x ∈ R) (y : ZMod L → ℝ)
    (hpos : 0 < Zlim S t' h s γ n (twist d L α) (fun _ => lineSource R y)) :
    Real.log (Zlim S t' h s γ n (twist d L α) (fun _ => lineSource R y)) ≤
      Real.log (partitionGen S (n * s) t' h (twist d L α)) + (R.card : ℝ) / (L : ℝ) ^ d *
        (Real.log (partitionGen S (n * s) t' h (0 : Bond d L → ℝ)) -
          Real.log (partitionGen S (n * s) t' h (twist d L α))) := by
  classical
  let F : Finset (Torus d L) → ℝ := fun Q =>
    Zlim S t' h s γ n (twist d L α) (fun _ => lineSource Q y)
  set v : ℝ := Real.log (partitionGen S (n * s) t' h (0 : Bond d L → ℝ)) -
    Real.log (partitionGen S (n * s) t' h (twist d L α)) with hv
  obtain ⟨Q, ⟨hQpos, -⟩, htriv, hle⟩ := exists_trivial_maximizer
    (fun Q : Finset (Torus d L) => 0 < F Q ∧ ∀ x, x + unitVec 0 ∈ Q ↔ x ∈ Q)
    (fun Q => ∀ x x', x ∈ Q ↔ x' ∈ Q)
    (fun Q => Real.log (F Q) - (Q.card : ℝ) / (L : ℝ) ^ d * v)
    (fun Q => ∑ b, eqInd (setInd Q) b)
    (fun Q hQ hnt => by
      obtain ⟨hp, hQ0⟩ := hQ
      obtain ⟨x, l, hxl⟩ : ∃ x l, ¬(x + unitVec l ∈ Q ↔ x ∈ Q) := by
        by_contra hcon
        push Not at hcon
        refine hnt fun x x' => ?_
        rw [← setInd_eq_iff]
        exact eq_of_forall_bond (setInd Q) (fun x l => (setInd_eq_iff Q _ _).2 (hcon x l)) x x'
      have hl : l ≠ 0 := by
        rintro rfl
        exact hxl (hQ0 x)
      have key := Zlim_sq_le S hL hL4 ht' hs h γ n l (x l) (twist d L α) fun _ => lineSource Q y
      simp only [foldL_twist hl, foldR_twist hl, foldL_lineSource hl, foldR_lineSource hl] at key
      obtain ⟨p₁, p₂⟩ := pos_of_sq_le hp (Zlim_nonneg S t' h s γ n _ _)
        (Zlim_nonneg S t' h s γ n _ _) key
      refine ⟨pre (cellFoldL l (x l)) Q, pre (cellFoldR l (x l)) Q,
        ⟨p₁, fun z => ?_⟩, ⟨p₂, fun z => ?_⟩, ?_, ?_⟩
      · rw [mem_pre, mem_pre, cellFoldL_add hl.symm, hQ0]
      · rw [mem_pre, mem_pre, cellFoldR_add hl.symm, hQ0]
      · have h2 : 2 * Real.log (F Q) ≤ Real.log (F (pre (cellFoldL l (x l)) Q)) +
            Real.log (F (pre (cellFoldR l (x l)) Q)) := two_log_le hp p₁ p₂ key
        have h3 := card_pre_add hL l (x l) Q
        have h4 : ((pre (cellFoldL l (x l)) Q).card : ℝ) / (L : ℝ) ^ d * v +
            ((pre (cellFoldR l (x l)) Q).card : ℝ) / (L : ℝ) ^ d * v =
              2 * ((Q.card : ℝ) / (L : ℝ) ^ d * v) := by
          rw [← add_mul, ← add_div, h3]
          ring
        linarith
      · have h1 := eqInd_fold hL hL4 l (x l) (setInd Q)
        rw [setInd_pre, setInd_pre, h1.1, h1.2]
        refine count_lt hL (fun b => ?_) (isCut_self hL hL4 (x, l)) ?_
        · unfold eqInd
          split_ifs <;> norm_num
        · unfold eqInd bondEnd
          rw [ite_eq_right (fun e => hxl ((setInd_eq_iff Q _ _).1 e).symm)]
          norm_num) (φ := R) ⟨hpos, hR⟩
  suffices hfin : Real.log (F Q) - (Q.card : ℝ) / (L : ℝ) ^ d * v ≤
      Real.log (partitionGen S (n * s) t' h (twist d L α)) by
    have := hle.trans hfin
    simp only [F] at this
    linarith
  by_cases h0 : (0 : Torus d L) ∈ Q
  · have hQ : Q = Finset.univ := Finset.eq_univ_of_forall fun x => (htriv x 0).2 h0
    have hcard : (Q.card : ℝ) / (L : ℝ) ^ d = 1 := by
      have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
      rw [hQ, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
      exact div_self (pow_ne_zero _ hL0)
    have h1 : Real.log (F Q) ≤ Real.log (partitionGen S (n * s) t' h (0 : Bond d L → ℝ)) :=
      Real.log_le_log hQpos (Zlim_le_zero S hL hL4 ht' hs h γ n _ _)
    rw [hcard, hv]
    linarith
  · have hQ : Q = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => h0 ((htriv x 0).1 hx)
    have hF : F Q = partitionGen S (n * s) t' h (twist d L α) := by
      have h1 : (fun _ : Fin n => lineSource Q y) = 0 := by
        funext w b
        simp [hQ, lineSource]
      simp only [F]
      rw [h1]
      exact Zlim_zero S t' h γ n _
    rw [hF, hQ]
    simp

/-- **Lemma 12.3.** Sources on lines parallel to `e_1` are dominated up to a factor that contains
only the fraction of the lines with sources. `R` is a union of lines. -/
theorem Zlim_lines_le (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) {t' s : ℝ} (ht' : 0 < t')
    (hs : 0 < s) (h γ α : ℝ) (n : ℕ) (R : Finset (Torus d L))
    (hR : ∀ x, x + unitVec 0 ∈ R ↔ x ∈ R) (y : ZMod L → ℝ) :
    Zlim S t' h s γ n (twist d L α) (fun _ => lineSource R y) ≤
      partitionGen S (n * s) t' h (twist d L α) *
        (partitionGen S (n * s) t' h (0 : Bond d L → ℝ) /
          partitionGen S (n * s) t' h (twist d L α)) ^ ((R.card : ℝ) / (L : ℝ) ^ d) := by
  have hZα := partitionGen_pos S (n * s) t' h (twist d L α)
  have hZ0 := partitionGen_pos S (n * s) t' h (0 : Bond d L → ℝ)
  have hpow := Real.rpow_pos_of_pos (div_pos hZ0 hZα) ((R.card : ℝ) / (L : ℝ) ^ d)
  rcases (Zlim_nonneg S t' h s γ n (twist d L α) fun _ => lineSource R y).eq_or_lt with hz | hpos
  · rw [← hz]
    exact (mul_pos hZα hpow).le
  · rw [← Real.log_le_log_iff hpos (mul_pos hZα hpow), Real.log_mul hZα.ne' hpow.ne',
      Real.log_rpow (div_pos hZ0 hZα), Real.log_div hZ0.ne' hZα.ne']
    exact log_lines_le S hL hL4 ht' hs h γ α n R hR y hpos

end MeissnerFlux
