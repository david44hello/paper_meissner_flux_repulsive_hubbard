-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Engine
public import MeissnerFlux.Proofs.Signs

/-!
# The mirror map of the lattice model (Lemma 2.2)
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

open scoped Matrix

namespace Mir

variable {M : Type*} [Fintype M] [LinearOrder M] {W : Op M}

theorem map_mul_conj {n : Type*} [Fintype n] (X Y : Matrix n n ℂ) :
    (X * Y).map (starRingEnd ℂ) = X.map (starRingEnd ℂ) * Y.map (starRingEnd ℂ) :=
  Matrix.map_mul

theorem mul (hW : Wᴴ * W = 1) (X Y : Op M) : mirror W (X * Y) = mirror W X * mirror W Y := by
  unfold mirror
  rw [map_mul_conj]
  calc W * (X.map (starRingEnd ℂ) * Y.map (starRingEnd ℂ)) * Wᴴ
      = W * X.map (starRingEnd ℂ) * 1 * Y.map (starRingEnd ℂ) * Wᴴ := by
        simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by rw [← hW]; simp only [Matrix.mul_assoc]

theorem add (X Y : Op M) : mirror W (X + Y) = mirror W X + mirror W Y := by
  unfold mirror
  rw [Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul]

theorem zero : mirror W (0 : Op M) = 0 := by
  unfold mirror
  rw [Matrix.map_zero _ (map_zero _), Matrix.mul_zero, Matrix.zero_mul]

theorem smul (z : ℂ) (X : Op M) : mirror W (z • X) = (starRingEnd ℂ z) • mirror W X := by
  unfold mirror
  have : (z • X).map (starRingEnd ℂ) = (starRingEnd ℂ z) • X.map (starRingEnd ℂ) := by
    ext i j; simp
  rw [this, Matrix.mul_smul, Matrix.smul_mul]

theorem real_smul (r : ℝ) (X : Op M) : mirror W (r • X) = r • mirror W X := by
  have h : ∀ Y : Op M, r • Y = (r : ℂ) • Y := fun Y => by ext i j; simp
  rw [h, h, smul, Complex.conj_ofReal]

theorem sum {ι : Type*} (s : Finset ι) (g : ι → Op M) :
    mirror W (∑ i ∈ s, g i) = ∑ i ∈ s, mirror W (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add, ih]

theorem one (hW : Wᴴ * W = 1) : mirror W (1 : Op M) = 1 := by
  unfold mirror
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  exact mul_eq_one_comm.1 hW

theorem adjoint (X : Op M) : mirror W Xᴴ = (mirror W X)ᴴ := by
  unfold mirror
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2

theorem list_prod (hW : Wᴴ * W = 1) (l : List (Op M)) :
    mirror W l.prod = (l.map (mirror W)).prod := by
  induction l with
  | nil => simp [one hW]
  | cons a l ih => rw [List.prod_cons, mul hW, ih, List.map_cons, List.prod_cons]

theorem ann_eq (m : M) : mirror W (ann m) = W * ann m * Wᴴ := by
  unfold mirror
  rw [ann_map_conj]

end Mir

section Lattice

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- The reflection of a mode. -/
def reflMode (j : Fin d) (a : ZMod L) (m : Mode d L C) : Mode d L C :=
  ⟨refl j a m.cell, m.site, m.spin⟩

theorem reflMode_reflMode (j : Fin d) (a : ZMod L) (m : Mode d L C) :
    reflMode j a (reflMode j a m) = m := by
  simp [reflMode, refl_refl]

theorem isCar_mirror (j : Fin d) (a : ZMod L) (u : Mode d L C → ℂ)
    (hu : ∀ m, u m * starRingEnd ℂ (u m) = 1) :
    IsCar (fun m : Mode d L C => u m • cre (reflMode j a m)) := by
  have h := isCar_ann (M := Mode d L C)
  have hinj : ∀ m n : Mode d L C, reflMode j a m = reflMode j a n ↔ m = n := fun m n =>
    ⟨fun e => by rw [← reflMode_reflMode j a m, e, reflMode_reflMode], fun e => by rw [e]⟩
  constructor
  · intro m n
    have h1 := congrArg Matrix.conjTranspose (h.anti (reflMode j a n) (reflMode j a m))
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_zero] at h1
    change (u m • cre (reflMode j a m)) * (u n • cre (reflMode j a n)) +
      (u n • cre (reflMode j a n)) * (u m • cre (reflMode j a m)) = 0
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm (u n), ← smul_add]
    unfold cre
    rw [h1, smul_zero]
  · intro m n
    have h1 := h.mixed (reflMode j a n) (reflMode j a m)
    have e : (cre (reflMode j a n))ᴴ = ann (reflMode j a n) := Matrix.conjTranspose_conjTranspose _
    change (u m • cre (reflMode j a m)) * (u n • cre (reflMode j a n))ᴴ +
      (u n • cre (reflMode j a n))ᴴ * (u m • cre (reflMode j a m)) = if m = n then 1 else 0
    rw [Matrix.conjTranspose_smul, e, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, smul_smul, mul_comm (star (u n)), ← smul_add, add_comm]
    change (u m * star (u n)) • (ann _ * (ann _)ᴴ + (ann _)ᴴ * ann _) = _
    rw [h1]
    by_cases hmn : m = n
    · subst hmn
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have := hu m
      rw [starRingEnd_apply] at this
      rw [this, one_smul]
    · rw [ite_eq_right hmn, ite_eq_right (fun e => hmn ((hinj n m).1 e).symm), smul_zero]

/-- The coefficient `i τ_x κ_i` of the mirror map. -/
noncomputable def mirrorCoeff (S : CellData C) (τ : Torus d L → ℤˣ) (m : Mode d L C) : ℂ :=
  Complex.I * (((τ m.cell : ℤˣ) : ℤ) : ℂ) * ((S.kappa m.site : ℤ) : ℂ)

theorem unit_sq (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

theorem conj_unit (u : ℤˣ) : starRingEnd ℂ ((u : ℤ) : ℂ) = ((u : ℤ) : ℂ) := by simp

theorem mirrorCoeff_mul_conj (S : CellData C) (τ : Torus d L → ℤˣ) (m : Mode d L C) :
    mirrorCoeff S τ m * starRingEnd ℂ (mirrorCoeff S τ m) = 1 := by
  unfold mirrorCoeff
  rw [map_mul, map_mul, conj_unit, conj_unit, Complex.conj_I]
  linear_combination (-(Complex.I ^ 2) * ((S.kappa m.site : ℤ) : ℂ) * ((S.kappa m.site : ℤ) : ℂ)) *
    unit_sq (τ m.cell) - Complex.I ^ 2 * unit_sq (S.kappa m.site) - Complex.I_sq

/-- A unitary matrix `W` for which `X ↦ W X̄ Wᴴ` is the map `Θ` of the paper. -/
theorem exists_mirror (S : CellData C) (j : Fin d) (a : ZMod L) (τ : Torus d L → ℤˣ) :
    ∃ W : Op (Mode d L C), Wᴴ * W = 1 ∧
      ∀ m, mirror W (ann m) = mirrorCoeff S τ m • cre (reflMode j a m) := by
  obtain ⟨W, h1, -, h3⟩ := (isCar_ann (M := Mode d L C)).exists_unitary
    (isCar_mirror j a (mirrorCoeff S τ) (mirrorCoeff_mul_conj S τ)) (by simp) (by simp)
  exact ⟨W, h1, fun m => by rw [Mir.ann_eq]; exact h3 m⟩

end Lattice

end MeissnerFlux
