-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.LatticeOps
public import MeissnerFlux.Proofs.LawPlane

/-!
# The positive law of the electrons that cross a plane (Sections 4.3 and 12.6)
-/

@[expose] public section

namespace MeissnerFlux

open Law
open scoped Matrix Matrix.Norms.L2Operator

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- The flux `θ` on the bonds from the layer `x_1 = a` to the layer `x_1 = a + 1`. -/
def planeTwist (a : ZMod L) (θ : ℝ) : Bond d L → ℝ := fun b => if b.2 = 0 ∧ b.1 0 = a then θ else 0

/-- The gauge transformation with the angle `θ / L` for each layer after the layer `a`. -/
private theorem twist_add_gauge (θ : ℝ) (a : ZMod L) :
    (fun b : Bond d L => twist d L (θ / L) b + θ / L * ((b.1 0 - a - 1).val : ℝ) -
      θ / L * ((bondEnd b 0 - a - 1).val : ℝ)) = planeTwist a θ := by
  funext b
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  unfold twist planeTwist bondEnd
  by_cases hb : b.2 = 0
  · have h1 : (b.1 + unitVec b.2 : Torus d L) 0 - a - 1 = b.1 0 - a := by
      simp [hb, unitVec]
      ring
    rw [h1, ite_eq_left hb]
    by_cases hx : b.1 0 = a
    · have h2 : (((-1 : ZMod L).val : ℕ) : ℝ) + 1 = L := by
        rw [← Nat.cast_add_one, val_neg_one_add_one]
      rw [ite_eq_left ⟨hb, hx⟩, hx, sub_self, zero_sub, ZMod.val_zero, Nat.cast_zero, mul_zero,
        sub_zero]
      calc θ / L + θ / L * ((-1 : ZMod L).val : ℝ) = θ / L * (((-1 : ZMod L).val : ℝ) + 1) := by ring
        _ = θ := by rw [h2, div_mul_cancel₀ _ hL0]
    · have h2 : (((b.1 0 - a - 1).val : ℕ) : ℝ) + 1 = (b.1 0 - a).val := by
        exact_mod_cast val_sub_one_add_one (sub_ne_zero.2 hx)
      rw [ite_eq_right (fun h => hx h.2), ← h2]
      ring
  · have h1 : (b.1 + unitVec b.2 : Torus d L) 0 = b.1 0 := by
      simp [unitVec, Ne.symm hb]
    rw [h1, ite_eq_right hb, ite_eq_right (fun h => hb h.1)]
    ring

/-- A gauge transformation moves the uniform twist `θ / L` to one plane. -/
theorem exists_gauge (S : CellData C) (hL : 2 ≤ L) (t' θ : ℝ) (a : ZMod L) :
    ∃ U : Op (Mode d L C), Uᴴ * U = 1 ∧
      U * hamTwist S d L t' (θ / L) * Uᴴ = hamGen S t' 0 (planeTwist a θ) ∧
      ∀ m : Mode d L C, U * ann m * Uᴴ =
        Complex.exp (-(Complex.I * (θ / L * (m.cell 0 - a - 1).val : ℝ))) • ann m := by
  refine ⟨gaugeOp fun m : Mode d L C => θ / L * ((m.cell 0 - a - 1).val : ℝ), gaugeOp_unitary _, ?_,
    fun m => gaugeOp_ann _ m⟩
  rw [← twist_add_gauge θ a]
  exact gaugeOp_hamGen S t' (fun x : Torus d L => θ / L * ((x 0 - a - 1).val : ℝ))
    (twist d L (θ / L))

/-- The quotient `z(θ)` of the partition functions with and without the flux. -/
noncomputable def fluxRatio (S : CellData C) (d L : ℕ) [NeZero d] [NeZero L] (β t' θ : ℝ) : ℝ :=
  partitionGen S β t' 0 (twist d L (θ / L)) / partitionGen S β t' 0 (0 : Bond d L → ℝ)

theorem fluxRatio_pos (S : CellData C) (β t' θ : ℝ) : 0 < fluxRatio S d L β t' θ :=
  div_pos (partitionGen_pos S β t' 0 _) (partitionGen_pos S β t' 0 _)

theorem fluxRatio_le_one (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) (β t' θ : ℝ) :
    fluxRatio S d L β t' θ ≤ 1 :=
  (div_le_one (partitionGen_pos S β t' 0 _)).2 (partitionGen_le_zero S hL hL4 β t' 0 _)

omit [NeZero L] in
private theorem planeTwist_zero (a : ZMod L) : planeTwist a 0 = (0 : Bond d L → ℝ) := by
  funext b
  simp [planeTwist]

/-- The quotient of the partition functions, with the flux on one plane. -/
private theorem fluxRatio_eq (S : CellData C) (hL : 2 ≤ L) (β t' θ : ℝ) (a : ZMod L) :
    fluxRatio S d L β t' θ = partitionGen S β t' 0 (planeTwist (d := d) a θ) /
      partitionGen S β t' 0 (planeTwist (d := d) a 0) := by
  obtain ⟨U, hU, hH, -⟩ := exists_gauge (d := d) S hL t' θ a
  have h : partitionGen S β t' 0 (planeTwist (d := d) a θ) =
      partitionGen S β t' 0 (twist d L (θ / L)) := by
    unfold partitionGen
    rw [← hH, ← Matrix.smul_mul, ← Matrix.mul_smul, trace_exp_conj hU]
    rfl
  rw [h, planeTwist_zero]
  rfl

/-- Equation (doubling): `z` is the characteristic function of an integer valued random number. -/
theorem fluxRatio_doubling (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) {β t' : ℝ} (hβ : 0 < β)
    (ht' : 0 < t') (θ : ℝ) :
    1 - fluxRatio S d L β t' (2 * θ) ≤ 4 * (1 - fluxRatio S d L β t' θ) := by
  have hpos := partitionGen_pos S β t' 0 (planeTwist (d := d) (0 : ZMod L) 0)
  have h := (plane_law (d := d) S hL hL4 β t' 0 0 (Or.inl rfl) (F := planeTwist 0)
    (fun _ _ => rfl) (one_mem _) (by rw [IsEvenOp, Matrix.mul_one, parity_mul_parity]) θ).1
  rw [fluxRatio_eq S (by omega) β t' (2 * θ) 0, fluxRatio_eq S (by omega) β t' θ 0]
  have h1 : ∀ z : ℝ, 1 - z / partitionGen S β t' 0 (planeTwist (d := d) (0 : ZMod L) 0) =
      (partitionGen S β t' 0 (planeTwist (d := d) (0 : ZMod L) 0) - z) /
        partitionGen S β t' 0 (planeTwist (d := d) (0 : ZMod L) 0) := fun z => by
    rw [sub_div, div_self hpos.ne']
  rw [h1, h1, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hpos.le

/-- Step 2 of Section 4.3: the flux on the plane next to `x_1 = a` changes the mean values of
operators of one of the two halves only a little, if `z(θ)` is close to one. -/
theorem gibbs_planeTwist_sub_le (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) {β t' : ℝ}
    (hβ : 0 < β) (ht' : 0 < t') (θ : ℝ) (a : ZMod L) (hz : 1 / 2 ≤ fluxRatio S d L β t' θ)
    {X : Op (Mode d L C)} (hX : IsEvenOp X)
    (hXa : X ∈ modeAlg (cellModes C (leftHalf 0 a)) ∨ X ∈ modeAlg (cellModes C (leftHalf 0 a)ᶜ)) :
    ‖gibbs β (hamGen S t' 0 (planeTwist a θ)) X - gibbs β (hamGen S t' 0 (0 : Bond d L → ℝ)) X‖ ≤
      4 * Real.sqrt (1 - fluxRatio S d L β t' θ) * ‖X‖ := by
  rw [fluxRatio_eq S (by omega) β t' θ a, ← planeTwist_zero a]
  rcases hXa with hXa | hXa
  · exact gibbs_plane_sub_le S hL hL4 β t' a a (Or.inl rfl) (F := planeTwist a)
      (fun _ _ => rfl) hXa hX θ
  · rw [leftHalf_compl hL] at hXa
    refine gibbs_plane_sub_le S hL hL4 β t' a (a + ((L / 2 : ℕ) : ZMod L)) (Or.inr ?_)
      (F := planeTwist a) (fun _ _ => rfl) hXa hX θ
    rw [add_assoc, natCast_half_add_half hL, add_zero]

end MeissnerFlux
