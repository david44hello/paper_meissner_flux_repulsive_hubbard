-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Spin
public import MeissnerFlux.Proofs.SpinGaussCut

/-!
# Gaussian domination for the effective spin model (Dyson, Lieb and Simon)
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix ComplexOrder

/-- The lowest eigenvalue is smallest if all numbers on the bonds are zero. -/
private theorem groundEnergy_zero_le {d L : ℕ} [NeZero d] [NeZero L] (hL : Even L) (hL4 : 4 ≤ L)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (ζ : ℝ) (h : Bond d L → ℝ) :
    SpinGauss.groundEnergy (SpinGauss.spinGen Δ ζ (0 : Bond d L → ℝ)) ≤
      SpinGauss.groundEnergy (SpinGauss.spinGen Δ ζ h) := by
  classical
  let ψ₀ : Code d L := fun b => some (b, true)
  have hψ₀ : Code.pot h ψ₀ = h := by
    funext b
    simp [ψ₀, Code.pot]
  obtain ⟨ψ, -, htriv, hle⟩ := exists_trivial_maximizer (fun _ : Code d L => True)
    (fun ψ => Code.pot h ψ = 0)
    (fun ψ => -SpinGauss.groundEnergy (SpinGauss.spinGen Δ ζ (Code.pot h ψ)))
    (fun ψ => ∑ b, zeroInd (Code.pot h ψ) b) (fun ψ _ hψ => by
      obtain ⟨b₀, hb₀⟩ : ∃ b, Code.pot h ψ b ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hψ (funext hcon)
      obtain ⟨ψ₁, h₁⟩ := exists_code_foldL h b₀.2 (b₀.1 b₀.2) ψ
      obtain ⟨ψ₂, h₂⟩ := exists_code_foldR h b₀.2 (b₀.1 b₀.2) ψ
      refine ⟨ψ₁, ψ₂, trivial, trivial, ?_, ?_⟩
      · rw [h₁, h₂]
        linarith [SpinGauss.groundEnergy_fold hL b₀.2 (b₀.1 b₀.2) hL4 hΔ ζ (Code.pot h ψ)]
      · rw [h₁, h₂, zeroInd_foldL, zeroInd_foldR]
        refine count_lt hL (fun b => ?_) (isCut_self hL hL4 b₀) ?_
        · unfold zeroInd
          split_ifs <;> norm_num
        · unfold zeroInd
          rw [ite_eq_right hb₀]
          norm_num) (φ := ψ₀) trivial
  rw [hψ₀, htriv] at hle
  exact neg_le_neg_iff.1 hle

/-- **Gaussian domination.** For real numbers `h_b` on the bonds the ground state energy does not
become lower if `S^x_x - S^x_y` is replaced by `S^x_x - S^x_y - h_b` in the squares that are hidden
in the interaction. -/
theorem spin_gaussian_domination {d L : ℕ} [NeZero d] [NeZero L] (hL : Even L) (hL4 : 4 ≤ L)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (ζ : ℝ) (h : Torus d L → Fin d → ℝ) :
    sInf (spectrum ℝ (spinHam d L Δ ζ)) ≤
      sInf (spectrum ℝ (spinHam d L Δ ζ + ∑ x : Torus d L, ∑ j : Fin d,
        (((h x j ^ 2 / 2 : ℝ) : ℂ) • (1 : SpinOp d L) -
          (h x j : ℂ) • (spinX x - spinX (x + unitVec j))))) := by
  rw [SpinGauss.spinHam_add_eq, SpinGauss.spinHam_eq,
    SpinGauss.sInf_spectrum_eq (SpinGauss.spinGen_isHermitian _ _ _),
    SpinGauss.sInf_spectrum_eq (SpinGauss.spinGen_isHermitian _ _ _)]
  exact groundEnergy_zero_le hL hL4 hΔ ζ _

end MeissnerFlux
