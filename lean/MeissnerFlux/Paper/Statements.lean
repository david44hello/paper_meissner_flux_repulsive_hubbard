-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Defs
public import MeissnerFlux.Proofs.Response
public import MeissnerFlux.Proofs.Final

/-!
# The main theorems of the paper

Theorems 1.1 to 1.5. The definitions are in `Defs.lean`. Theorem 11.1 is in `Theorem111.lean`.
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator Topology

/-- **Theorem 1.1.** Let `d ≥ 2`. For each system of the class, all even `L ≥ 4`, `β > 0`, `t' > 0`,
`h ≥ 0` and all wave vectors `q = 2π k / L` with `q_1 = 0`: `K_L(q) ≥ ρ_L ≥ 0`. -/
theorem theorem_1_1 {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] (S : CellData C)
    (hd : 2 ≤ d) (hL : 4 ≤ L) (hLeven : Even L) {β t' h : ℝ} (hβ : 0 < β) (ht' : 0 < t')
    (hh : 0 ≤ h) (k : Torus d L) (hk : k 0 = 0) :
    stiffness S d L β t' h ≤ response S β t' h k ∧ 0 ≤ stiffness S d L β t' h :=
  transverse_response S hL hLeven hβ k hk

/-- **Theorem 1.2 (a).** Let `d ≥ 2`, and let the signs `κ` of the sites, the coefficients `f` of the
pair field and a number `R` be given. There is `c > 0` such that for every system of the class with
these `κ` and `f` whose Hamiltonian of a cell has at most the norm `R`, and for all even `L ≥ 4`,
`β ≥ 1`, `0 < t' ≤ 1` and `0 ≤ h ≤ 1` the stiffness is at least `c t'² |M_{L,h}|³`. -/
theorem theorem_1_2_a {d : ℕ} [NeZero d] (hd : 2 ≤ d) {C : Type} [Fintype C] (κ : C → ℤˣ)
    (f : C → C → ℝ) (R : ℝ) :
    ∃ c > 0, ∀ S : CellData C, S.kappa = κ → S.f = f → cellNorm S ≤ R →
      ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L → ∀ β t' h : ℝ, 1 ≤ β → 0 < t' → t' ≤ 1 → 0 ≤ h →
        h ≤ 1 → c * t' ^ 2 * |orderParameter S d L β t' h| ^ 3 ≤ stiffness S d L β t' h :=
  stiffness_of_order hd κ f R

/-- **Theorem 1.2 (b).** Let `d ≥ 2`, `κ`, `f` and `R` be as in (a), and let `σ > 0`. There are `c > 0`
and `K > 0` such that the following holds without a field, for every system of the class with these
`κ` and `f` whose Hamiltonian of a cell has at most the norm `R`, for all even `L ≥ 4`,
`0 < t' ≤ 1` and `T = 1/β > 0`. If `⟨O²⟩ ≥ σ²` for the mean `O` of the pair fields, `L ≥ K`,
`K/N ≤ T ≤ 1` with `N = L^d`, and `T ≤ t'² L^(d-2)/K`, then the stiffness is at least `c t'²`. -/
theorem theorem_1_2_b {d : ℕ} [NeZero d] (hd : 2 ≤ d) {C : Type} [Fintype C] (κ : C → ℤˣ)
    (f : C → C → ℝ) (R : ℝ) (σ : ℝ) (hσ : 0 < σ) :
    ∃ c > 0, ∃ K : ℝ, 0 < K ∧ ∀ S : CellData C, S.kappa = κ → S.f = f → cellNorm S ≤ R →
      ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L → ∀ β t' : ℝ, 0 < β → 0 < t' → t' ≤ 1 →
        σ ^ 2 ≤ (gibbs β (hamiltonian S t' 0 (0 : Torus d L → ℝ))
          (meanField S d L * meanField S d L)).re →
        K ≤ L → K / cellCount d L ≤ 1 / β → 1 / β ≤ 1 → 1 / β ≤ t' ^ 2 * (L : ℝ) ^ (d - 2) / K →
          c * t' ^ 2 ≤ stiffness S d L β t' 0 :=
  stiffness_no_field hd κ f R σ hσ

/-- **Theorems 1.3, 1.4 and 1.5.** Let `d = 2` or `d = 3`, and `U = 2`. There are an even `m ≥ 4`,
`t₂ > 0` and `ν₀` for which the Hubbard cell has two ground states `o` and `p` with the properties
listed in `GoodCell`, and there are positive numbers `tmax`, `c`, `ϑ₀` and `K`. With the couplings
`u` and `K_1` of this cell the following holds for all `0 < t' ≤ tmax` and all `ν` with
`|ν - ν₀ + (d/2) K_1 t'²| ≤ (u d / 500) t'²`, equation (nuinterval).
* Theorem 1.3: the Meissner effect, that is `K_L(q) ≥ c t'²` for all wave vectors with `q_1 = 0`, in
  the ground state, and for `d = 3` without a field at all temperatures `K/L³ ≤ T ≤ ϑ₀ t'²` on every
  torus with even `L ≥ 4`, `L ≥ K`.
* Theorem 1.4: off-diagonal long-range order at `T = 0`, and for `d = 3` for `0 ≤ T ≤ ϑ₀ t'²`.
* Theorem 1.5: let `d = 3`, `L ≥ 4` even, `L ≥ K` and `0 ≤ T ≤ ϑ₀ t'²`. For all fluxes `θ` the free
  energy `F(θ)` has the period `π` up to `K t'² e^{-cL}`, and `F(θ) - F(0)` lies between
  `c t'² L dist(θ, πℤ)²` and `K t'² L dist(θ, πℤ)²`, up to the printed errors. -/
theorem theorem_1_3_1_4_1_5 (d : ℕ) [NeZero d] (hd : d = 2 ∨ d = 3) :
    ∃ (m : ℕ) (_ : NeZero m) (t₂ ν₀ : ℝ) (G : GoodCell (hubbard m t₂ 2 ν₀)) (tmax c ϑ₀ K : ℝ),
      Even m ∧ 4 ≤ m ∧ 0 < t₂ ∧ 0 < tmax ∧ 0 < c ∧ 0 < ϑ₀ ∧ 0 < K ∧
      ∀ t' : ℝ, 0 < t' → t' ≤ tmax → ∀ ν ∈ nuInterval ν₀ (-(d / 2) * G.K1) (G.u * d / 500) t',
        -- Theorem 1.3
        MeissnerGround d (hubbard m t₂ 2 ν) t' c ∧
        (d = 3 → MeissnerThermal (hubbard m t₂ 2 ν) t' c ϑ₀ K) ∧
        -- Theorem 1.4
        HasPairOrder d (hubbard m t₂ 2 ν) 0 t' c ∧
        (d = 3 → ∀ T : ℝ, 0 ≤ T → T ≤ ϑ₀ * t' ^ 2 → HasPairOrder d (hubbard m t₂ 2 ν) T t' c) ∧
        -- Theorem 1.5
        (d = 3 → ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → K ≤ L → ∀ T : ℝ, 0 ≤ T →
          T ≤ ϑ₀ * t' ^ 2 → ∀ θ : ℝ,
          |fluxEnergy (hubbard m t₂ 2 ν) 3 L T t' (θ + Real.pi) -
              fluxEnergy (hubbard m t₂ 2 ν) 3 L T t' θ| ≤ K * t' ^ 2 * Real.exp (-c * L) ∧
          c * t' ^ 2 * L * distPi θ ^ 2 -
              (if t' ^ 2 / (L : ℝ) ^ 3 ≤ T then K * t' ^ 2 * Real.exp (-c * L)
                else K * t' ^ 2 / (L : ℝ) ^ 3) ≤
            fluxEnergy (hubbard m t₂ 2 ν) 3 L T t' θ - fluxEnergy (hubbard m t₂ 2 ν) 3 L T t' 0 ∧
          fluxEnergy (hubbard m t₂ 2 ν) 3 L T t' θ - fluxEnergy (hubbard m t₂ 2 ν) 3 L T t' 0 ≤
            K * t' ^ 2 * L * distPi θ ^ 2 + K * t' ^ 2 * Real.exp (-c * L)) := by
  obtain ⟨m, hm, t₂, ν₀, hme, hm4, ht₂, ⟨G⟩⟩ := exists_goodCell
  obtain ⟨tmax, c, ϑ₀, K, h1, h2, h3, h4, h⟩ := hubbard_theorems G hd
  refine ⟨m, hm, t₂, ν₀, G, tmax, c, ϑ₀, K, hme, hm4, ht₂, h1, h2, h3, h4, fun t' ht ht1 ν hν => ?_⟩
  have e : hubbard m t₂ 2 ν = (hubbard m t₂ 2 ν₀).shift (ν - ν₀) := by
    rw [← hubbard_shift, add_sub_cancel]
  rw [e]
  refine h t' (ν - ν₀) ht ht1 (le_of_eq_of_le ?_ hν)
  congr 1
  ring

end MeissnerFlux
