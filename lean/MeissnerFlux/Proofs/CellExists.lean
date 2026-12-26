-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.Ring
public import MeissnerFlux.Proofs.CellExistsLimit

/-!
# A cell of many weakly coupled rings is good (Section 5 and Lemma 7.3)

The proof uses one ring (`RingData`) and is split into the files `CellExists*`:
`Tens`, `Model` (the cell as a product of rings), `Pert`, `Spin`, `Eff`, `Second`, `Cell` (the second
order in the hopping between the rings), `Ground`, `State` (the two ground states), `TwoPoint`,
`Limit` (the couplings for a weak hopping). Here the parts are put together.
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
open MeasureTheory Filter

namespace CellRing

section Assembly

variable {m : ℕ} [NeZero m] {ν : ℝ} (R : RingData ν)

theorem GK_eq_sum : GK m R = ∑ η : Conf m, proj1 (Ph R η) := by
  ext s t
  rw [← JK_mul, Matrix.mul_apply, Matrix.sum_apply]
  rfl

/-- The numbers `K_{rs}` of one ring. -/
noncomputable def kk (r s : Bool) : ℝ := ∫ τ in Set.Ioi (0 : ℝ), kI R r s τ

theorem integral_kI (A B D M : ℝ) : ∫ τ in Set.Ioi (0 : ℝ),
    M * (A * kI R true true τ + B * kI R true false τ + D * kI R false false τ) =
      M * (A * kk R true true + B * kk R true false + D * kk R false false) := by
  have h1 := (integrableOn_kI R true true).const_mul A
  have h2 := (integrableOn_kI R true false).const_mul B
  have h3 := (integrableOn_kI R false false).const_mul D
  rw [integral_const_mul]
  congr 1
  refine (integral_add (h1.add h2) h3).trans ?_
  refine congrArg₂ _ ((integral_add h1 h2).trans ?_) (integral_const_mul _ _)
  exact congrArg₂ _ (integral_const_mul _ _) (integral_const_mul _ _)

variable {V : Matrix (KIdx m) (Finset (Mode 0 1 (HSite m))) ℂ} (hV : IsUni V)
  (hVa : ∀ M, conjHom V hV (cellAnn M) = ann M)
include hVa

theorem po_conj_GK : po (Mode 0 1 (HSite m)) * conjHom V hV (GK m R) = 0 := by
  rw [GK_eq_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun η _ => ?_
  rw [conjHom_proj1]
  refine mul_proj1 _ _ (po_mulVec_even ?_)
  refine parity_mulVec_of_num (k := ∑ a, kn (η a)) ?_ ?_
  · refine Finset.even_sum _ fun a _ => ?_
    cases η a
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
  · rw [← conjHom_NK hV hVa, conjHom_mulVec, NK_Ph, Matrix.mulVec_smul]

/-- A Hamiltonian close to the one of the rings has a gap on the odd states. -/
theorem odd_gap_of_close {h : CellOp (HSite m)} (hh : h.IsHermitian)
    (hpar : parity (Mode 0 1 (HSite m)) * h = h * parity (Mode 0 1 (HSite m)))
    (hclose : ‖h - conjHom V hV (HK m R)‖ ≤ R.g₀ / 2) :
    (R.g₀ / 2) • po (Mode 0 1 (HSite m)) ≤ h * po (Mode 0 1 (HSite m)) := by
  have h1 := conjHom_mono V hV (HK_gap m R)
  rw [conjHom_real_smul, map_sub, conjHom_one] at h1
  have hsa : IsSelfAdjoint (conjHom V hV (HK m R) - h) :=
    Matrix.IsHermitian.sub (conjHom_isHermitian V hV (HK_isHermitian m R)) hh
  have h2 := hsa.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one, norm_sub_rev] at h2
  have h3 : conjHom V hV (HK m R) - h ≤ (R.g₀ / 2) • 1 :=
    h2.trans (smul_le_smul_of_nonneg_right hclose zero_le_one)
  have h4 : R.g₀ • (1 - conjHom V hV (GK m R)) - (R.g₀ / 2) • (1 : CellOp (HSite m)) ≤ h := by
    rw [← sub_nonneg] at h1 h3 ⊢
    refine (add_nonneg h1 h3).trans_eq ?_
    abel
  have h5 := odd_gap hpar (po_conj_GK R hV hVa) h4
  have h6 : R.g₀ - R.g₀ / 2 = R.g₀ / 2 := by ring
  rwa [h6] at h5

end Assembly

/-- A ring with the properties of `RingData` gives a good cell. -/
theorem exists_goodCell_of_ring {ν : ℝ} (R : RingData ν) : ∃ (m : ℕ) (_ : NeZero m) (t₂ ν₀ : ℝ),
    Even m ∧ 4 ≤ m ∧ 0 < t₂ ∧ Nonempty (GoodCell (hubbard m t₂ 2 ν₀)) := by
  -- the number of rings
  set z : ℝ := kk R true true - 2 * kk R true false + kk R false false with hz
  have hu := uu_pos R
  obtain ⟨n, hn⟩ := exists_nat_gt (z / (2 * uu R / 25))
  set m : ℕ := 2 * (n + 2) with hm
  have hm4 : 4 ≤ m := by omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hNe : NeZero m := ⟨by omega⟩
  have hzm : z / m < 2 * uu R / 25 := by
    rw [div_lt_iff₀ (by positivity)] at hn
    rw [div_lt_iff₀ hmpos]
    have h1 : (n : ℝ) ≤ m := by exact_mod_cast (by omega : n ≤ m)
    have h2 : (n : ℝ) * (2 * uu R / 25) ≤ m * (2 * uu R / 25) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  obtain ⟨V, hV, hVa⟩ := exists_cellUnitary m
  obtain ⟨K, hK, hstates⟩ := exists_states R hV hVa hm4
  -- a sequence of cells
  have hg₀ := R.g₀_pos
  set ε : ℕ → ℝ := fun k => R.g₀ / (2 * K) / ((k : ℝ) + 1) with hε
  have hεpos : ∀ k, 0 < ε k := fun k => by positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (R.g₀ / (2 * K))
    rw [mul_zero] at h1
    refine h1.congr fun k => ?_
    rw [hε]
    ring
  have hεle : ∀ k, K * ε k ≤ R.g₀ / 2 := by
    intro k
    have h1 : ε k ≤ R.g₀ / (2 * K) := by
      refine div_le_self (by positivity) ?_
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    calc K * ε k ≤ K * (R.g₀ / (2 * K)) := mul_le_mul_of_nonneg_left h1 hK.le
      _ = R.g₀ / 2 := by field_simp
  choose t ht ν₀ E g o p hg ho1 hp1 ho2 hp2 ho3 hp3 hgap hoc hpc hclose using
    fun k : ℕ => hstates (ε k) (hεpos k)
  set h : ℕ → CellOp (HSite m) := fun k =>
    cellMatrix (hubbard m (t k) 2 (ν₀ k)) - (E k : ℂ) • 1 with hh
  have hh' : ∀ k, h k = cellMatrix (hubbard m (t k) 2 (ν₀ k)) - E k • 1 := fun k => by
    rw [hh, ← Complex.coe_smul]
  have hherm : ∀ k, (h k).IsHermitian := fun k => by
    refine Matrix.IsHermitian.sub (hubbard m (t k) 2 (ν₀ k)).ham_selfAdjoint ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have hpar : ∀ k, parity (Mode 0 1 (HSite m)) * h k = h k * parity (Mode 0 1 (HSite m)) := by
    intro k
    refine parity_comm_of_num ?_
    rw [hh, Matrix.sub_mul, Matrix.mul_sub, cellMatrix_comm, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
  have hclose' : ∀ k, ‖h k - conjHom V hV (HK m R)‖ ≤ K * ε k := fun k => by
    rw [hh']
    exact hclose k
  have H : OpSeq (conjHom V hV (HK m R)) h (R.g₀ / 2) :=
    { pos := by positivity
      herm := hherm
      real := fun k => by
        rw [hh']
        exact real_sub (cellMatrix_real _) (real_smul' real_one _)
      par := hpar
      gap := fun k => odd_gap_of_close R hV hVa (hherm k) (hpar k) ((hclose' k).trans (hεle k))
      lim := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun k => norm_nonneg _) hclose' ?_
        simpa using hεlim.const_mul K }
  have ho : VecSeq (Vᴴ *ᵥ fo R m) o :=
    { unit := fun k => by rw [cv_dot_self, ho1, Complex.ofReal_one]
      even := fun k => parity_mulVec_of_num (k := 4 * m) ⟨2 * m, by ring⟩ (ho2 k)
      lim := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun k => norm_nonneg _) hoc hεlim }
  have hp : VecSeq (Vᴴ *ᵥ fp R m) p :=
    { unit := fun k => by rw [cv_dot_self, hp1, Complex.ofReal_one]
      even := fun k => parity_mulVec_of_num (k := 4 * m - 2) ⟨2 * m - 1, by omega⟩ (hp2 k)
      lim := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun k => norm_nonneg _) hpc hεlim }
  -- the limits of the couplings
  have hulim : Tendsto (fun k => coupU (h k) (o k) (p k)) atTop (𝓝 (uu R)) := by
    have h1 := H.coupU_tendsto ho hp
    simp only [limit_u R hV hVa] at h1
    exact h1
  have hcoefO : ∀ (τ : ℝ) (a' a : ZMod m) (j' j : RMode) (b' b : Bool),
      star (fo R m) ⬝ᵥ (tp R τ a' a j' j b' b *ᵥ fo R m) = if a' = a then
        ((0 : ℝ) : ℂ) * mx R τ j' j b' b true true + ((1 : ℝ) : ℂ) * mx R τ j' j b' b false false
          else 0 := by
    intro τ a' a j' j b' b
    rw [tp_oo]
    split_ifs
    · push_cast
      ring
    · rfl
  have hcoefP : ∀ (τ : ℝ) (a' a : ZMod m) (j' j : RMode) (b' b : Bool),
      star (fp R m) ⬝ᵥ (tp R τ a' a j' j b' b *ᵥ fp R m) = if a' = a then
        (((m : ℝ)⁻¹ : ℝ) : ℂ) * mx R τ j' j b' b true true +
          (((m : ℝ)⁻¹ * ((m : ℝ) - 1) : ℝ) : ℂ) * mx R τ j' j b' b false false else 0 := by
    intro τ a' a j' j b' b
    rw [tp_pp]
    split_ifs
    · push_cast
      ring
    · rw [mul_zero]
  have hKoo := H.coupK_tendsto ho ho
  have hKpp := H.coupK_tendsto hp hp
  have hKop := H.coupK_tendsto ho hp
  simp only [fun τ => limit_k R hV hVa τ (hcoefO τ) (hcoefO τ), integral_kI] at hKoo
  simp only [fun τ => limit_k R hV hVa τ (hcoefP τ) (hcoefP τ), integral_kI] at hKpp
  simp only [fun τ => limit_k R hV hVa τ (hcoefO τ) (hcoefP τ), integral_kI] at hKop
  have hklim : Tendsto (fun k => coupK (h k) (o k) (o k) + coupK (h k) (p k) (p k) -
      2 * coupK (h k) (o k) (p k) - 2 * coupU (h k) (o k) (p k) / 25) atTop
      (𝓝 (z / m - 2 * uu R / 25)) := by
    have h1 := (((hKoo.add hKpp).sub (hKop.const_mul 2)).sub ((hulim.const_mul 2).div_const 25))
    convert h1 using 2
    rw [hz]
    field_simp
    ring
  -- the pair operator
  set P : CellOp (HSite m) := conjHom V hV (lift 1 (cellPair (hubbard 1 0 2 ν))) with hP
  have hplim := tendsto_normSq ho.lim hp.lim (tendsto_const_nhds (x := P) (f := atTop))
  have hppos : 0 < ‖star (Vᴴ *ᵥ fp R m) ⬝ᵥ (P *ᵥ (Vᴴ *ᵥ fo R m))‖ ^ 2 := by
    have h1 : star (Vᴴ *ᵥ fp R m) ⬝ᵥ (P *ᵥ (Vᴴ *ᵥ fo R m)) =
        ((√m)⁻¹ : ℂ) * me R true (cellPair (hubbard 1 0 2 ν)) false := by
      rw [hP, conjHom_mulVec, tr_dot V hV, pair_po R]
    have h2 : me R true (cellPair (hubbard 1 0 2 ν)) false ≠ 0 := by
      rw [me_eq_matElt]
      exact R.pair_ne_zero
    have h3 : ((√m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hmpos).ne'
    have h4 : star (Vᴴ *ᵥ fp R m) ⬝ᵥ (P *ᵥ (Vᴴ *ᵥ fo R m)) ≠ 0 := by
      rw [h1]
      exact mul_ne_zero (inv_ne_zero h3) h2
    exact pow_pos (norm_pos_iff.2 h4) 2
  -- one member of the sequence is good
  have hev1 := hulim.eventually (lt_mem_nhds hu)
  have hev2 := hklim.eventually (gt_mem_nhds (sub_neg.2 hzm))
  have hev3 := hplim.eventually (lt_mem_nhds hppos)
  obtain ⟨k, hk1, hk2, hk3⟩ := (hev1.and (hev2.and hev3)).exists
  have hcard : Fintype.card (HSite m) = 4 * m := card_hSite
  refine ⟨m, hNe, t k, ν₀ k, ⟨n + 2, by omega⟩, hm4, ht k, ⟨?_⟩⟩
  exact
    { o := o k
      p := p k
      E₀ := E k
      g₀ := g k
      g₀_pos := hg k
      even_card := by rw [hcard]; exact ⟨2 * m, by ring⟩
      two_le_card := by rw [hcard]; omega
      o_unit := ho1 k
      p_unit := hp1 k
      o_num := by rw [hcard]; exact ho2 k
      p_num := by
        have h1 : ((4 * m - 2 : ℕ) : ℂ) = ((4 * m : ℕ) : ℂ) - 2 := by
          rw [Nat.cast_sub (by omega)]
          norm_num
        rw [hcard, ← h1]
        exact hp2 k
      o_eigen := ho3 k
      p_eigen := hp3 k
      gap := by
        have h1 := Matrix.le_iff.1 (hgap k)
        rw [ketBra_eq, ketBra_eq, sub_sub (1 : CellOp (HSite m)), Complex.coe_smul (g k),
          Complex.coe_smul (E k)]
        exact h1
      pair_ne_zero := by
        have h1 : cellPair (hubbard m (t k) 2 (ν₀ k)) = P :=
          (conjHom_pair hV hVa (t k) 0 2 (ν₀ k) ν).symm
        rw [h1, matElt_eq]
        intro h2
        rw [h2] at hk3
        simp at hk3
      u_pos := hk1
      kz_le := by
        have h1 : coupK (h k) (o k) (o k) + coupK (h k) (p k) (p k) -
            2 * coupK (h k) (o k) (p k) ≤ 2 * coupU (h k) (o k) (p k) / 25 := by linarith
        exact h1 }

end CellRing

/-- **Lemma 5.3, Corollary 5.4 and Lemma 7.3.** For `U = 2` there are an even number `m ≥ 4` of
rings, a hopping `t₂ > 0` between them, and an energy `ν₀` of the sites for which the cell is
good. -/
theorem exists_goodCell : ∃ (m : ℕ) (_ : NeZero m) (t₂ ν₀ : ℝ), Even m ∧ 4 ≤ m ∧ 0 < t₂ ∧
    Nonempty (GoodCell (hubbard m t₂ 2 ν₀)) := by
  obtain ⟨_, ⟨R⟩⟩ := exists_ringData
  exact CellRing.exists_goodCell_of_ring R

end MeissnerFlux
