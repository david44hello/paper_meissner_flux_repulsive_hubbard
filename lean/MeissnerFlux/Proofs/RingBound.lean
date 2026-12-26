-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.RingMatrix

/-!
# Lower bounds for the energies of the ring

The certificate shows that the Hamiltonian is at least `bound s / 32` in each sector, on the
vectors that are orthogonal to the two approximate ground states.
-/

@[expose] public section

namespace MeissnerFlux.RingModel

open scoped Matrix

/-- A symmetric and diagonally dominant matrix is positive. -/
theorem form_nonneg_of_dominant {n : Type*} [Fintype n] [DecidableEq n] {r : n → n → ℝ}
    (hsymm : ∀ s t, r s t = r t s) (hdom : ∀ s, ∑ t, |r s t| ≤ 2 * r s s) (x : n → ℝ) :
    0 ≤ ∑ s, ∑ t, r s t * (x s * x t) := by
  have hterm : ∀ s t, (if t = s then 2 * r s s * x s ^ 2 else 0) -
      (|r s t| * x s ^ 2 + |r s t| * x t ^ 2) / 2 ≤ r s t * (x s * x t) := by
    intro s t
    have hx : -(|r s t| * (x s ^ 2 + x t ^ 2) / 2) ≤ r s t * (x s * x t) := by
      have h1 : |r s t * (x s * x t)| ≤ |r s t| * ((x s ^ 2 + x t ^ 2) / 2) := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;>
          nlinarith [sq_nonneg (x s + x t), sq_nonneg (x s - x t)]
      have h2 := (abs_le.1 h1).1
      linarith
    split_ifs with hts
    · subst hts
      have hnonneg : 0 ≤ r t t := by
        have h1 := hdom t
        have h2 : 0 ≤ ∑ u, |r t u| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      rw [abs_of_nonneg hnonneg]
      nlinarith
    · linarith
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
    Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hterm s t
  refine le_trans ?_ hsum
  simp only [Finset.sum_sub_distrib, add_div, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have hswap : ∑ s, ∑ t, |r s t| * x t ^ 2 / 2 = ∑ s, ∑ t, |r s t| * x s ^ 2 / 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [hsymm t s]
  rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun s _ => ?_
  have hrow : ∑ t, |r s t| * x s ^ 2 / 2 = (∑ t, |r s t|) * x s ^ 2 / 2 := by
    rw [Finset.sum_mul, Finset.sum_div]
  rw [hrow]
  nlinarith [hdom s, sq_nonneg (x s), mul_le_mul_of_nonneg_right (hdom s) (sq_nonneg (x s))]

/-! ### Sums over the pairs of basis vectors in the same sector -/

theorem sum_same_sector (s : Conf) (g : Conf → ℝ) :
    ∑ t, (if sector t = sector s then g t else 0) = ((states (sector s)).map g).sum := by
  rw [← List.sum_toFinset _ (states_nodup _ (sector_lt s)), ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun t => ?_) fun _ _ => rfl
  rw [Finset.mem_filter, List.mem_toFinset]
  refine ⟨fun ht => ht.2 ▸ mem_states t, fun ht => ⟨Finset.mem_univ _, ?_⟩⟩
  exact sector_of_mem _ (sector_lt s) t ht

/-- The square of a linear form in each sector. -/
theorem sum_sq_sector (g x : Conf → ℝ) :
    ∑ s, ∑ t, (if sector t = sector s then g s * g t else 0) * (x s * x t) =
      ∑ k ∈ Finset.range 25, (∑ s, if sector s = k then g s * x s else 0) ^ 2 := by
  have hright : ∀ k ∈ Finset.range 25, (∑ s, if sector s = k then g s * x s else 0) ^ 2 =
      ∑ s, ∑ t, (if sector s = k then (if sector t = k then g s * x s * (g t * x t) else 0)
        else 0) := by
    intro k _
    rw [pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hright]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (sector_lt s))]
  split_ifs
  · ring
  · ring

theorem dot_eq_sum : ∀ (l m : List ℤ) (d : ℕ), l.length ≤ d →
    dot l m = ∑ i ∈ Finset.range d, l.getD i 0 * m.getD i 0
  | [], m, d, _ => by simp [dot]
  | a :: l, [], d, _ => by simp [dot]
  | a :: l, b :: m, 0, h => by simp at h
  | a :: l, b :: m, d + 1, h => by
    rw [dot, dot_eq_sum l m d (by simpa using h), Finset.sum_range_succ', add_comm]
    simp

theorem length_lower : ∀ s, (lower s).length ≤ 36 := by decide +kernel

theorem sum_dot_nonneg (x : Conf → ℝ) :
    0 ≤ ∑ s, ∑ t, (if sector t = sector s then (dot (lower s) (lower t) : ℝ) else 0) *
      (x s * x t) := by
  have hdot : ∀ s t, (if sector t = sector s then (dot (lower s) (lower t) : ℝ) else 0) *
      (x s * x t) = ∑ i ∈ Finset.range 36, (if sector t = sector s then
        (((lower s).getD i 0 : ℤ) : ℝ) * (((lower t).getD i 0 : ℤ) : ℝ) else 0) *
          (x s * x t) := by
    intro s t
    rw [← Finset.sum_mul]
    congr 1
    split_ifs
    · rw [dot_eq_sum _ _ 36 (length_lower s)]
      push_cast
      rfl
    · simp
  have hswap : ∑ s, ∑ t, ∑ i ∈ Finset.range 36, (if sector t = sector s then
        (((lower s).getD i 0 : ℤ) : ℝ) * (((lower t).getD i 0 : ℤ) : ℝ) else 0) *
          (x s * x t) = ∑ i ∈ Finset.range 36, ∑ s, ∑ t, (if sector t = sector s then
        (((lower s).getD i 0 : ℤ) : ℝ) * (((lower t).getD i 0 : ℤ) : ℝ) else 0) *
          (x s * x t) := by
    exact (Finset.sum_congr rfl fun s _ => Finset.sum_comm).trans Finset.sum_comm
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => hdot s t, hswap]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [sum_sq_sector (fun s => (((lower s).getD i 0 : ℤ) : ℝ)) x]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **The lower bound for the energies.** -/
theorem form_ge {x : Conf → ℝ} (h6 : ∑ s, (if sector s = 6 then (ell s : ℝ) * x s else 0) = 0)
    (h12 : ∑ s, (if sector s = 12 then (ell s : ℝ) * x s else 0) = 0) :
    ∑ s, (bound s : ℝ) / 32 * x s ^ 2 ≤ x ⬝ᵥ hamM *ᵥ x := by
  let mask : Conf → Conf → ℝ := fun s t => if sector t = sector s then (rest s t : ℝ) else 0
  have hmask : ∀ s t, mask s t = 2 ^ 26 * hamM s t - (if t = s then 2 ^ 21 * (bound s : ℝ) else 0) +
      (if sector t = sector s then (ell s : ℝ) * ell t else 0) -
      (if sector t = sector s then (dot (lower s) (lower t) : ℝ) else 0) := by
    intro s t
    by_cases hst : sector t = sector s
    · simp only [mask, hst, ite_true, rest, hamM_apply]
      push_cast
      split_ifs <;> ring
    · have hts : t ≠ s := fun h => hst (by rw [h])
      simp [mask, hst, hts, hamM_apply, entry_eq_zero hst]
  have hdotc : ∀ l m, dot l m = dot m l := by
    intro l
    induction l with
    | nil => intro m; cases m <;> rfl
    | cons a l ih =>
      intro m
      cases m with
      | nil => rfl
      | cons b m => rw [dot, dot, ih m, mul_comm]
  have hsymm : ∀ s t, mask s t = mask t s := by
    intro s t
    have hham : hamM s t = hamM t s := congrFun (congrFun hamM_transpose t) s
    rw [hmask, hmask, hham, hdotc (lower s) (lower t)]
    by_cases hts : t = s
    · subst hts
      rfl
    · by_cases hst : sector t = sector s
      · simp [hts, Ne.symm hts, hst, mul_comm]
      · simp [hts, Ne.symm hts, hst, Ne.symm hst]
  have hdom : ∀ s, ∑ t, |mask s t| ≤ 2 * mask s s := by
    intro s
    have habs : ∀ t, |mask s t| =
        if sector t = sector s then (((rest s t).natAbs : ℤ) : ℝ) else 0 := by
      intro t
      simp only [mask]
      split_ifs
      · rw [Int.natCast_natAbs, Int.cast_abs]
      · exact abs_zero
    have hself : mask s s = (rest s s : ℝ) := ite_eq_left rfl
    rw [Finset.sum_congr rfl fun t _ => habs t,
      sum_same_sector s fun t => (((rest s t).natAbs : ℤ) : ℝ), hself]
    have key : (((((states (sector s)).map fun t => (rest s t).natAbs).sum : ℕ) : ℤ) : ℝ) ≤
        ((2 * rest s s : ℤ) : ℝ) := Int.cast_le.2 (rowCheck_all s)
    rw [Int.cast_natCast, Nat.cast_list_sum, List.map_map, Int.cast_mul, Int.cast_ofNat] at key
    refine le_trans (le_of_eq (congrArg List.sum (List.map_congr_left fun t _ => ?_))) key
    rw [Function.comp_apply, Int.cast_natCast]
  have hpos := form_nonneg_of_dominant hsymm hdom x
  have hell : ∑ s, ∑ t, (if sector t = sector s then (ell s : ℝ) * ell t else 0) * (x s * x t) =
      0 := by
    rw [sum_sq_sector (fun s => (ell s : ℝ)) x]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk6 : k = 6
    · rw [hk6, h6]
      norm_num
    by_cases hk12 : k = 12
    · rw [hk12, h12]
      norm_num
    rw [Finset.sum_eq_zero, zero_pow two_ne_zero]
    intro s _
    by_cases hs : sector s = k
    · rw [ite_eq_left hs, ell_eq_zero s (hs ▸ hk6) (hs ▸ hk12), Int.cast_zero, zero_mul]
    · rw [ite_eq_right hs]
  have hdiag : ∑ s, ∑ t, (if t = s then 2 ^ 21 * (bound s : ℝ) else 0) * (x s * x t) =
      2 ^ 26 * ∑ s, (bound s : ℝ) / 32 * x s ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hham : ∑ s, ∑ t, 2 ^ 26 * hamM s t * (x s * x t) = 2 ^ 26 * (x ⬝ᵥ hamM *ᵥ x) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp only [hmask, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hpos
  rw [hham, hdiag, hell] at hpos
  have := sum_dot_nonneg x
  linarith

end MeissnerFlux.RingModel
