-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The binomial series and the numbers of Appendix B
-/

@[expose] public section

namespace MeissnerFlux

namespace SpinInt

open Finset

/-- `c_n = 4^{-n} binom(2n, n)`. -/
noncomputable def cc (n : ℕ) : ℝ := ∏ i ∈ range n, (2 * (i : ℝ) + 1) / (2 * i + 2)

theorem cc_zero : cc 0 = 1 := by simp [cc]

theorem cc_succ (n : ℕ) : cc (n + 1) = cc n * ((2 * (n : ℝ) + 1) / (2 * n + 2)) := by
  rw [cc, prod_range_succ, cc]

theorem cc_pos (n : ℕ) : 0 < cc n := prod_pos fun i _ => by positivity

theorem cc_le_one (n : ℕ) : cc n ≤ 1 := by
  refine Finset.prod_le_one₀ (fun i _ => by positivity) fun i _ => ?_
  rw [div_le_one (by positivity)]
  linarith

theorem cc_step (n : ℕ) : ((n : ℝ) + 1) * cc (n + 1) = (n + 1 / 2) * cc n := by
  rw [cc_succ]
  field_simp

/-- The square of the series has the coefficients `1`. -/
theorem sum_cc_mul (n : ℕ) : ∑ p ∈ antidiagonal n, cc p.1 * cc p.2 = 1 := by
  have hswap : ∀ n : ℕ, ∑ p ∈ antidiagonal n, (p.1 : ℝ) * (cc p.1 * cc p.2) =
      n / 2 * ∑ p ∈ antidiagonal n, cc p.1 * cc p.2 := by
    intro n
    have h1 : ∑ p ∈ antidiagonal n, (p.1 : ℝ) * (cc p.1 * cc p.2) =
        ∑ p ∈ antidiagonal n, (p.2 : ℝ) * (cc p.1 * cc p.2) := by
      rw [← Finset.Nat.sum_antidiagonal_swap]
      refine sum_congr rfl fun p _ => ?_
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
    have h2 : ∑ p ∈ antidiagonal n, (p.1 : ℝ) * (cc p.1 * cc p.2) +
        ∑ p ∈ antidiagonal n, (p.2 : ℝ) * (cc p.1 * cc p.2) =
          n * ∑ p ∈ antidiagonal n, cc p.1 * cc p.2 := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      have h3 : p.1 + p.2 = n := mem_antidiagonal.1 hp
      rw [← h3]
      push_cast
      ring
    linarith
  induction n with
  | zero => simp [cc_zero]
  | succ n ih =>
    have h1 := hswap (n + 1)
    rw [Finset.Nat.sum_antidiagonal_succ] at h1
    have h2 : ∑ p ∈ antidiagonal n, (((p.1 + 1 : ℕ) : ℝ)) * (cc (p.1 + 1) * cc p.2) =
        ∑ p ∈ antidiagonal n, ((p.1 : ℝ) * (cc p.1 * cc p.2) + 1 / 2 * (cc p.1 * cc p.2)) := by
      refine sum_congr rfl fun p _ => ?_
      push_cast
      rw [← mul_assoc, cc_step]
      ring
    simp only [Nat.cast_zero, zero_mul, zero_add] at h1
    rw [h2, sum_add_distrib, hswap n, ← mul_sum, ih] at h1
    push_cast at h1
    have h3 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h4 : ((n : ℝ) + 1) * ∑ p ∈ antidiagonal (n + 1), cc p.1 * cc p.2 = (n + 1) * 1 := by
      linarith
    exact mul_left_cancel₀ h3.ne' h4

theorem summable_cc {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) : Summable fun n => cc n * x ^ n := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (cc_pos n).le (pow_nonneg hx n))
    (fun n => ?_) (summable_geometric_of_lt_one hx hx1)
  exact mul_le_of_le_one_left (pow_nonneg hx n) (cc_le_one n)

/-- `(1 - x)^{-1/2} = ∑ c_n x^n`. -/
theorem tsum_cc {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    ∑' n, cc n * x ^ n = (Real.sqrt (1 - x))⁻¹ := by
  have hs := summable_cc hx hx1
  have hn : Summable fun n => ‖cc n * x ^ n‖ := hs.norm
  have h1 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hn hn
  have h2 : ∀ n, ∑ p ∈ antidiagonal n, cc p.1 * x ^ p.1 * (cc p.2 * x ^ p.2) = x ^ n := by
    intro n
    calc _ = ∑ p ∈ antidiagonal n, x ^ n * (cc p.1 * cc p.2) := by
          refine sum_congr rfl fun p hp => ?_
          rw [← mem_antidiagonal.1 hp, pow_add]
          ring
      _ = x ^ n := by rw [← mul_sum, sum_cc_mul, mul_one]
  simp only [h2] at h1
  rw [tsum_geometric_of_lt_one hx hx1, ← sq] at h1
  have h3 : 0 ≤ ∑' n, cc n * x ^ n :=
    tsum_nonneg fun n => mul_nonneg (cc_pos n).le (pow_nonneg hx n)
  rw [← Real.sqrt_inv, ← h1, Real.sqrt_sq h3]

/-! ### The tail of the sum -/

theorem tail_step {n : ℕ} (hn : 1 ≤ n) : cc n * (cc n * cc (n + 1) + cc (n + 1) ^ 2) ≤
    4 * (n + 3 / 10) * cc n ^ 3 - 4 * ((n + 1 : ℕ) + 3 / 10) * cc (n + 1) ^ 3 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := cc_pos n
  rw [cc_succ]
  set c := cc n
  have h1 : 4 * ((n : ℝ) + 3 / 10) * c ^ 3 -
      4 * ((n + 1 : ℕ) + 3 / 10) * (c * ((2 * (n : ℝ) + 1) / (2 * n + 2))) ^ 3 -
      c * (c * (c * ((2 * (n : ℝ) + 1) / (2 * n + 2))) +
        (c * ((2 * (n : ℝ) + 1) / (2 * n + 2))) ^ 2) =
      c ^ 3 * ((12 * (n : ℝ) ^ 2 - 2 * n - 8) / (40 * (n + 1) ^ 3)) := by
    push_cast
    field_simp
    ring
  have h2 : 0 ≤ c ^ 3 * ((12 * (n : ℝ) ^ 2 - 2 * n - 8) / (40 * (n + 1) ^ 3)) := by
    have : 0 ≤ 12 * (n : ℝ) ^ 2 - 2 * n - 8 := by nlinarith
    positivity
  linarith

theorem tail_sum (N : ℕ) : ∑ n ∈ range N,
    cc (n + 1) * (cc (n + 1) * cc (n + 2) + cc (n + 2) ^ 2) ≤ 13 / 20 := by
  have h : ∀ N : ℕ, ∑ n ∈ range N, cc (n + 1) * (cc (n + 1) * cc (n + 2) + cc (n + 2) ^ 2) ≤
      13 / 20 - 4 * ((N + 1 : ℕ) + 3 / 10) * cc (N + 1) ^ 3 := by
    intro N
    induction N with
    | zero =>
      have h1 : cc 1 = 1 / 2 := by rw [cc_succ, cc_zero]; norm_num
      simp only [range_zero, sum_empty, zero_add, h1]
      norm_num
    | succ N ih =>
      rw [sum_range_succ]
      have := tail_step (n := N + 1) (by omega)
      linarith
  refine (h N).trans ?_
  have := cc_pos (N + 1)
  have : 0 ≤ 4 * (((N + 1 : ℕ) : ℝ) + 3 / 10) * cc (N + 1) ^ 3 := by positivity
  linarith

/-! ### The moments of the sine -/

/-- `w_k`, the mean of `sin^k` over `[0, π]`. -/
noncomputable def ww (k : ℕ) : ℝ := (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ k) / Real.pi

theorem ww_even (n : ℕ) : ww (2 * n) = cc n := by
  rw [ww, integral_sin_pow_even, mul_div_cancel_left₀ _ Real.pi_pos.ne', cc]

theorem ww_one : ww 1 = 2 / Real.pi := by
  rw [ww]
  simp only [pow_one, integral_sin, Real.cos_zero, Real.cos_pi]
  norm_num

theorem ww_pos (k : ℕ) : 0 < ww k := div_pos (integral_sin_pow_pos k) Real.pi_pos

theorem ww_odd_sq_le (n : ℕ) : ww (2 * n + 1) ^ 2 ≤ cc n * cc (n + 1) := by
  have hπ := Real.pi_pos
  have key : ∀ r : ℝ, 0 < r → 2 * ww (2 * n + 1) ≤ r * cc n + cc (n + 1) / r := by
    intro r hr
    have h1 : ∀ k : ℕ, IntervalIntegrable (fun x => Real.sin x ^ k) MeasureTheory.volume 0 Real.pi :=
      fun k => (Real.continuous_sin.pow k).intervalIntegrable _ _
    have h2 : ∫ x in (0 : ℝ)..Real.pi, 2 * Real.sin x ^ (2 * n + 1) ≤
        ∫ x in (0 : ℝ)..Real.pi, (r * Real.sin x ^ (2 * n) + Real.sin x ^ (2 * (n + 1)) / r) := by
      refine intervalIntegral.integral_mono_on hπ.le ((h1 _).const_mul 2)
        (((h1 _).const_mul r).add ((h1 _).div_const r)) fun x _ => ?_
      have h3 : 0 ≤ Real.sin x ^ (2 * n) := by
        rw [pow_mul]
        positivity
      have h4 : r * Real.sin x ^ (2 * n) + Real.sin x ^ (2 * (n + 1)) / r -
          2 * Real.sin x ^ (2 * n + 1) = Real.sin x ^ (2 * n) * ((r - Real.sin x) ^ 2 / r) := by
        rw [mul_add, pow_add, pow_add]
        field_simp
        ring
      have h5 : 0 ≤ Real.sin x ^ (2 * n) * ((r - Real.sin x) ^ 2 / r) := by positivity
      linarith
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((h1 _).const_mul r)
      ((h1 _).div_const r), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div] at h2
    rw [← ww_even, ← ww_even, ww, ww, ww]
    have h6 := div_le_div_of_nonneg_right h2 hπ.le
    calc 2 * ((∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (2 * n + 1)) / Real.pi) =
          2 * (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (2 * n + 1)) / Real.pi := by ring
      _ ≤ _ := h6
      _ = _ := by
        field_simp
  have hw := ww_pos (2 * n + 1)
  have ha := cc_pos n
  have h1 := key (ww (2 * n + 1) / cc n) (by positivity)
  rw [div_mul_cancel₀ _ ha.ne', div_div_eq_mul_div] at h1
  have h2 : ww (2 * n + 1) ≤ cc (n + 1) * cc n / ww (2 * n + 1) := by linarith
  rw [le_div_iff₀ hw] at h2
  rw [sq]
  linarith

/-- The number of Lemma B.1. -/
theorem weight_sum (N : ℕ) :
    ∑ n ∈ range N, cc n * (ww (2 * n + 1) ^ 2 + ww (2 * n + 2) ^ 2) ≤ 131 / 100 := by
  have hterm : ∀ n, 0 ≤ cc n * (ww (2 * n + 1) ^ 2 + ww (2 * n + 2) ^ 2) := fun n =>
    mul_nonneg (cc_pos n).le (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ N)) fun n _ _ => hterm n).trans ?_
  rw [sum_range_succ']
  have h1 : cc 1 = 1 / 2 := by rw [cc_succ, cc_zero]; norm_num
  have h2 : ww (2 * 0 + 2) = 1 / 2 := by
    rw [← h1, ← ww_even]
  have h3 : ww (2 * 0 + 1) ^ 2 ≤ 41 / 100 := by
    rw [mul_zero, zero_add, ww_one, div_pow, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d2]
  have h4 : ∑ n ∈ range N, cc (n + 1) * (ww (2 * (n + 1) + 1) ^ 2 + ww (2 * (n + 1) + 2) ^ 2) ≤
      ∑ n ∈ range N, cc (n + 1) * (cc (n + 1) * cc (n + 2) + cc (n + 2) ^ 2) := by
    refine sum_le_sum fun n _ => ?_
    have h5 := ww_odd_sq_le (n + 1)
    have h6 : ww (2 * (n + 1) + 2) = cc (n + 2) := by rw [← ww_even]; congr 1
    rw [h6]
    have := (cc_pos (n + 1)).le
    gcongr
  have h7 := tail_sum N
  rw [cc_zero, h2]
  linarith

end SpinInt

end MeissnerFlux
