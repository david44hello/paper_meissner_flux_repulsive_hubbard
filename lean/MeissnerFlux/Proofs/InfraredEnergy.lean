-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.LongRangeState

/-!
# Mean values of products, split into small and large energies (Section 6)

For matrices `A`, `B` and a Hermitian matrix `H` the mean value `⟨A† B⟩` is bounded by the form
`𝔮(B)`, the double commutator of `A` with `H`, and the commutator `[H, A]`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux

namespace IR

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Real numbers -/

/-- The sum of `e^{-m x}` over `m = 1, ..., N - 1`. -/
noncomputable def expSum (N : ℕ) (x : ℝ) : ℝ := ∑ m ∈ Finset.Ico 1 N, Real.exp (-(m * x))

theorem expSum_pos {N : ℕ} (hN : 2 ≤ N) (x : ℝ) : 0 < expSum N x :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨1, Finset.mem_Ico.2 ⟨le_refl _, by omega⟩⟩

theorem expSum_mul (N : ℕ) (hN : 1 ≤ N) (x : ℝ) :
    expSum N x * (Real.exp x - 1) = 1 - Real.exp (-((N - 1 : ℝ) * x)) := by
  induction N, hN using Nat.le_induction with
  | base => simp [expSum]
  | succ N hN ih =>
    unfold expSum at *
    rw [Finset.sum_Ico_succ_top hN, add_mul, ih]
    have h1 : Real.exp (-(N * x)) * Real.exp x = Real.exp (-((N - 1 : ℝ) * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    push_cast
    rw [mul_sub, h1, add_sub_cancel_right]
    ring

/-- The lower bound for the sum at energies that are not large. -/
theorem one_le_expSum_mul {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ≤ 1) :
    1 ≤ expSum N x * (4 / N + 2 * max x 0) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos := expSum_pos hN x
  have hN1 : (N : ℝ) / 2 ≤ N - 1 := by linarith
  rcases le_or_gt x 0 with h0 | h0
  · have h1 : (N - 1 : ℝ) ≤ expSum N x := by
      unfold expSum
      have h2 : ∑ m ∈ Finset.Ico 1 N, (1 : ℝ) = N - 1 := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)]
        simp
      rw [← h2]
      refine Finset.sum_le_sum fun m _ => Real.one_le_exp ?_
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    rw [max_eq_right h0, mul_zero, add_zero, mul_div_assoc', le_div_iff₀ (by linarith)]
    linarith
  · rw [max_eq_left h0.le]
    have h1 := expSum_mul N (by omega) x
    have h2 : Real.exp x - 1 ≤ 2 * x := by
      have := Real.exp_bound_div_one_sub_of_interval h0.le
      have h3 : Real.exp x ≤ 1 + x + x ^ 2 := by
        have h4 := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_pos h0]; exact hx)
        linarith [(abs_le.1 h4).2]
      nlinarith
    set y : ℝ := (N - 1) * x with hy
    have hy0 : 0 < y := mul_pos (by linarith) h0
    have h3 : y / (1 + y) ≤ 1 - Real.exp (-y) := by
      have h4 : Real.exp (-y) ≤ 1 / (1 + y) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp y])
      have h5 : y / (1 + y) = 1 - 1 / (1 + y) := by field_simp; ring
      linarith
    have h4 : y / (1 + y) ≤ expSum N x * (2 * x) := by
      refine h3.trans ?_
      rw [← h1]
      exact mul_le_mul_of_nonneg_left h2 hpos.le
    rw [div_le_iff₀ (by linarith)] at h4
    have h5 : (N - 1 : ℝ) ≤ expSum N x * 2 * (1 + y) := by
      have : (N - 1 : ℝ) * x ≤ (expSum N x * 2 * (1 + y)) * x := by
        rw [← hy]
        linarith
      exact le_of_mul_le_mul_right this h0
    have h6 : 2 * (1 + y) ≤ (N - 1 : ℝ) * (4 / N + 2 * x) := by
      have h7 : 2 ≤ (N - 1 : ℝ) * (4 / N) := by
        rw [mul_div_assoc', le_div_iff₀ (by linarith)]
        linarith
      rw [hy]
      nlinarith
    have h8 : (N - 1 : ℝ) * 1 ≤ (N - 1 : ℝ) * (expSum N x * (4 / N + 2 * x)) := by
      nlinarith [mul_le_mul_of_nonneg_left h6 hpos.le]
    exact le_of_mul_le_mul_left h8 (by linarith)

/-- The weights of two states with the energies `0` and `E`. -/
theorem weight_bound {w v E b : ℝ} (hw : 0 ≤ w) (hb : 0 < b) (hv : v = w * Real.exp (-(b * E))) :
    w * max E 0 ≤ (w - v) * E + 1 / b * w := by
  have hw' : 0 ≤ 1 / b * w := by positivity
  rcases le_or_gt E 0 with h0 | h0
  · rw [max_eq_right h0, mul_zero]
    have h1 : w ≤ v := by
      rw [hv]
      refine le_mul_of_one_le_right hw (Real.one_le_exp ?_)
      nlinarith
    nlinarith
  · rw [max_eq_left h0.le]
    have h1 : b * E * Real.exp (-(b * E)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (b * E)]
    have h2 : v * E ≤ 1 / b * w := by
      rw [hv, one_div, ← div_eq_inv_mul, le_div_iff₀ hb]
      nlinarith [mul_le_mul_of_nonneg_left h1 hw]
    linarith

/-! ### The eigenbasis -/

section Basis

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The form `𝔮` for general matrices. -/
noncomputable def wForm (H : Matrix n n ℂ) (s : ℝ) (N : ℕ) (O : Matrix n n ℂ) : ℝ :=
  (∑ m ∈ Finset.Ico 1 N, (NormedSpace.exp ((-((N - m : ℝ) * s) : ℂ) • H) * Oᴴ *
    NormedSpace.exp ((-(m * s : ℝ) : ℂ) • H) * O).trace.re) /
      (NormedSpace.exp ((-(N * s : ℝ) : ℂ) • H)).trace.re

/-- The Boltzmann weights. -/
noncomputable def wt (e : n → ℝ) (β : ℝ) (j : n) : ℝ :=
  Real.exp (-β * e j) / ∑ i, Real.exp (-β * e i)

theorem wt_nonneg (e : n → ℝ) (β : ℝ) (j : n) : 0 ≤ wt e β j :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem wt_eq (e : n → ℝ) (β : ℝ) (j l : n) :
    wt e β l = wt e β j * Real.exp (-(β * (e l - e j))) := by
  unfold wt
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  ring

variable {U : Matrix n n ℂ} {e : n → ℝ}

theorem gibbs_sum (hU : Uᴴ * U = 1) (β : ℝ) (X : Matrix n n ℂ) :
    gibbs β (sd U e) X = ∑ j, (Uᴴ * X * U) j j * (wt e β j : ℂ) := by
  unfold gibbs
  have hcast : (-β : ℂ) = ((-β : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, sd_smul, sd_exp hU, trace_mul_sd, trace_sd hU, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold wt
  push_cast
  ring

theorem conj_product (hU' : U * Uᴴ = 1) (X Y : Matrix n n ℂ) :
    Uᴴ * (X * Y) * U = (Uᴴ * X * U) * (Uᴴ * Y * U) := by
  calc Uᴴ * (X * Y) * U = Uᴴ * X * 1 * Y * U := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [← hU']; simp only [Matrix.mul_assoc]

theorem conj_adjoint (X : Matrix n n ℂ) : Uᴴ * Xᴴ * U = (Uᴴ * X * U)ᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem gibbs_adjoint_mul (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (β : ℝ) (X Y : Matrix n n ℂ) :
    gibbs β (sd U e) (Xᴴ * Y) =
      ∑ j, ∑ l, starRingEnd ℂ ((Uᴴ * X * U) l j) * (Uᴴ * Y * U) l j * (wt e β j : ℂ) := by
  rw [gibbs_sum hU]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conj_product hU', conj_adjoint, Matrix.mul_apply, Finset.sum_mul]
  rfl

theorem gibbs_mul_adjoint (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (β : ℝ) (X Y : Matrix n n ℂ) :
    gibbs β (sd U e) (Y * Xᴴ) =
      ∑ j, ∑ l, starRingEnd ℂ ((Uᴴ * X * U) l j) * (Uᴴ * Y * U) l j * (wt e β l : ℂ) := by
  rw [gibbs_sum hU, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conj_product hU', conj_adjoint, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def]
  ring

theorem comm_entry (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (A : Matrix n n ℂ) (l j : n) :
    (Uᴴ * (sd U e * A - A * sd U e) * U) l j = ((e l - e j : ℝ) : ℂ) * (Uᴴ * A * U) l j := by
  have h1 : Uᴴ * sd U e * U = Matrix.diagonal fun i => (e i : ℂ) := by
    unfold sd
    calc Uᴴ * (U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ) * U
        = (Uᴴ * U) * Matrix.diagonal (fun i => (e i : ℂ)) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, conj_product hU', conj_product hU', h1, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  push_cast
  ring

theorem normSq_mul (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul']
  push_cast
  rfl

theorem trace_two (p q : n → ℝ) (B : Matrix n n ℂ) :
    (sd U p * Bᴴ * sd U q * B).trace.re =
      ∑ j, ∑ l, ‖(Uᴴ * B * U) l j‖ ^ 2 * (p j * q l) := by
  have h1 : (sd U p * Bᴴ * sd U q * B).trace = ((Bᴴ * sd U q * B) * sd U p).trace := by
    rw [Matrix.trace_mul_comm (Bᴴ * sd U q * B)]
    simp only [Matrix.mul_assoc]
  rw [h1, trace_mul_sd, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : Uᴴ * (Bᴴ * sd U q * B) * U =
      (Uᴴ * B * U)ᴴ * (Matrix.diagonal (fun i => (q i : ℂ)) * (Uᴴ * B * U)) := by
    rw [← conj_adjoint]
    unfold sd
    simp only [Matrix.mul_assoc]
  rw [h2, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply, RCLike.star_def]
  have h3 := normSq_mul ((Uᴴ * B * U) l j)
  have h4 : starRingEnd ℂ ((Uᴴ * B * U) l j) * ((q l : ℂ) * (Uᴴ * B * U) l j) * (p j : ℂ) =
      ((‖(Uᴴ * B * U) l j‖ ^ 2 * (p j * q l) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← h3]
    push_cast
    ring
  rw [h4, Complex.ofReal_re]

theorem wForm_eq (hU : Uᴴ * U = 1) (s : ℝ) (N : ℕ) (B : Matrix n n ℂ) :
    wForm (sd U e) s N B = ∑ j, ∑ l, ‖(Uᴴ * B * U) l j‖ ^ 2 *
      (wt e (N * s) j * expSum N (s * (e l - e j))) := by
  have hexp : ∀ r : ℝ, NormedSpace.exp ((r : ℂ) • sd U e) = sd U fun j => Real.exp (r * e j) := by
    intro r
    rw [sd_smul, sd_exp hU]
  unfold wForm
  have h1 : ∀ m : ℕ, (-(((N - m : ℝ) : ℂ) * s) : ℂ) = ((-((N - m) * s) : ℝ) : ℂ) := by
    intro m
    push_cast
    ring
  have h2 : ∀ r : ℝ, (-(r : ℂ)) = ((-r : ℝ) : ℂ) := fun r => by push_cast; rfl
  simp only [h1, h2, hexp, trace_two, trace_sd hU, Complex.ofReal_re]
  rw [Finset.sum_div, Finset.sum_congr rfl fun m _ => Finset.sum_div _ _ _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl fun m _ => Finset.sum_div _ _ _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold expSum
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold wt
  rw [← Real.exp_add, div_mul_eq_mul_div, ← Real.exp_add, mul_div_assoc]
  congr 3
  ring

end Basis

/-! ### The split -/

section Split

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {H : Matrix n n ℂ}

/-- The mean value `⟨A† B⟩` at the temperature `1 / (N s)`: small energies are bounded with the
form `𝔮(B)`, large energies with the commutator `[H, A]`. -/
theorem energy_split (hH : H.IsHermitian) {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 2 ≤ N)
    (A B : Matrix n n ℂ) :
    ‖thermal (1 / (N * s)) H (Aᴴ * B)‖ ≤
      Real.sqrt (2 * s * (thermal (1 / (N * s)) H
          (Aᴴ * (H * A - A * H) - (H * A - A * H) * Aᴴ)).re +
        6 / N * stateNorm (1 / (N * s)) H A ^ 2) * Real.sqrt (wForm H s N B) +
      s * stateNorm (1 / (N * s)) H (H * A - A * H) * stateNorm (1 / (N * s)) H B := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hβ : 0 < N * s := mul_pos hN0 hs
  have hT : (1 / (N * s) : ℝ) ≠ 0 := by positivity
  have hsqX := fun X : Matrix n n ℂ => stateNorm_sq hH (1 / (N * s)) X
  have hnn := fun X : Matrix n n ℂ => stateNorm_nonneg (1 / (N * s)) H X
  have hth : ∀ X : Matrix n n ℂ, thermal (1 / (N * s)) H X = gibbs (N * s) H X := by
    intro X
    rw [thermal, ite_eq_right hT, one_div_one_div]
  obtain ⟨U, e, hU, hU', hHe, -, -⟩ := exists_sd hH
  set β : ℝ := N * s with hβdef
  set a := Uᴴ * A * U with ha
  set b := Uᴴ * B * U with hb
  set w := wt e β with hw
  have hw0 : ∀ j, 0 ≤ w j := wt_nonneg e β
  -- the norms as sums
  have hnorm : ∀ X : Matrix n n ℂ, stateNorm (1 / β) H X ^ 2 =
      ∑ j, ∑ l, w j * ‖(Uᴴ * X * U) l j‖ ^ 2 := by
    intro X
    rw [hsqX, hth, hHe, gibbs_adjoint_mul hU hU', Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [normSq_mul, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have hC : ∀ l j, (Uᴴ * (H * A - A * H) * U) l j = ((e l - e j : ℝ) : ℂ) * a l j := by
    intro l j
    rw [hHe]
    exact comm_entry hU hU' A l j
  have hD : (thermal (1 / β) H (Aᴴ * (H * A - A * H) - (H * A - A * H) * Aᴴ)).re =
      ∑ j, ∑ l, (w j - w l) * (e l - e j) * ‖a l j‖ ^ 2 := by
    rw [Exc.thermal_sub, hth, hth]
    have h1 := gibbs_adjoint_mul (e := e) hU hU' β A (H * A - A * H)
    have h2 := gibbs_mul_adjoint (e := e) hU hU' β A (H * A - A * H)
    rw [← hHe] at h1 h2
    rw [h1, h2, ← Finset.sum_sub_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hC]
    have h3 := normSq_mul (a l j)
    have h4 : starRingEnd ℂ (a l j) * (((e l - e j : ℝ) : ℂ) * a l j) * (w j : ℂ) -
        starRingEnd ℂ (a l j) * (((e l - e j : ℝ) : ℂ) * a l j) * (w l : ℂ) =
        (((w j - w l) * (e l - e j) * ‖a l j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul _ (‖a l j‖ ^ 2), ← h3]
      push_cast
      ring
    rw [h4, Complex.ofReal_re]
  have hq : wForm H s N B = ∑ j, ∑ l, ‖b l j‖ ^ 2 * (w j * expSum N (s * (e l - e j))) := by
    rw [hHe]
    exact wForm_eq hU s N B
  -- the pointwise bounds
  set R : n × n → ℝ := fun p => 2 * s * ((w p.1 - w p.2) * (e p.2 - e p.1)) + 6 / N * w p.1 with hR
  set M : n × n → ℝ := fun p => w p.1 * expSum N (s * (e p.2 - e p.1)) with hM
  have hM0 : ∀ p, 0 ≤ M p := fun p => mul_nonneg (hw0 _) (expSum_pos hN _).le
  have hkey : ∀ p : n × n, w p.1 * (4 / N + 2 * max (s * (e p.2 - e p.1)) 0) ≤ R p := by
    intro p
    have h1 := weight_bound (hw0 p.1) hβ (wt_eq e β p.1 p.2)
    rw [← hw] at h1
    have h2 : max (s * (e p.2 - e p.1)) 0 = s * max (e p.2 - e p.1) 0 := by
      rw [mul_max_of_nonneg _ _ hs.le, mul_zero]
    have h3 : 2 * s * (1 / β * w p.1) = 2 / N * w p.1 := by
      rw [hβdef]
      field_simp
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * s)
    rw [hR, h2]
    dsimp only
    have h5 : (6 : ℝ) / N = 4 / N + 2 / N := by ring
    rw [h5]
    linarith
  have hR0 : ∀ p, 0 ≤ R p := fun p => le_trans (by
    have := hw0 p.1
    have := le_max_right (s * (e p.2 - e p.1)) 0
    positivity) (hkey p)
  have hpt : ∀ p : n × n, w p.1 * (‖a p.2 p.1‖ * ‖b p.2 p.1‖) ≤
      (Real.sqrt (R p) * ‖a p.2 p.1‖) * (Real.sqrt (M p) * ‖b p.2 p.1‖) +
        s * ((Real.sqrt (w p.1) * (|e p.2 - e p.1| * ‖a p.2 p.1‖)) *
          (Real.sqrt (w p.1) * ‖b p.2 p.1‖)) := by
    intro p
    have hab : 0 ≤ ‖a p.2 p.1‖ * ‖b p.2 p.1‖ := by positivity
    have hww := Real.mul_self_sqrt (hw0 p.1)
    have hfirst : 0 ≤ (Real.sqrt (R p) * ‖a p.2 p.1‖) * (Real.sqrt (M p) * ‖b p.2 p.1‖) := by
      positivity
    have hsec : s * ((Real.sqrt (w p.1) * (|e p.2 - e p.1| * ‖a p.2 p.1‖)) *
        (Real.sqrt (w p.1) * ‖b p.2 p.1‖)) =
        w p.1 * (s * |e p.2 - e p.1|) * (‖a p.2 p.1‖ * ‖b p.2 p.1‖) := by
      nth_rewrite 3 [← hww]
      ring
    rcases le_or_gt (s * (e p.2 - e p.1)) 1 with hlow | hhigh
    · have h1 := one_le_expSum_mul hN hlow
      have h2 : w p.1 ≤ Real.sqrt (R p) * Real.sqrt (M p) := by
        rw [← Real.sqrt_mul (hR0 p)]
        refine Real.le_sqrt_of_sq_le ?_
        have h3 : w p.1 * (4 / N + 2 * max (s * (e p.2 - e p.1)) 0) * M p ≤ R p * M p :=
          mul_le_mul_of_nonneg_right (hkey p) (hM0 p)
        refine le_trans ?_ h3
        rw [hM]
        dsimp only
        have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hw0 p.1) (hw0 p.1))
        calc w p.1 ^ 2 = w p.1 * w p.1 * 1 := by ring
          _ ≤ _ := h4
          _ = _ := by ring
      have h5 := mul_le_mul_of_nonneg_right h2 hab
      have h6 : 0 ≤ s * ((Real.sqrt (w p.1) * (|e p.2 - e p.1| * ‖a p.2 p.1‖)) *
        (Real.sqrt (w p.1) * ‖b p.2 p.1‖)) := by positivity
      linarith
    · have h1 : 1 ≤ s * |e p.2 - e p.1| :=
        hhigh.le.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hs.le)
      rw [hsec]
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hw0 p.1) hab)
      linarith
  -- the sums
  have hsum : ‖thermal (1 / β) H (Aᴴ * B)‖ ≤ ∑ p : n × n, w p.1 * (‖a p.2 p.1‖ * ‖b p.2 p.1‖) := by
    rw [hth, Fintype.sum_prod_type]
    have h1 := gibbs_adjoint_mul (e := e) hU hU' β A B
    rw [← hHe] at h1
    rw [h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => le_of_eq ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_of_nonneg (hw0 j)]
    ring
  have hcs := fun f g : n × n → ℝ =>
    Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (n × n)) f g
  have hB : ∑ p : n × n, (Real.sqrt (w p.1) * ‖b p.2 p.1‖) ^ 2 = stateNorm (1 / β) H B ^ 2 := by
    rw [hnorm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw0 j)]
  have hA : ∑ p : n × n, (Real.sqrt (w p.1) * (|e p.2 - e p.1| * ‖a p.2 p.1‖)) ^ 2 =
      stateNorm (1 / β) H (H * A - A * H) ^ 2 := by
    rw [hnorm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw0 j), hC, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hRa : ∑ p : n × n, (Real.sqrt (R p) * ‖a p.2 p.1‖) ^ 2 =
      2 * s * (thermal (1 / β) H (Aᴴ * (H * A - A * H) - (H * A - A * H) * Aᴴ)).re +
        6 / N * stateNorm (1 / β) H A ^ 2 := by
    rw [hD, hnorm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_pow, Real.sq_sqrt (hR0 _), hR]
    dsimp only
    ring
  have hMb : ∑ p : n × n, (Real.sqrt (M p) * ‖b p.2 p.1‖) ^ 2 = wForm H s N B := by
    rw [hq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_pow, Real.sq_sqrt (hM0 _), mul_comm]
  have h1 := hcs (fun p => Real.sqrt (R p) * ‖a p.2 p.1‖) fun p => Real.sqrt (M p) * ‖b p.2 p.1‖
  have h2 := hcs (fun p => Real.sqrt (w p.1) * (|e p.2 - e p.1| * ‖a p.2 p.1‖))
    fun p => Real.sqrt (w p.1) * ‖b p.2 p.1‖
  rw [hRa, hMb] at h1
  rw [hA, hB, Real.sqrt_sq (hnn _), Real.sqrt_sq (hnn _)] at h2
  refine hsum.trans ((Finset.sum_le_sum fun p _ => hpt p).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h3 := mul_le_mul_of_nonneg_left h2 hs.le
  rw [mul_assoc s]
  exact add_le_add h1 h3

end Split

end IR

end MeissnerFlux
