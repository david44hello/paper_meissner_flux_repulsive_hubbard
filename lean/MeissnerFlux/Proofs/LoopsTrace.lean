-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Hoelder's inequality for the trace of a product of `2^m` matrices

Everything follows from the inequality of Cauchy and Schwarz for the trace, by doubling.
-/

@[expose] public section

namespace MeissnerFlux.Loops

open scoped Matrix ComplexOrder

/-- The ordered product `Y 0 * Y 1 * ... * Y (m - 1)`. -/
def oprod {R : Type*} [Monoid R] (Y : ℕ → R) (m : ℕ) : R := ((List.range m).map Y).prod

section Monoid

variable {R : Type*} [Monoid R]

@[simp] theorem oprod_zero (Y : ℕ → R) : oprod Y 0 = 1 := rfl

theorem oprod_succ (Y : ℕ → R) (m : ℕ) : oprod Y (m + 1) = oprod Y m * Y m := by
  simp [oprod, List.range_succ]

theorem oprod_congr {Y Y' : ℕ → R} {m : ℕ} (h : ∀ k < m, Y k = Y' k) : oprod Y m = oprod Y' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [oprod_succ, oprod_succ, ih fun k hk => h k (by omega), h m (by omega)]

theorem oprod_const (y : R) (m : ℕ) : oprod (fun _ => y) m = y ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [oprod_succ, ih, pow_succ]

theorem oprod_two_mul (Y : ℕ → R) (m : ℕ) :
    oprod Y (2 * m) = oprod (fun j => Y (2 * j) * Y (2 * j + 1)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, oprod_succ, oprod_succ, ih, oprod_succ, mul_assoc]

end Monoid

theorem prod_range_two_mul (f : ℕ → ℝ) (m : ℕ) :
    ∏ k ∈ Finset.range (2 * m), f k = ∏ j ∈ Finset.range m, (f (2 * j) * f (2 * j + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, mul_assoc]

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem trace_mul_pow_comm (X Y : Matrix n n ℂ) (k : ℕ) :
    ((X * Y) ^ k).trace = ((Y * X) ^ k).trace := by
  cases k with
  | zero => simp
  | succ k =>
    have hsemi : X * (Y * X) ^ k = (X * Y) ^ k * X :=
      (show SemiconjBy X (Y * X) (X * Y) from (mul_assoc X Y X).symm).pow_right k
    rw [pow_succ, ← mul_assoc, ← hsemi, mul_assoc, Matrix.trace_mul_comm, mul_assoc, ← pow_succ]

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem exists_eq_conjTranspose_mul {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    ∃ C : Matrix n n ℂ, X = Cᴴ * C := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  exact ⟨C, hC⟩

theorem trace_mul_re_nonneg {X Y : Matrix n n ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  obtain ⟨C, rfl⟩ := exists_eq_conjTranspose_mul hX
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact (Complex.le_def.1 (hY.mul_mul_conjTranspose_same C).trace_nonneg).1

/-- `tr (Y Y†)^(2^m)`. -/
noncomputable def tpow (m : ℕ) (Y : Matrix n n ℂ) : ℝ := ((Y * Yᴴ) ^ (2 ^ m)).trace.re

theorem tpow_nonneg (m : ℕ) (Y : Matrix n n ℂ) : 0 ≤ tpow m Y :=
  (Complex.le_def.1 ((Matrix.posSemidef_self_mul_conjTranspose Y).pow (2 ^ m)).trace_nonneg).1

theorem tpow_of_isHermitian (m : ℕ) {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    tpow m Y = (Y ^ (2 ^ (m + 1))).trace.re := by
  rw [tpow, hY.eq, ← pow_two, ← pow_mul, ← pow_succ']

theorem trace_mul_conjTranspose_re (Y : Matrix n n ℂ) :
    (Y * Yᴴ).trace.re = ∑ ij : n × n, ‖Y ij.1 ij.2‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem norm_trace_mul_sq_le (X Y : Matrix n n ℂ) :
    ‖(X * Y).trace‖ ^ 2 ≤ (X * Xᴴ).trace.re * (Y * Yᴴ).trace.re := by
  have h1 : ‖(X * Y).trace‖ ≤ ∑ ij : n × n, ‖X ij.1 ij.2‖ * ‖Y ij.2 ij.1‖ := by
    rw [Fintype.sum_prod_type, Matrix.trace]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_mul_le _ _)
  have h2 : ∑ ij : n × n, ‖Y ij.2 ij.1‖ ^ 2 = ∑ ij : n × n, ‖Y ij.1 ij.2‖ ^ 2 :=
    (Equiv.prodComm n n).sum_comp fun ij : n × n => ‖Y ij.1 ij.2‖ ^ 2
  rw [trace_mul_conjTranspose_re, trace_mul_conjTranspose_re, ← h2]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- Hoelder's inequality for `2^(m+1)` factors, as a statement about `m`. -/
def HolderAt (n : Type*) [Fintype n] [DecidableEq n] (m : ℕ) : Prop :=
  ∀ Y : ℕ → Matrix n n ℂ, ‖(oprod Y (2 ^ (m + 1))).trace‖ ^ (2 ^ (m + 1)) ≤
    ∏ k ∈ Finset.range (2 ^ (m + 1)), tpow m (Y k)

theorem HolderAt.tpow_mul_sq_le {m : ℕ} (hm : HolderAt n m) (X Y : Matrix n n ℂ) :
    tpow m (X * Y) ^ 2 ≤ tpow (m + 1) X * tpow (m + 1) Y := by
  have hR : (Y * Yᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Y
  have hP : (Xᴴ * X).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
  have htr : ((X * Y * (X * Y)ᴴ) ^ 2 ^ m).trace = ((Y * Yᴴ * (Xᴴ * X)) ^ 2 ^ m).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc X Y, trace_mul_pow_comm]
    simp only [Matrix.mul_assoc]
  have key := hm fun i => if Even i then Y * Yᴴ else Xᴴ * X
  rw [pow_succ', oprod_two_mul, prod_range_two_mul] at key
  have hodd : ∀ j : ℕ, ¬ Even (2 * j + 1) := fun j => by simp
  simp only [even_two_mul, hodd, ite_true, ite_false, oprod_const, Finset.prod_const,
    Finset.card_range] at key
  rw [tpow_of_isHermitian m hR, tpow_of_isHermitian m hP, trace_mul_pow_comm Xᴴ X, ← htr] at key
  have hu : tpow m (X * Y) ≤ ‖((X * Y * (X * Y)ᴴ) ^ 2 ^ m).trace‖ := Complex.re_le_norm _
  have h1 := (pow_le_pow_left₀ (tpow_nonneg m (X * Y)) hu (2 * 2 ^ m)).trans key
  rw [pow_mul, mul_comm ((Y * Yᴴ) ^ _).trace.re] at h1
  exact (pow_le_pow_iff_left₀ (by positivity)
    (mul_nonneg (tpow_nonneg _ X) (tpow_nonneg _ Y)) (by positivity)).1 h1

/-- Hoelder's inequality for `2^(m+1)` factors. -/
theorem holder_dyadic (m : ℕ) : HolderAt n m := by
  induction m with
  | zero =>
    intro Y
    simpa [tpow, oprod_succ, Finset.prod_range_succ, show 2 = 1 + 1 from rfl] using
      norm_trace_mul_sq_le (Y 0) (Y 1)
  | succ m ih =>
    intro Y
    rw [pow_succ' 2 (m + 1), oprod_two_mul, prod_range_two_mul, mul_comm 2, pow_mul]
    refine (pow_le_pow_left₀ (by positivity) (ih _) 2).trans ?_
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ih.tpow_mul_sq_le _ _

theorem tpow_mul_sq_le (m : ℕ) (X Y : Matrix n n ℂ) :
    tpow m (X * Y) ^ 2 ≤ tpow (m + 1) X * tpow (m + 1) Y :=
  (holder_dyadic m).tpow_mul_sq_le X Y

theorem trace_pow_le_aux (m : ℕ) {A C : Matrix n n ℂ} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (h : (C ^ (2 ^ (m + 1))).trace.re ≤ (C ^ (2 ^ (m + 1) - 1) * A).trace.re) :
    (C ^ (2 ^ (m + 1))).trace.re ≤ (A ^ (2 ^ (m + 1))).trace.re := by
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ (m + 1) = N + 1 := ⟨2 ^ (m + 1) - 1, by have := Nat.one_le_two_pow (n := m + 1); omega⟩
  have hu := tpow_nonneg m C
  have hv := tpow_nonneg m A
  have key := holder_dyadic m fun k => if k < N then C else A
  rw [hN, oprod_succ, Finset.prod_range_succ, oprod_congr (Y' := fun _ => C) fun k hk => by simp [hk],
    oprod_const, Finset.prod_congr rfl (g := fun _ => tpow m C) fun k hk => by
      simp [Finset.mem_range.1 hk]] at key
  simp only [lt_irrefl, ite_false, Finset.prod_const, Finset.card_range] at key
  rw [← tpow_of_isHermitian m hC, hN, Nat.add_sub_cancel] at h
  rw [← tpow_of_isHermitian m hC, ← tpow_of_isHermitian m hA]
  have h1 := (pow_le_pow_left₀ hu (h.trans (Complex.re_le_norm _)) (N + 1)).trans key
  rcases hu.eq_or_lt with h0 | h0
  · rw [← h0]; exact hv
  · rw [pow_succ] at h1
    exact le_of_mul_le_mul_left h1 (pow_pos h0 N)

/-- The inequality of Peierls and Bogoliubov, for the power `2^(m+1)`. -/
theorem trace_pow_le_of_trace_eq (m : ℕ) {A C : Matrix n n ℂ} (hA : A.IsHermitian)
    (hC : C.IsHermitian)
    (h : (C ^ (2 ^ (m + 1) - 1) * A).trace = (C ^ (2 ^ (m + 1))).trace) :
    (C ^ (2 ^ (m + 1))).trace.re ≤ (A ^ (2 ^ (m + 1))).trace.re :=
  trace_pow_le_aux m hA hC (by rw [h])

/-- The trace of a power is monotone. -/
theorem trace_pow_le_of_posSemidef (m : ℕ) {A C : Matrix n n ℂ} (hA : A.IsHermitian)
    (hC : C.PosSemidef) (h : (A - C).PosSemidef) :
    (C ^ (2 ^ (m + 1))).trace.re ≤ (A ^ (2 ^ (m + 1))).trace.re := by
  refine trace_pow_le_aux m hA hC.1 ?_
  have h1 := trace_mul_re_nonneg (hC.pow (2 ^ (m + 1) - 1)) h
  rw [mul_sub, ← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, Matrix.trace_sub,
    Complex.sub_re] at h1
  linarith

theorem tpow_mul_le (m : ℕ) {κ : ℝ} {K : Matrix n n ℂ} (F : Matrix n n ℂ)
    (hK : (((κ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Kᴴ * K).PosSemidef) :
    tpow (m + 1) (K * F) ≤ κ ^ (2 ^ (m + 2)) * tpow (m + 1) F := by
  have h1 : tpow (m + 1) (K * F) = ((Fᴴ * (Kᴴ * K) * F) ^ (2 ^ (m + 1))).trace.re := by
    rw [tpow, trace_mul_pow_comm, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have h2 : tpow (m + 1) F = ((Fᴴ * F) ^ (2 ^ (m + 1))).trace.re := by
    rw [tpow, trace_mul_pow_comm]
  have h3 : ((((κ ^ 2 : ℝ) : ℂ) • (Fᴴ * F)) ^ (2 ^ (m + 1))).trace.re =
      κ ^ (2 ^ (m + 2)) * ((Fᴴ * F) ^ (2 ^ (m + 1))).trace.re := by
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
      ← pow_mul, ← pow_succ']
  rw [h1, h2, ← h3]
  have hF := Matrix.isHermitian_conjTranspose_mul_self F
  refine trace_pow_le_of_posSemidef m ?_ ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hF.eq, Complex.star_def, Complex.conj_ofReal]
  · exact (Matrix.posSemidef_conjTranspose_mul_self K).conjTranspose_mul_mul_same F
  · have h4 := hK.conjTranspose_mul_mul_same F
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h4

end MeissnerFlux.Loops
