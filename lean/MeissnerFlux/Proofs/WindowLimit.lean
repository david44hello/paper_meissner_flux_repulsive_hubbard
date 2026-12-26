-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.WindowCompare

/-!
# The limit of fine slices: bounds, the case without sources, and the reflection inequality
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux.Win

open scoped Matrix Matrix.Norms.L2Operator
open Filter Topology

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

theorem Zsrc_eq (S : CellData C) (t' h s γ : ℝ) (n M : ℕ) (A : Bond d L → ℝ)
    (φ : Fin n → Bond d L → ℝ) :
    Zsrc S t' h s γ n M A φ = (List.ofFn fun w => winO S t' h s γ A (φ w) M).prod.trace := rfl

theorem exists_Zsrc_bound (S : CellData C) (t' h s γ : ℝ) (n : ℕ) (A : Bond d L → ℝ)
    (φ : Fin n → Bond d L → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, ‖Zsrc S t' h s γ n M A φ‖ ≤ K := by
  simp only [Zsrc_eq]
  exact exists_trace_bound (fun w M => winO S t' h s γ A (φ w) M)
    fun w => bdd_winO S t' h s γ A (φ w)

/-! ### The case without sources -/

theorem srcProd_zero (S : CellData C) (t' s γ : ℝ) (M : ℕ) (A : Bond d L → ℝ) :
    srcProd S t' s γ M A 0 = 1 := by
  unfold srcProd
  refine List.prod_eq_one fun X hX => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hX
  simp [srcFactor]

theorem winO_zero (S : CellData C) (t' h s γ : ℝ) (A : Bond d L → ℝ) {M : ℕ} (hM : 0 < M) :
    winO S t' h s γ A 0 M = NormedSpace.exp (((-s : ℝ) : ℂ) • hamGen S t' h A) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hf : ∀ τ : Fin M, fib (∅ : Finset (Event M (PLetter d L C))) τ = ∅ := fun τ => by simp [fib]
  rw [winO_eq, srcProd_zero, act_one]
  unfold winV
  rw [windowVec_eq]
  simp only [hf, slOp_empty, Matrix.mul_one]
  rw [List.ofFn_const, List.prod_replicate, halfSlice_eq, ← pow_two, ← pow_mul,
    ← Matrix.exp_nsmul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  congr 1
  push_cast
  field_simp

theorem norm_trace_exp {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {X : Matrix n n ℂ}
    (hX : X.IsHermitian) : ‖(NormedSpace.exp X).trace‖ = (NormedSpace.exp X).trace.re := by
  have h1 := trace_exp_pos hX
  have h2 : starRingEnd ℂ (NormedSpace.exp X).trace = (NormedSpace.exp X).trace := by
    have := Matrix.trace_conjTranspose (NormedSpace.exp X)
    rw [hX.exp.eq] at this
    exact this.symm
  have h3 : (NormedSpace.exp X).trace.im = 0 := Complex.conj_eq_iff_im.1 h2
  rw [← Complex.abs_re_eq_norm.2 h3, abs_of_pos h1]

theorem Zsrc_zero (S : CellData C) (t' h s γ : ℝ) (n : ℕ) (A : Bond d L → ℝ) {M : ℕ}
    (hM : 0 < M) : ‖Zsrc S t' h s γ n M A 0‖ = partitionGen S (n * s) t' h A := by
  have h1 : Zsrc S t' h s γ n M A 0 =
      (NormedSpace.exp (((-(n * s) : ℝ) : ℂ) • hamGen S t' h A)).trace := by
    rw [Zsrc_eq]
    have h2 : (fun w : Fin n => winO S t' h s γ A ((0 : Fin n → Bond d L → ℝ) w) M) =
        fun _ => NormedSpace.exp (((-s : ℝ) : ℂ) • hamGen S t' h A) :=
      funext fun w => winO_zero S t' h s γ A hM
    rw [h2, List.ofFn_const, List.prod_replicate, ← Matrix.exp_nsmul]
    congr 2
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    push_cast
    ring
  have h3 : (((-(n * s) : ℝ) : ℂ) • hamGen S t' h A).IsHermitian :=
    IsHermitian.real_smul_complex (hamGen_isHermitian S t' h A) _
  rw [h1, norm_trace_exp h3]
  unfold partitionGen
  congr 4
  push_cast
  ring

/-! ### The reflection inequality -/

theorem limsup_Zsrc_sq_le (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) {t' s : ℝ} (ht' : 0 < t')
    (hs : 0 < s) (h γ : ℝ) (n : ℕ) (j : Fin d) (a : ZMod L) (A : Bond d L → ℝ)
    (φ : Fin n → Bond d L → ℝ) :
    limsup (fun M : ℕ => ‖Zsrc S t' h s γ n M A φ‖) atTop ^ 2 ≤
      limsup (fun M : ℕ => ‖Zsrc S t' h s γ n M (foldL j a A) (fun w => foldL j a (φ w))‖) atTop *
        limsup (fun M : ℕ => ‖Zsrc S t' h s γ n M (foldR j a A) (fun w => foldR j a (φ w))‖)
          atTop := by
  obtain ⟨τ, W, hτ, hW⟩ := exists_mirror_data S hL hL4 j a
  -- the partition function with the adapted slices
  set Z' : (Bond d L → ℝ) → (Fin n → Bond d L → ℝ) → ℕ → ℝ := fun B ψ M =>
    ‖(List.ofFn fun w => winT hW hL t' h s γ M B (ψ w)).prod.trace‖ with hZ'
  have hdiff : ∀ B ψ, Tendsto (fun M => |‖Zsrc S t' h s γ n M B ψ‖ - Z' B ψ M|) atTop (𝓝 0) :=
    fun B ψ => tendsto_trace_sub (fun w M => winO S t' h s γ B (ψ w) M)
      (fun w M => winT hW hL t' h s γ M B (ψ w)) (fun w => bdd_winO S t' h s γ B (ψ w))
      (fun w => bdd_winT hW hL t' h γ ht' hs B (ψ w))
      fun w => tendsto_winO_sub hW hτ hL hL4 t' h γ ht' hs B (ψ w)
  have hbd : ∀ B ψ, ∃ K : ℝ, 0 ≤ K ∧ ∀ M, Z' B ψ M ≤ K := fun B ψ =>
    exists_trace_bound (fun w M => winT hW hL t' h s γ M B (ψ w))
      fun w => bdd_winT hW hL t' h γ ht' hs B (ψ w)
  have hker : ∀ᶠ M : ℕ in atTop, Z' A φ M ^ 2 ≤
      Z' (foldL j a A) (fun w => foldL j a (φ w)) M *
        Z' (foldR j a A) (fun w => foldR j a (φ w)) M := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    exact (IsKer.ofFn hW.unitary (fun X hX => hW.mirror_mem hL hX) hW.mirror_parity _ _ _
      fun w => isKer_winT hW hL hL4 ht' hs hM h γ A (φ w)).norm_trace_sq_le hW.unitary
        fun X hX => hW.mirror_mem hL hX
  obtain ⟨K₀, hK₀, hb₀⟩ := hbd A φ
  obtain ⟨K₁, hK₁, hb₁⟩ := exists_Zsrc_bound S t' h s γ n (foldL j a A) fun w => foldL j a (φ w)
  obtain ⟨K₂, hK₂, hb₂⟩ := exists_Zsrc_bound S t' h s γ n (foldR j a A) fun w => foldR j a (φ w)
  set δ := fun M => |‖Zsrc S t' h s γ n M A φ‖ - Z' A φ M| with hδ
  set δ₁ := fun M => |‖Zsrc S t' h s γ n M (foldL j a A) (fun w => foldL j a (φ w))‖ -
    Z' (foldL j a A) (fun w => foldL j a (φ w)) M| with hδ₁
  set δ₂ := fun M => |‖Zsrc S t' h s γ n M (foldR j a A) (fun w => foldR j a (φ w))‖ -
    Z' (foldR j a A) (fun w => foldR j a (φ w)) M| with hδ₂
  have t0 : Tendsto δ atTop (𝓝 0) := hdiff _ _
  have t1 : Tendsto δ₁ atTop (𝓝 0) := hdiff _ _
  have t2 : Tendsto δ₂ atTop (𝓝 0) := hdiff _ _
  refine limsup_sq_le (K := K₁ + K₂) (e := fun M => 2 * K₀ * δ M + δ M * δ M + K₁ * δ₂ M +
    K₂ * δ₁ M + δ₁ M * δ₂ M) (fun M => norm_nonneg _) (fun M => norm_nonneg _)
    (fun M => norm_nonneg _) (fun M => (hb₁ M).trans (by linarith))
    (fun M => (hb₂ M).trans (by linarith)) ?_ ?_
  · simpa using ((((t0.const_mul (2 * K₀)).add (t0.mul t0)).add (t2.const_mul K₁)).add
      (t1.const_mul K₂)).add (t1.mul t2)
  · filter_upwards [hker] with M hM
    have d0 : ‖Zsrc S t' h s γ n M A φ‖ ≤ Z' A φ M + δ M := by
      have := le_abs_self (‖Zsrc S t' h s γ n M A φ‖ - Z' A φ M)
      simp only [hδ]
      linarith
    have d1 : Z' (foldL j a A) (fun w => foldL j a (φ w)) M ≤
        ‖Zsrc S t' h s γ n M (foldL j a A) (fun w => foldL j a (φ w))‖ + δ₁ M := by
      have := neg_abs_le (‖Zsrc S t' h s γ n M (foldL j a A) (fun w => foldL j a (φ w))‖ -
        Z' (foldL j a A) (fun w => foldL j a (φ w)) M)
      simp only [hδ₁]
      linarith
    have d2 : Z' (foldR j a A) (fun w => foldR j a (φ w)) M ≤
        ‖Zsrc S t' h s γ n M (foldR j a A) (fun w => foldR j a (φ w))‖ + δ₂ M := by
      have := neg_abs_le (‖Zsrc S t' h s γ n M (foldR j a A) (fun w => foldR j a (φ w))‖ -
        Z' (foldR j a A) (fun w => foldR j a (φ w)) M)
      simp only [hδ₂]
      linarith
    have p0 : 0 ≤ δ M := abs_nonneg _
    have p1 : 0 ≤ δ₁ M := abs_nonneg _
    have p2 : 0 ≤ δ₂ M := abs_nonneg _
    have q0 : 0 ≤ Z' A φ M := norm_nonneg _
    have q2 : 0 ≤ Z' (foldR j a A) (fun w => foldR j a (φ w)) M := norm_nonneg _
    have r1 := hb₁ M
    have r2 := hb₂ M
    have r0 := hb₀ M
    set f := ‖Zsrc S t' h s γ n M A φ‖
    set f₁ := ‖Zsrc S t' h s γ n M (foldL j a A) (fun w => foldL j a (φ w))‖
    set f₂ := ‖Zsrc S t' h s γ n M (foldR j a A) (fun w => foldR j a (φ w))‖
    have hf₁ : 0 ≤ f₁ := norm_nonneg _
    calc f ^ 2 ≤ (Z' A φ M + δ M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) d0 2
      _ = Z' A φ M ^ 2 + 2 * Z' A φ M * δ M + δ M * δ M := by ring
      _ ≤ (f₁ + δ₁ M) * (f₂ + δ₂ M) + 2 * K₀ * δ M + δ M * δ M := by
          have g1 := hM.trans (mul_le_mul d1 d2 q2 (add_nonneg hf₁ p1))
          have g2 := mul_le_mul_of_nonneg_right r0 p0
          linarith
      _ ≤ f₁ * f₂ + (2 * K₀ * δ M + δ M * δ M + K₁ * δ₂ M + K₂ * δ₁ M + δ₁ M * δ₂ M) := by
          have g1 := mul_le_mul_of_nonneg_right r1 p2
          have g2 := mul_le_mul_of_nonneg_right r2 p1
          linarith

end MeissnerFlux.Win
