-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.LawEngine
public import MeissnerFlux.Proofs.LawGauge
public import MeissnerFlux.Proofs.Chess
public import MeissnerFlux.Defs

/-!
# The law of the electrons that cross the plane, for the lattice model
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux.Law

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Arithmetic of the layers -/

section Arithmetic

variable {d L : ℕ} [NeZero d] [NeZero L]

theorem val_sub_one_add_one {u : ZMod L} (hu : u ≠ 0) : (u - 1).val + 1 = u.val := by
  have h0 : u.val ≠ 0 := fun h => hu ((ZMod.val_eq_zero u).1 h)
  have hlt := ZMod.val_lt u
  have h : u - 1 = ((u.val - 1 : ℕ) : ZMod L) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
  rw [h, ZMod.val_cast_of_lt (by omega)]
  omega

theorem val_neg_one_add_one : (-1 : ZMod L).val + 1 = L := by
  have h0 := NeZero.ne L
  have h : (-1 : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [h, ZMod.val_cast_of_lt (by omega)]
  omega

theorem natCast_half_add_half (hL : Even L) :
    ((L / 2 : ℕ) : ZMod L) + ((L / 2 : ℕ) : ZMod L) = 0 := by
  obtain ⟨k, hk⟩ := hL
  rw [← Nat.cast_add, show L / 2 + L / 2 = L by omega, ZMod.natCast_self]

/-- The right half is the left half for the other plane. -/
theorem leftHalf_compl (hL : Even L) (j : Fin d) (a : ZMod L) :
    (leftHalf j a : Set (Torus d L))ᶜ = leftHalf j (a + ((L / 2 : ℕ) : ZMod L)) := by
  ext x
  have h0 := NeZero.ne L
  have hlt := ZMod.val_lt (a - x j)
  have h1 : a + ((L / 2 : ℕ) : ZMod L) - x j = (a - x j) + ((L / 2 : ℕ) : ZMod L) := by ring
  obtain ⟨k, hk⟩ := hL
  have h2 : ((L / 2 : ℕ) : ZMod L).val = L / 2 := ZMod.val_cast_of_lt (by omega)
  simp only [leftHalf, Set.mem_compl_iff, Set.mem_ofPred_eq, h1, ZMod.val_add, h2]
  by_cases h : (a - x j).val < L / 2
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

end Arithmetic

/-! ### Norms -/

section Norm

variable {M : Type*} [Fintype M] [LinearOrder M]

private theorem norm_map_conj_le {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    ‖X.map (starRingEnd ℂ)‖ ≤ ‖X‖ := by
  rw [Matrix.l2_opNorm_def (X.map (starRingEnd ℂ))]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have hconj : ∀ u : n → ℂ, ‖WithLp.toLp 2 (fun i => starRingEnd ℂ (u i))‖ = ‖WithLp.toLp 2 u‖ := by
    intro u
    simp [EuclideanSpace.norm_eq]
  have h1 := X.l2_opNorm_mulVec fun i => starRingEnd ℂ (v i)
  have h2 : (X.map (starRingEnd ℂ)) *ᵥ (WithLp.ofLp v) =
      fun i => starRingEnd ℂ ((X *ᵥ fun k => starRingEnd ℂ (v k)) i) := by
    funext i
    simp [Matrix.mulVec, dotProduct, map_sum]
  change ‖WithLp.toLp 2 ((X.map (starRingEnd ℂ)) *ᵥ (WithLp.ofLp v))‖ ≤ _
  rw [h2, hconj]
  exact h1.trans_eq (by rw [hconj])

theorem norm_mirror_le {W : Op M} (hW : Wᴴ * W = 1) (X : Op M) : ‖mirror W X‖ ≤ ‖X‖ := by
  have h1 : ‖W‖ = 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self W
    rw [hW, CStarRing.norm_one] at h
    nlinarith [norm_nonneg W]
  have h2 : ‖Wᴴ‖ = 1 := by rw [Matrix.l2_opNorm_conjTranspose, h1]
  unfold mirror
  calc ‖W * X.map (starRingEnd ℂ) * Wᴴ‖ ≤ ‖W‖ * ‖X.map (starRingEnd ℂ)‖ * ‖Wᴴ‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖X‖ := by rw [h1, h2, one_mul, mul_one]; exact norm_map_conj_le X

private theorem norm_star_dotProduct_mulVec_le {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (v : n → ℂ) : ‖star v ⬝ᵥ (X *ᵥ v)‖ ≤ ‖X‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 v) (WithLp.toLp 2 (X *ᵥ v))
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  refine h.trans ?_
  calc ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (X *ᵥ v)‖
      ≤ ‖WithLp.toLp 2 v‖ * (‖X‖ * ‖WithLp.toLp 2 v‖) :=
        mul_le_mul_of_nonneg_left (X.l2_opNorm_mulVec v) (norm_nonneg _)
    _ = _ := by ring

private theorem norm_trace_mul_exp_le {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (X : Matrix n n ℂ) :
    ‖(X * NormedSpace.exp H).trace‖ ≤ ‖X‖ * (NormedSpace.exp H).trace.re := by
  have hh : ((1 / 2 : ℝ) • H).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, hH.eq]
    simp
  set B := NormedSpace.exp ((1 / 2 : ℝ) • H) with hB
  have hBH : Bᴴ = B := hh.exp.eq
  have h2 : NormedSpace.exp H = B * Bᴴ := by
    rw [hBH, hB, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num
  have h3 : (X * (B * Bᴴ)).trace = ∑ i, star (fun k => B k i) ⬝ᵥ (X *ᵥ fun k => B k i) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    rfl
  have h4 : (B * Bᴴ).trace.re = ∑ i, ‖WithLp.toLp 2 fun k => B k i‖ ^ 2 := by
    rw [Matrix.trace_mul_comm, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h2, h3, h4, Finset.mul_sum]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => norm_star_dotProduct_mulVec_le X _)

theorem norm_gibbs_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (β : ℝ)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (X : Matrix n n ℂ) : ‖gibbs β H X‖ ≤ ‖X‖ := by
  have hβH : ((-β : ℂ) • H).IsHermitian := by
    simpa using IsHermitian.real_smul_complex hH (-β)
  have hpos := trace_exp_pos hβH
  unfold gibbs
  rw [norm_div, div_le_iff₀ (hpos.trans_le (Complex.re_le_norm _))]
  exact (norm_trace_mul_exp_le hβH X).trans
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (norm_nonneg _))

theorem trace_exp_eq_ofReal {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}
    (hX : X.IsHermitian) : (NormedSpace.exp X).trace = ((NormedSpace.exp X).trace.re : ℂ) := by
  have h : starRingEnd ℂ (NormedSpace.exp X).trace = (NormedSpace.exp X).trace := by
    rw [starRingEnd_apply, ← Matrix.trace_conjTranspose, hX.exp.eq]
  exact (Complex.conj_eq_iff_re.1 h).symm

end Norm

/-! ### The flux through one plane -/

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]

/-- The law of the hops through the plane `x_1 = a` for the lattice model. The half of the operator
`X` begins at one of the two planes. -/
theorem plane_law (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) (β t' : ℝ) (a a' : ZMod L)
    (ha : a = a' ∨ a = a' + (L / 2 : ℕ)) {F : ℝ → Bond d L → ℝ}
    (hF : ∀ η b, F η b = if b.2 = 0 ∧ b.1 0 = a then η else 0) {X : Op (Mode d L C)}
    (hX : X ∈ modeAlg (cellModes C (leftHalf 0 a'))) (hXe : IsEvenOp X) (θ : ℝ) :
    partitionGen S β t' 0 (F 0) - partitionGen S β t' 0 (F (2 * θ)) ≤
        4 * (partitionGen S β t' 0 (F 0) - partitionGen S β t' 0 (F θ)) ∧
      ∃ W : Op (Mode d L C), Wᴴ * W = 1 ∧
        ‖(X * NormedSpace.exp ((-β : ℂ) • hamGen S t' 0 (F θ))).trace -
            (X * NormedSpace.exp ((-β : ℂ) • hamGen S t' 0 (F 0))).trace‖ ^ 2 ≤
          (X * mirror W X * NormedSpace.exp ((-β : ℂ) • hamGen S t' 0 (F 0))).trace.re *
            (2 * (partitionGen S β t' 0 (F 0) - partitionGen S β t' 0 (F θ))) := by
  classical
  obtain ⟨τ, W, hτ, hW⟩ := exists_mirror_data (C := C) S hL hL4 (0 : Fin d) a'
  set P := leftHalf (0 : Fin d) a' with hP
  let n : CutIndex C (0 : Fin d) a' → ℤ := fun r =>
    (if r.2.2.2 then 1 else -1) * ((if r.1.1.1 ∈ P then 1 else -1) *
      (if r.1.1.1 0 = a then 1 else 0))
  have hphase : ∀ η, cutPhase (C := C) 0 a' (F η) = fun r => η * n r := by
    intro η
    funext r
    have h2 : r.1.1.2 = 0 := (isCut_cases hL hL4 r.1.2).1
    simp only [cutPhase, cutOrient, hF, h2, true_and, n]
    push_cast
    split_ifs <;> ring
  have hzero : ∀ η (b : Bond d L), ((b.1 ∈ P ∧ bondEnd b ∈ P) ∨ (b.1 ∉ P ∧ bondEnd b ∉ P)) →
      F η b = 0 := by
    intro η b hb
    rw [hF, ite_eq_right]
    rintro ⟨h1, h2⟩
    have hc := leftHalf_bond_cases hL hL4 (0 : Fin d) b.2 a' b.1
    rcases ha with ha | ha
    · have h3 := hc.1.2 ⟨h1, h2.trans ha⟩
      exact hb.elim (fun h => h3.2 h.2) fun h => h.1 h3.1
    · have h3 := hc.2.2 ⟨h1, h2.trans ha⟩
      exact hb.elim (fun h => h3.1 h.1) fun h => h.2 h3.2
  have hreal : starRingEnd ℂ (-β : ℂ) = -β := by simp
  have hmY : mirror W ((-β : ℂ) • halfHam S t' 0 P 0) = (-β : ℂ) • halfHam S t' 0 Pᶜ 0 := by
    rw [Mir.smul, hreal, hW.halfHam_eq hτ hL hL4 t' 0 0 0 fun b _ _ => by simp]
  have hE : ∀ η, NormedSpace.exp ((-β : ℂ) • hamGen S t' 0 (F η)) =
      NormedSpace.exp ((-β : ℂ) • halfHam S t' 0 P 0 + mirror W ((-β : ℂ) • halfHam S t' 0 P 0) +
        cutTerm W (β * t') (cutOp (C := C) 0 a') fun r => η * n r) := by
    intro η
    congr 1
    rw [hmY, ← hphase, ← hW.cut_sum hτ hL hL4, hamGen_eq_halves S t' 0 0 a' (F η), smul_add,
      smul_add, halfHam_congr S t' 0 (leftHalf 0 a') (A := F η) (A' := 0)
        fun b h1 h2 => hzero η b (Or.inl ⟨h1, h2⟩),
      halfHam_congr S t' 0 (leftHalf 0 a')ᶜ (A := F η) (A' := 0)
        fun b h1 h2 => hzero η b (Or.inr ⟨h1, h2⟩)]
  have key := law_bounds (S := cellModes C P) hW.unitary (fun A hA => hW.mirror_mem hL hA)
    hW.mirror_parity hX hXe (Y := (-β : ℂ) • halfHam S t' 0 P 0)
    (Subalgebra.smul_mem _ (halfHam_mem S t' 0 P 0) _) ((isEvenOp_halfHam S t' 0 P 0).smul _)
    (β * t') (cutOp (C := C) 0 a')
    (fun r => by
      have hm : (⟨leftEnd 0 a' r.1.1, r.2.1, r.2.2.1⟩ : Mode d L C) ∈ cellModes C P :=
        leftEnd_mem hL hL4 r.1.2
      unfold cutOp
      split_ifs
      · exact cre_mem_modeAlg hm
      · exact ann_mem_modeAlg hm)
    (fun r => by
      unfold cutOp
      split_ifs
      · exact isOddOp_cre _
      · exact isOddOp_ann _)
    n hE θ
  exact ⟨key.1, W, hW.unitary, key.2⟩

/-- The mean values of an operator of one half change only a little with the flux. -/
theorem gibbs_plane_sub_le (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) (β : ℝ)
    (t' : ℝ) (a a' : ZMod L) (ha : a = a' ∨ a = a' + (L / 2 : ℕ)) {F : ℝ → Bond d L → ℝ}
    (hF : ∀ η b, F η b = if b.2 = 0 ∧ b.1 0 = a then η else 0) {X : Op (Mode d L C)}
    (hX : X ∈ modeAlg (cellModes C (leftHalf 0 a'))) (hXe : IsEvenOp X) (θ : ℝ) :
    ‖gibbs β (hamGen S t' 0 (F θ)) X - gibbs β (hamGen S t' 0 (F 0)) X‖ ≤
      4 * Real.sqrt (1 - partitionGen S β t' 0 (F θ) / partitionGen S β t' 0 (F 0)) * ‖X‖ := by
  obtain ⟨-, W, hW, hsq⟩ := plane_law S hL hL4 β t' a a' ha hF hX hXe θ
  have hpos := fun η => partitionGen_pos S β t' 0 (F η)
  have hle : partitionGen S β t' 0 (F θ) ≤ partitionGen S β t' 0 (F 0) := by
    have h0 : F 0 = 0 := by
      funext b
      rw [hF]
      simp
    rw [h0]
    exact partitionGen_le_zero S hL hL4 β t' 0 _
  have htr : ∀ η, (NormedSpace.exp ((-β : ℂ) • hamGen S t' 0 (F η))).trace =
      (partitionGen S β t' 0 (F η) : ℂ) := fun η => by
    refine trace_exp_eq_ofReal ?_
    simpa using IsHermitian.real_smul_complex (hamGen_isHermitian S t' 0 (F η)) (-β)
  have hgθ := norm_gibbs_le β (hamGen_isHermitian S t' 0 (F θ)) X
  have hg0 := norm_gibbs_le β (hamGen_isHermitian S t' 0 (F 0)) (X * mirror W X)
  have hXX : ‖X * mirror W X‖ ≤ ‖X‖ ^ 2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mirror_le hW X) (norm_nonneg _))
  unfold gibbs at hgθ hg0 ⊢
  rw [htr] at hgθ hg0
  rw [htr, htr]
  set Zθ := partitionGen S β t' 0 (F θ) with hZθ
  set Z0 := partitionGen S β t' 0 (F 0) with hZ0
  set tθ := (X * NormedSpace.exp ((-β : ℂ) • hamGen S t' 0 (F θ))).trace with htθ
  set t0 := (X * NormedSpace.exp ((-β : ℂ) • hamGen S t' 0 (F 0))).trace with ht0
  set tt := (X * mirror W X * NormedSpace.exp ((-β : ℂ) • hamGen S t' 0 (F 0))).trace with htt
  have hZθp : 0 < Zθ := hpos θ
  have hZ0p : 0 < Z0 := hpos 0
  have hnn : 0 ≤ ‖X‖ := norm_nonneg X
  have htt' : tt.re ≤ ‖X‖ ^ 2 * Z0 := by
    rw [norm_div, Complex.norm_of_nonneg hZ0p.le, div_le_iff₀ hZ0p] at hg0
    exact (Complex.re_le_norm _).trans (hg0.trans (mul_le_mul_of_nonneg_right hXX hZ0p.le))
  set r := 1 - Zθ / Z0 with hr
  have hr0 : 0 ≤ r := sub_nonneg.2 ((div_le_one hZ0p).2 hle)
  have hr1 : r ≤ 1 := sub_le_self _ (div_pos hZθp hZ0p).le
  have hZr : Z0 - Zθ = r * Z0 := by
    rw [hr, sub_mul, one_mul, div_mul_cancel₀ _ hZ0p.ne']
  have hs := Real.sq_sqrt hr0
  have hs0 := Real.sqrt_nonneg r
  have hs1 : r ≤ Real.sqrt r := by
    have h1 : Real.sqrt r ≤ 1 := Real.sqrt_le_one.2 hr1
    nlinarith
  have hD : ‖tθ - t0‖ ≤ 2 * Real.sqrt r * ‖X‖ * Z0 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc ‖tθ - t0‖ ^ 2 ≤ tt.re * (2 * (Z0 - Zθ)) := hsq
      _ ≤ ‖X‖ ^ 2 * Z0 * (2 * (r * Z0)) := by
          rw [hZr]
          exact mul_le_mul_of_nonneg_right htt' (by positivity)
      _ ≤ (2 * Real.sqrt r * ‖X‖ * Z0) ^ 2 := by
          have h1 : (2 * Real.sqrt r * ‖X‖ * Z0) ^ 2 = 4 * r * (‖X‖ ^ 2 * Z0 ^ 2) := by
            rw [mul_pow, mul_pow, mul_pow, hs]
            ring
          rw [h1]
          nlinarith [mul_nonneg hr0 (mul_nonneg (sq_nonneg ‖X‖) (sq_nonneg Z0))]
  have hsplit : tθ / Zθ - t0 / Z0 = (r : ℂ) * (tθ / Zθ) + (tθ - t0) / Z0 := by
    have h1 : (Zθ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hZθp.ne'
    have h2 : (Z0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hZ0p.ne'
    rw [hr]
    push_cast
    field_simp
    ring
  rw [hsplit]
  calc ‖(r : ℂ) * (tθ / Zθ) + (tθ - t0) / Z0‖
      ≤ r * ‖tθ / Zθ‖ + ‖tθ - t0‖ / Z0 := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_div (tθ - t0), Complex.norm_of_nonneg hr0,
          Complex.norm_of_nonneg hZ0p.le]
    _ ≤ Real.sqrt r * ‖X‖ + 2 * Real.sqrt r * ‖X‖ := by
        refine add_le_add ?_ ((div_le_iff₀ hZ0p).2 hD)
        exact mul_le_mul hs1 hgθ (norm_nonneg _) hs0
    _ ≤ 4 * Real.sqrt r * ‖X‖ := by nlinarith [mul_nonneg hs0 hnn]

end MeissnerFlux.Law
