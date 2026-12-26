-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.DefsLoops
public import MeissnerFlux.Proofs.ModeAlg
public import MeissnerFlux.Proofs.LoopsFock
public import MeissnerFlux.Proofs.LoopsCount

/-!
# Single electrons do not wind: proof of Theorem 11.1

The proof follows the paper with a finite number `2^(m+1)` of time steps, and all inequalities
are exact for each such number:
* `LoopsTrace`: Hoelder's inequality for traces and the inequality of Peierls and Bogoliubov;
* `LoopsComb`: histories of hops, their loops, and the sign of a history;
* `LoopsCount`: the sum over the winding loops;
* `LoopsExpand`: the expansion in loops for an abstract system of hops;
* `LoopsExp`, `LoopsCells`, `LoopsFock`: the electrons, the gauge transformation and the energy of
  the odd cells.
Here the limit of infinitely many time steps is taken.
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix Matrix.Norms.L2Operator

namespace LoopSystem

variable {d L : ℕ} [NeZero d] [NeZero L] {ι : Type} [Fintype ι]

/-! ### Bonds -/

theorem unitVec_injective (hL : 3 ≤ L) {j j' : Fin d}
    (h : (unitVec j : Torus d L) = unitVec j') : j = j' := by
  have : Fact (1 < L) := ⟨by omega⟩
  by_contra hne
  have h1 := congrFun h j
  simp [unitVec, hne] at h1

theorem unitVec_ne_zero (hL : 3 ≤ L) (j : Fin d) : (unitVec j : Torus d L) ≠ 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  intro h
  have h1 := congrFun h j
  simp [unitVec] at h1

theorem bond_ext (hL : 3 ≤ L) (b b' : Torus d L × Fin d)
    (h : ∀ x, (x = bp b ∨ x = bq b) ↔ (x = bp b' ∨ x = bq b')) : b = b' := by
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨x, j⟩ := b
  obtain ⟨x', j'⟩ := b'
  simp only [bp, bq] at h
  rcases (h x).1 (Or.inl rfl) with h1 | h1
  · subst h1
    rcases (h (x + unitVec j)).1 (Or.inr rfl) with h2 | h2
    · exact absurd (add_eq_left.1 h2) (unitVec_ne_zero hL j)
    · rw [unitVec_injective hL (add_left_cancel h2)]
  · exfalso
    rcases (h x').2 (Or.inl rfl) with h2 | h2
    · rw [h2] at h1
      exact unitVec_ne_zero hL j' (left_eq_add.1 h1)
    · have h3 : (unitVec j' + unitVec j : Torus d L) = 0 := by
        rw [h1, add_assoc] at h2
        exact left_eq_add.1 h2
      have h4 := congrFun h3 j
      by_cases hj : j = j'
      · subst hj
        have h5 : ((2 : ℕ) : ZMod L) = 0 := by
          simp only [unitVec, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h4
          rw [← h4]
          norm_num
        have h6 := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 L).1 h5)
        omega
      · simp [unitVec, hj] at h4

open scoped Classical in
theorem card_bonds_le (x : Torus d L) :
    (Finset.univ.filter fun b : Torus d L × Fin d => x = bp b ∨ x = bq b).card ≤ 2 * d := by
  have h1 : (Finset.univ.filter fun b : Torus d L × Fin d => x = bp b ∨ x = bq b) ⊆
      (Finset.univ.image fun j : Fin d => (x, j)) ∪
        Finset.univ.image fun j : Fin d => (x - unitVec j, j) := by
    rintro ⟨y, j⟩ hb
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases (Finset.mem_filter.1 hb).2 with h | h
    · exact Or.inl ⟨j, Finset.mem_univ j, by rw [h]; rfl⟩
    · refine Or.inr ⟨j, Finset.mem_univ j, ?_⟩
      rw [h]
      simp [bq]
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
  rw [two_mul]
  refine add_le_add ?_ ?_ <;>
    exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])

open scoped Classical in
theorem card_onPlane :
    (Finset.univ.filter (OnPlane : Torus d L × Fin d → Prop)).card ≤ L ^ (d - 1) := by
  have h1 : Fintype.card ({j : Fin d // j ≠ 0} → ZMod L) = L ^ (d - 1) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [← h1, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun b j => b.1 j.1) (fun _ _ => Finset.mem_univ _) ?_
  rintro ⟨x, j⟩ hb ⟨x', j'⟩ hb' h
  obtain ⟨h2, h3⟩ : j = 0 ∧ x 0 = -1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
  obtain ⟨h4, h5⟩ : j' = 0 ∧ x' 0 = -1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hb')).2
  refine Prod.ext (funext fun i => ?_) (h2.trans h4.symm)
  by_cases hi : i = 0
  · rw [hi]
    exact h3.trans h5.symm
  · exact congrFun h ⟨i, hi⟩

/-! ### Winding loops are long -/

section Long

variable {T : Type*} [Fintype T]

open scoped Classical in
/-- `1` if the hop `h` goes from the layer `a` to the layer `a + 1`, modulo two. -/
noncomputable def layerHop (h : Option (Torus d L × Fin d)) (a : ZMod L) : ZMod 2 :=
  if ∃ b, h = some b ∧ b.2 = 0 ∧ b.1 0 = a then 1 else 0

open scoped Classical in
theorem sum_layer (hL : 3 ≤ L) (h : Option (Torus d L × Fin d)) (a : ZMod L) :
    (∑ x : Torus d L, if x 0 = a then (if Loops.Touch bp bq h x then (1 : ZMod 2) else 0) else 0) =
      layerHop h a + layerHop h (a - 1) := by
  rcases h with _ | b
  · simp [Loops.Touch, layerHop]
  · have hpq := bp_ne_bq hL b
    have h1 : ∀ x : Torus d L,
        (if x 0 = a then (if Loops.Touch bp bq (some b) x then (1 : ZMod 2) else 0) else 0) =
          (if x = bp b then (if bp b 0 = a then 1 else 0) else 0) +
            (if x = bq b then (if bq b 0 = a then 1 else 0) else 0) := by
      intro x
      have h2 : Loops.Touch bp bq (some b) x ↔ x = bp b ∨ x = bq b := by simp [Loops.Touch]
      have h5 : Loops.Touch bp bq (some b) (bp b) := ⟨b, rfl, Or.inl rfl⟩
      have h6 : Loops.Touch bp bq (some b) (bq b) := ⟨b, rfl, Or.inr rfl⟩
      by_cases h3 : x = bp b
      · simp [h3, h5, hpq]
      · by_cases h4 : x = bq b
        · simp [h4, h6, hpq.symm]
        · simp [h2, h3, h4]
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
    by_cases hb : b.2 = 0
    · have h2 : bq b 0 = b.1 0 + 1 := by simp [bq, unitVec, hb]
      have h3 : b.1 0 + 1 = a ↔ b.1 0 = a - 1 := eq_sub_iff_add_eq.symm
      simp only [layerHop, h2, h3, bp, Option.some.injEq, exists_eq_left', hb, true_and]
      congr!
    · have h2 : bq b 0 = b.1 0 := by simp [bq, unitVec, Ne.symm hb]
      simp only [layerHop, h2, bp, Option.some.injEq, exists_eq_left', hb, false_and, ite_false,
        add_zero]
      exact CharTwo.add_self_eq_zero _

/-- A loop with an odd number of hops on the plane has at least `L` hops. -/
theorem le_hops (hL : 3 ≤ L) (P : Equiv.Perm T)
    (γ : Loops.Conf (Torus d L) (Torus d L × Fin d) T) (hγ : Loops.IsLoop bp bq P OnPlane γ) :
    L ≤ Loops.hops γ := by
  classical
  let cnt : ZMod L → ZMod 2 := fun a => ∑ k, layerHop (γ k).2 a
  have hstep : ∀ a, cnt a = cnt (a - 1) := by
    intro a
    have h1 : ∀ k x, (if Loops.Touch bp bq (γ k).2 x then (1 : ZMod 2) else 0) =
        (if x ∈ (γ (P k)).1 then 1 else 0) + if x ∈ (γ k).1 then 1 else 0 := by
      intro k x
      by_cases ht : Loops.Touch bp bq (γ k).2 x
      · have h2 := hγ.1.touched ht
        by_cases h3 : x ∈ (γ k).1 <;> simp [ht, h2, h3]
      · have h2 := hγ.1.not_touched ht
        by_cases h3 : x ∈ (γ k).1
        · simp only [ht, h2, h3, ite_true, ite_false]
          exact (CharTwo.add_self_eq_zero _).symm
        · simp [ht, h2, h3]
    let f : T → ZMod 2 := fun k => ∑ x : Torus d L,
      if x 0 = a then (if x ∈ (γ k).1 then (1 : ZMod 2) else 0) else 0
    have h2 : cnt a + cnt (a - 1) = ∑ k, (f (P k) + f k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← sum_layer hL, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [h1]
      split_ifs <;> simp
    rw [Finset.sum_add_distrib, Equiv.sum_comp P f, CharTwo.add_self_eq_zero] at h2
    exact CharTwo.add_eq_zero.1 h2
  have hplane : cnt (-1) = 1 := by
    have h1 : cnt (-1) = ((Loops.planeHops OnPlane γ : ℕ) : ZMod 2) := by
      simp only [cnt, layerHop, Finset.sum_boole, Loops.planeHops]
      refine congrArg (fun s : Finset T => ((s.card : ℕ) : ZMod 2)) (Finset.ext fun k => ?_)
      rw [Finset.mem_filter, Finset.mem_filter]
      rfl
    rw [h1]
    exact (ZMod.natCast_eq_one_iff_odd).2 hγ.2.2
  have hall : ∀ n : ℕ, cnt (-1 + n) = 1 := by
    intro n
    induction n with
    | zero => simpa using hplane
    | succ n ih =>
      rw [hstep, ← ih]
      congr 1
      push_cast
      ring
  have hex : ∀ a : ZMod L, ∃ k b, (γ k).2 = some b ∧ b.2 = 0 ∧ b.1 0 = a := by
    intro a
    have h1 := hall (a + 1).val
    rw [ZMod.natCast_zmod_val, neg_add_cancel_comm_assoc] at h1
    by_contra hcon
    have h2 : cnt a = 0 := Finset.sum_eq_zero fun k _ =>
      ite_eq_right fun ⟨b, hb⟩ => hcon ⟨k, b, hb⟩
    rw [h2] at h1
    exact zero_ne_one h1
  choose k b hb using hex
  have h1 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (ZMod L)))
    (t := Finset.univ.filter fun k => (γ k).2 ≠ none) k
    (fun a _ => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [(hb a).1]⟩))
    (fun a _ a' _ h => by
      have h2 := (hb a).1
      rw [h, (hb a').1] at h2
      rw [← (hb a).2.2, ← (hb a').2.2, Option.some_injective _ h2])
  rw [Finset.card_univ, ZMod.card] at h1
  refine h1.trans (le_of_eq ?_)
  unfold Loops.hops
  congr!

end Long

variable (S : LoopSystem d L ι)

/-! ### Finitely many time steps -/

theorem stepU_add_pi (hL : 3 ≤ L) (δ t' θ : ℝ) :
    (S.hopData hL δ t' (θ + Real.pi)).stepU ∅ = (S.hopData hL δ t' θ).flipStep OnPlane := by
  classical
  have h1 : ∀ b, (S.hopData hL δ t' (θ + Real.pi)).K b =
      (if OnPlane b then (-1 : ℂ) else 1) • (S.hopData hL δ t' θ).K b := fun b => by
    change ((δ * t' : ℝ) : ℂ) • S.hopG (θ + Real.pi) b =
      (if OnPlane b then (-1 : ℂ) else 1) • ((δ * t' : ℝ) : ℂ) • S.hopG θ b
    rw [S.hopG_add_pi, smul_comm]
  simp only [Loops.HopData.stepU, Loops.HopData.flipStep, Finset.notMem_empty, not_false_eq_true,
    and_self, Finset.filter_true, h1]
  rfl

open scoped ComplexOrder in
/-- The bound for the partition functions with finitely many time steps. -/
theorem trace_step_le (hL : 3 ≤ L) {t' κ β : ℝ} (ht' : 0 < t')
    (hκ : ∀ θ x j, ‖S.hopFlux θ x j‖ ≤ κ) (hr : 8 * d * κ * t' / S.g ≤ 1 / 2) (θ : ℝ)
    (hβ : 0 < β) (hβ' : 2 / S.g * Real.log (2 ^ Fintype.card ι) ≤ β) (m : ℕ) :
    ((S.hopData hL (β / 2 ^ (m + 1)) t' (θ + Real.pi)).stepU ∅ ^ (2 ^ (m + 1))).trace.re ≤
      Real.exp (β * (S.g / d * (L : ℝ) ^ (d - 1) * (8 * d * κ * t' / S.g) ^ L)) *
        ((S.hopData hL (β / 2 ^ (m + 1)) t' θ).stepU ∅ ^ (2 ^ (m + 1))).trace.re := by
  classical
  have hg := S.g_pos
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (hκ 0 0 0)
  set δ : ℝ := β / 2 ^ (m + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hNδ : (2 : ℝ) ^ (m + 1) * δ = β := by rw [hδ]; field_simp
  set D := S.hopData hL δ t' θ with hD
  set a : ℝ := δ * t' * κ with ha
  have ha0 : 0 ≤ a := by positivity
  set u : ℝ := S.g * δ / 2 with hu
  have hu0 : 0 < u := by positivity
  set z : ℝ := Real.exp (-u) with hz
  have hz0 : 0 ≤ z := (Real.exp_pos _).le
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set r : ℝ := 8 * d * κ * t' / S.g with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hnorm : ∀ b, (((a ^ 2 : ℝ) : ℂ) • (1 : Op (LMode d L ι)) -
      (D.K b)ᴴ * D.K b).PosSemidef := by
    intro b
    have h1 := (S.hopG_norm hL hκ θ b).smul (show (0 : ℂ) ≤ (((δ * t') ^ 2 : ℝ) : ℂ) by
      exact_mod_cast sq_nonneg (δ * t'))
    have h2 : D.K b = ((δ * t' : ℝ) : ℂ) • S.hopG θ b := rfl
    rw [smul_sub, smul_smul] at h1
    rw [h2, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal]
    convert h1 using 3
    · rw [ha]; push_cast; ring
    · push_cast; ring
  have hzN : z ^ (2 ^ (m + 1)) = Real.exp (-(S.g * β / 2)) := by
    rw [hz, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    rw [hu, ← hNδ]
    ring
  have hQ : 2 ^ Fintype.card ι * Real.exp (-(((2 ^ (m + 1) : ℕ) : ℝ) * δ * S.g)) ≤
      z ^ (2 ^ (m + 1)) := by
    push_cast
    rw [hzN, hNδ]
    have h1 : Real.log (2 ^ Fintype.card ι) ≤ S.g * β / 2 := by
      have h2 := mul_le_mul_of_nonneg_left hβ' (show 0 ≤ S.g / 2 by positivity)
      have h3 : S.g / 2 * (2 / S.g * Real.log (2 ^ Fintype.card ι)) =
          Real.log (2 ^ Fintype.card ι) := by field_simp
      rw [h3] at h2
      linarith
    have h2 : (2 : ℝ) ^ Fintype.card ι ≤ Real.exp (S.g * β / 2) := by
      rw [← Real.exp_log (show (0 : ℝ) < 2 ^ Fintype.card ι by positivity)]
      exact Real.exp_le_exp.2 h1
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  have hdec := S.hopData_dec hL (2 ^ (m + 1)) ⟨2 ^ m, by ring⟩ δ t' θ hδ0.le hQ
  have hmain := D.trace_flipStep_le m ha0 hz0 (bp_ne_bq hL) OnPlane hnorm hdec
  have hstep : 2 * ((2 * d : ℕ) : ℝ) * a * z ≤ r * (1 - z) := by
    have h1 : 2 * ((2 * d : ℕ) : ℝ) * a = r * u := by
      rw [ha, hrdef, hu]; push_cast; field_simp; ring
    have h2 : u * z ≤ 1 - z := by
      have h3 : (u + 1) * z ≤ Real.exp u * z :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) hz0
      rw [hz, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ← hz] at h3
      linarith
    rw [h1, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hr0
  have hsum := Loops.sum_weight_le (S := Equiv.addRight (1 : Fin (2 ^ (m + 1)))) (bp_ne_bq hL)
    (bond_ext hL) OnPlane (show 2 ≤ L by omega) (fun γ hγ => le_hops hL _ γ hγ)
    (D := 2 * d) (fun x => by convert card_bonds_le (d := d) (L := L) x) ha0 hz0 hz1 hr0 hr hstep
  have hZ0 : 0 ≤ (D.stepU ∅ ^ (2 ^ (m + 1))).trace.re := by
    rw [← Loops.tpow_of_isHermitian m (D.stepU_isHermitian ∅)]
    exact Loops.tpow_nonneg _ _
  rw [S.stepU_add_pi]
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ hZ0)
  have hw : ∀ γ : Loops.Conf (Torus d L) (Torus d L × Fin d) (Fin (2 ^ (m + 1))),
      0 ≤ Loops.weight a z γ := fun γ => by unfold Loops.weight; positivity
  calc ∏ γ ∈ Loops.loops bp bq (Equiv.addRight (1 : Fin (2 ^ (m + 1)))) OnPlane,
        (1 + 2 * Loops.weight a z γ)
      ≤ ∏ γ ∈ Loops.loops bp bq (Equiv.addRight (1 : Fin (2 ^ (m + 1)))) OnPlane,
          Real.exp (2 * Loops.weight a z γ) :=
        Finset.prod_le_prod₀ (fun γ _ => by have := hw γ; positivity) fun γ _ => by
          rw [add_comm]; exact Real.add_one_le_exp _
    _ = Real.exp (2 * ∑ γ ∈ Loops.loops bp bq (Equiv.addRight (1 : Fin (2 ^ (m + 1)))) OnPlane,
          Loops.weight a z γ) := by rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h1 : ((Finset.univ.filter (OnPlane : Torus d L × Fin d → Prop)).card : ℝ) ≤
            (L : ℝ) ^ (d - 1) := by exact_mod_cast card_onPlane
        have h2 : (0 : ℝ) ≤ Fintype.card (Fin (2 ^ (m + 1))) * (4 * a * r ^ (L - 1)) := by
          positivity
        have h3 := mul_le_mul_of_nonneg_right h1 h2
        have h4 : 2 * ((L : ℝ) ^ (d - 1) *
            (Fintype.card (Fin (2 ^ (m + 1))) * (4 * a * r ^ (L - 1)))) =
              β * (S.g / d * (L : ℝ) ^ (d - 1) * r ^ L) := by
          have h5 : r ^ L = r ^ (L - 1) * r := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [h5, Fintype.card_fin, ← hNδ, ha]
          push_cast
          have h6 : S.g / d * r = 8 * κ * t' := by rw [hrdef]; field_simp
          calc _ = 2 ^ (m + 1) * δ * (L : ℝ) ^ (d - 1) * r ^ (L - 1) * (8 * κ * t') := by ring
            _ = _ := by rw [← h6]; ring
        rw [← h4]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ h3) two_pos.le
        rw [← mul_assoc]
        convert hsum using 1

/-! ### The limit of infinitely many time steps -/

theorem tendsto_trace_step (hL : 3 ≤ L) (t' β θ : ℝ) :
    Filter.Tendsto (fun m : ℕ =>
      ((S.hopData hL (β / 2 ^ (m + 1)) t' θ).stepU ∅ ^ (2 ^ (m + 1))).trace.re) Filter.atTop
      (nhds (NormedSpace.exp ((-β : ℂ) • S.ham t' θ)).trace.re) := by
  set H₀ : Op (LMode d L ι) := ∑ x, S.h x with hH₀
  set H₁ : Op (LMode d L ι) := ∑ b, S.hopG θ b with hH₁
  have h1 := Loops.tendsto_trotter_pow ((-β * t' : ℂ) • H₁) ((-β / 2 : ℂ) • H₀)
    ((-β / 2 : ℂ) • H₀)
  have h2 : Filter.Tendsto (fun m : ℕ => 2 ^ (m + 1)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℕ)) one_lt_two).comp (Filter.tendsto_add_atTop_nat 1)
  have h3 := h1.comp h2
  have hcont : Continuous fun X : Op (LMode d L ι) => X.trace.re :=
    Complex.continuous_re.comp (continuous_id.matrix_trace)
  have h4 := (hcont.tendsto _).comp h3
  have h5 : (-β * t' : ℂ) • H₁ + (-β / 2 : ℂ) • H₀ + (-β / 2 : ℂ) • H₀ =
      (-β : ℂ) • (H₀ + (t' : ℂ) • H₁) := by module
  rw [h5] at h4
  rw [S.trace_exp_ham hL]
  refine h4.congr fun m => ?_
  simp only [Function.comp_apply]
  congr 1
  set E := (S.hopData hL (β / 2 ^ (m + 1)) t' θ).E with hE
  have h6 : NormedSpace.exp ((((2 ^ (m + 1) : ℕ) : ℂ))⁻¹ • (-β / 2 : ℂ) • H₀) = E := by
    rw [smul_smul]
    change _ = NormedSpace.exp (((-(β / 2 ^ (m + 1) / 2) : ℝ) : ℂ) • ∑ x, S.h x)
    congr 2
    push_cast
    field_simp
  have h7 : (S.hopData hL (β / 2 ^ (m + 1)) t' θ).stepU ∅ =
      E * ((1 + (((2 ^ (m + 1) : ℕ) : ℂ))⁻¹ • (-β * t' : ℂ) • H₁) * E) := by
    have h8 : (1 : Op (LMode d L ι)) + (((2 ^ (m + 1) : ℕ) : ℂ))⁻¹ • (-β * t' : ℂ) • H₁ =
        1 - ∑ b, (S.hopData hL (β / 2 ^ (m + 1)) t' θ).K b := by
      change _ = 1 - ∑ b, ((β / 2 ^ (m + 1) * t' : ℝ) : ℂ) • S.hopG θ b
      rw [← Finset.smul_sum, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 2
      push_cast
      field_simp
    rw [h8, ← Matrix.mul_assoc]
    simp [Loops.HopData.stepU, hE]
  rw [h6, h7, Loops.trace_mul_pow_comm E, Matrix.mul_assoc]

theorem hopFlux_isHermitian (θ : ℝ) (x : Torus d L) (j : Fin d) :
    (S.hopFlux θ x j).IsHermitian := by
  unfold hopFlux
  split_ifs
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, add_comm, star_exp_I,
      ← star_exp_I, star_star]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

theorem ham_isHermitian (t' θ : ℝ) : (S.ham t' θ).IsHermitian := by
  refine (S.sum_h_isHermitian _).add (Loops.isHermitian_real_smul ?_ t')
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ => (S.hopFlux_isHermitian θ x j).eq

theorem trace_exp_add_two_pi (hL : 3 ≤ L) (a : ℂ) (t' θ : ℝ) :
    (NormedSpace.exp (a • S.ham t' (θ + Real.pi + Real.pi))).trace =
      (NormedSpace.exp (a • S.ham t' θ)).trace := by
  classical
  have h1 : ∀ b, S.hopG (θ + Real.pi + Real.pi) b = S.hopG θ b := fun b => by
    rw [S.hopG_add_pi, S.hopG_add_pi, smul_smul]
    split_ifs <;> simp
  rw [S.trace_exp_ham hL, S.trace_exp_ham hL]
  simp only [h1]

theorem trace_exp_le (hL : 3 ≤ L) {t' κ β : ℝ} (ht' : 0 < t')
    (hκ : ∀ θ x j, ‖S.hopFlux θ x j‖ ≤ κ) (hr : 8 * d * κ * t' / S.g ≤ 1 / 2) (θ : ℝ)
    (hβ : 0 < β) (hβ' : 2 / S.g * Real.log (2 ^ Fintype.card ι) ≤ β) :
    (NormedSpace.exp ((-β : ℂ) • S.ham t' (θ + Real.pi))).trace.re ≤
      Real.exp (β * (S.g / d * (L : ℝ) ^ (d - 1) * (8 * d * κ * t' / S.g) ^ L)) *
        (NormedSpace.exp ((-β : ℂ) • S.ham t' θ)).trace.re :=
  le_of_tendsto_of_tendsto' (S.tendsto_trace_step hL t' β (θ + Real.pi))
    ((S.tendsto_trace_step hL t' β θ).const_mul _)
    fun m => S.trace_step_le hL ht' hκ hr θ hβ hβ' m

end LoopSystem

/-! ### The free energy -/

/-- The free energy converges to the lowest eigenvalue for `T → 0`. -/
private theorem tendsto_freeEnergyAt {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    Filter.Tendsto (fun T : ℝ => freeEnergyAt T H) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (freeEnergyAt 0 H)) := by
  have h0 : freeEnergyAt 0 H = sInf (spectrum ℝ H) := ite_eq_left rfl
  set e := sInf (spectrum ℝ H) with he
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hbd : ∀ T : ℝ, 0 < T → e - T * Real.log (Fintype.card n) ≤ freeEnergyAt T H ∧
      freeEnergyAt T H ≤ e := by
    intro T hT
    have h1 := Loops.trace_exp_bounds hH (β := 1 / T) (by positivity)
    have h2 : freeEnergyAt T H =
        -T * Real.log (NormedSpace.exp ((-((1 / T : ℝ) : ℂ)) • H)).trace.re := by
      rw [freeEnergyAt, ite_eq_right hT.ne']
      push_cast
      rfl
    rw [← he] at h1
    rw [h2]
    set Z := (NormedSpace.exp ((-((1 / T : ℝ) : ℂ)) • H)).trace.re with hZ
    have hZ0 : 0 < Z := (Real.exp_pos _).trans_le h1.1
    have h3 : -(1 / T) * e ≤ Real.log Z := (Real.le_log_iff_exp_le hZ0).2 h1.1
    have h4 : Real.log Z ≤ Real.log (Fintype.card n) + -(1 / T) * e := by
      have h5 := Real.log_le_log hZ0 h1.2
      rwa [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp] at h5
    have h5 : T * (-(1 / T) * e) = -e := by field_simp
    have h6 := mul_le_mul_of_nonneg_left h3 hT.le
    have h7 := mul_le_mul_of_nonneg_left h4 hT.le
    rw [mul_add] at h7
    rw [h5] at h6 h7
    constructor <;> linarith
  rw [h0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun T : ℝ =>
    e - T * Real.log (Fintype.card n)) (h := fun _ => e) ?_ tendsto_const_nhds ?_ ?_
  · have h1 : Filter.Tendsto (fun T : ℝ => e - T * Real.log (Fintype.card n)) (nhds 0)
        (nhds (e - 0 * Real.log (Fintype.card n))) :=
      (tendsto_const_nhds.sub (Filter.tendsto_id.mul_const _))
    rw [zero_mul, sub_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · exact Filter.eventually_of_mem self_mem_nhdsWithin fun T hT => (hbd T hT).1
  · exact Filter.eventually_of_mem self_mem_nhdsWithin fun T hT => (hbd T hT).2

/-- Theorem 11.1 for positive temperatures. -/
theorem period_pi_pos {d L : ℕ} [NeZero d] [NeZero L] (hL : 3 ≤ L) {ι : Type} [Fintype ι]
    (S : LoopSystem d L ι) {t' κ : ℝ} (ht' : 0 < t')
    (hκ : ∀ θ x j, ‖S.hopFlux θ x j‖ ≤ κ) (hr : 8 * d * κ * t' / S.g ≤ 1 / 2) (θ T : ℝ)
    (hT : 0 < T) (hT' : T * (2 / S.g * Real.log (2 ^ Fintype.card ι)) ≤ 1) :
    |freeEnergyAt T (S.ham t' (θ + Real.pi)) - freeEnergyAt T (S.ham t' θ)| ≤
      S.g / d * (L : ℝ) ^ (d - 1) * (8 * d * κ * t' / S.g) ^ L := by
  set ε := S.g / d * (L : ℝ) ^ (d - 1) * (8 * d * κ * t' / S.g) ^ L with hε
  have hβ : (0 : ℝ) < 1 / T := by positivity
  have hβ' : 2 / S.g * Real.log (2 ^ Fintype.card ι) ≤ 1 / T := by
    rw [le_div_iff₀ hT, mul_comm]
    exact hT'
  have hF : ∀ θ, freeEnergyAt T (S.ham t' θ) =
      -T * Real.log (NormedSpace.exp ((-((1 / T : ℝ) : ℂ)) • S.ham t' θ)).trace.re := by
    intro θ
    rw [freeEnergyAt, ite_eq_right hT.ne']
    push_cast
    rfl
  have hpos : ∀ θ, 0 < (NormedSpace.exp ((-((1 / T : ℝ) : ℂ)) • S.ham t' θ)).trace.re := fun θ =>
    (Real.exp_pos _).trans_le (Loops.trace_exp_bounds (S.ham_isHermitian t' θ) hβ.le).1
  have hle : ∀ θ, Real.log (NormedSpace.exp ((-((1 / T : ℝ) : ℂ)) •
      S.ham t' (θ + Real.pi))).trace.re ≤
        1 / T * ε + Real.log (NormedSpace.exp ((-((1 / T : ℝ) : ℂ)) • S.ham t' θ)).trace.re := by
    intro θ
    have h1 := Real.log_le_log (hpos _) (S.trace_exp_le hL ht' hκ hr θ hβ hβ')
    rwa [Real.log_mul (Real.exp_pos _).ne' (hpos θ).ne', Real.log_exp] at h1
  have h1 := hle θ
  have h2 := hle (θ + Real.pi)
  rw [S.trace_exp_add_two_pi hL] at h2
  rw [hF, hF]
  set l₁ := Real.log (NormedSpace.exp ((-((1 / T : ℝ) : ℂ)) • S.ham t' (θ + Real.pi))).trace.re
  set l₀ := Real.log (NormedSpace.exp ((-((1 / T : ℝ) : ℂ)) • S.ham t' θ)).trace.re
  have h3 : T * (1 / T * ε) = ε := by field_simp
  have h4 := mul_le_mul_of_nonneg_left h1 hT.le
  have h5 := mul_le_mul_of_nonneg_left h2 hT.le
  rw [mul_add, h3] at h4 h5
  rw [abs_le]
  constructor <;> linarith

/-- **Theorem 11.1.** -/
theorem period_pi {d L : ℕ} [NeZero d] [NeZero L] (hL : 3 ≤ L) {ι : Type} [Fintype ι]
    [Nonempty ι] (S : LoopSystem d L ι) {t' κ : ℝ} (ht' : 0 < t')
    (hκ : ∀ θ x j, ‖S.hopFlux θ x j‖ ≤ κ) (hr : 8 * d * κ * t' / S.g ≤ 1 / 2) (θ T : ℝ)
    (hT : 0 ≤ T) (hT' : T * (2 / S.g * Real.log (2 ^ Fintype.card ι)) ≤ 1) :
    |freeEnergyAt T (S.ham t' (θ + Real.pi)) - freeEnergyAt T (S.ham t' θ)| ≤
      S.g / d * (L : ℝ) ^ (d - 1) * (8 * d * κ * t' / S.g) ^ L := by
  rcases hT.eq_or_lt with rfl | hT0
  · have h1 := ((tendsto_freeEnergyAt (S.ham_isHermitian t' (θ + Real.pi))).sub
      (tendsto_freeEnergyAt (S.ham_isHermitian t' θ))).abs
    refine le_of_tendsto h1 ?_
    have h2 : Filter.Tendsto (fun T : ℝ => T * (2 / S.g * Real.log (2 ^ Fintype.card ι)))
        (nhds 0) (nhds (0 * (2 / S.g * Real.log (2 ^ Fintype.card ι)))) :=
      Filter.tendsto_id.mul_const _
    rw [zero_mul] at h2
    have h3 := (h2.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
      (eventually_le_nhds (zero_lt_one (α := ℝ)))
    filter_upwards [h3, self_mem_nhdsWithin] with T h4 h5
    exact period_pi_pos hL S ht' hκ hr θ T h5 h4
  · exact period_pi_pos hL S ht' hκ hr θ T hT0 hT'

end MeissnerFlux
