-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.LatticeOps

/-!
# Sums over small wave vectors
-/

@[expose] public section

namespace MeissnerFlux

section

variable {d L : ℕ} [NeZero d] [NeZero L]

/-- `𝓔(k) = 2d (1 - γ(k))`. -/
theorem bigE_eq_gam (k : Torus d L) : bigE k = 2 * d * (1 - gam k) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  unfold bigE gam
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- One term of `𝓔(k)` is at least `16 r² / L²` for the representative `r` with `|r| ≤ L/2`. -/
theorem term_lower (z : ZMod L) :
    16 * ((z.valMinAbs.natAbs : ℝ) / L) ^ 2 ≤ 2 - 2 * Real.cos (2 * Real.pi / L * z.val) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (z.val : ℤ) = z.valMinAbs + q * L := by
    have h1 : ((z.val : ℤ) : ZMod L) = ((z.valMinAbs : ℤ) : ZMod L) := by
      rw [ZMod.coe_valMinAbs, Int.cast_natCast, ZMod.natCast_zmod_val]
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1.symm
    exact ⟨q, by linarith⟩
  have hcos : Real.cos (2 * Real.pi / L * z.val) = Real.cos (2 * (Real.pi / L * z.valMinAbs)) := by
    have h2 : (z.val : ℝ) = z.valMinAbs + q * L := by exact_mod_cast hq
    rw [h2, show 2 * Real.pi / L * (z.valMinAbs + q * L) =
      2 * (Real.pi / L * z.valMinAbs) + q * (2 * Real.pi) by field_simp, Real.cos_add_int_mul_two_pi]
  have habs : |Real.pi / L * z.valMinAbs| = Real.pi / L * z.valMinAbs.natAbs := by
    rw [abs_mul, abs_of_pos (div_pos Real.pi_pos hL), Nat.cast_natAbs, Int.cast_abs]
  have hhalf : (z.valMinAbs.natAbs : ℝ) ≤ L / 2 := by
    have h3 := ZMod.natAbs_valMinAbs_le z
    have h4 : 2 * z.valMinAbs.natAbs ≤ L := by omega
    have h5 : (2 : ℝ) * z.valMinAbs.natAbs ≤ L := by exact_mod_cast h4
    linarith
  have hle : |Real.pi / L * z.valMinAbs| ≤ Real.pi / 2 := by
    rw [habs]
    calc Real.pi / L * z.valMinAbs.natAbs ≤ Real.pi / L * (L / 2) :=
          mul_le_mul_of_nonneg_left hhalf (div_pos Real.pi_pos hL).le
      _ = Real.pi / 2 := by field_simp
  have hsin := Real.mul_abs_le_abs_sin hle
  rw [habs] at hsin
  have hsin' : 2 * ((z.valMinAbs.natAbs : ℝ) / L) ≤ |Real.sin (Real.pi / L * z.valMinAbs)| := by
    refine le_trans (le_of_eq ?_) hsin
    field_simp
  have hsq := pow_le_pow_left₀ (by positivity) hsin' 2
  rw [sq_abs] at hsq
  rw [hcos, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi / L * z.valMinAbs)]

/-- The largest coordinate of a wave vector, in units of `2π / L`. -/
def supK (k : Torus d L) : ℕ := Finset.univ.sup fun j => (k j).valMinAbs.natAbs

theorem supK_pos {k : Torus d L} (hk : k ≠ 0) : 0 < supK k := by
  by_contra h
  apply hk
  funext j
  have h1 : (k j).valMinAbs.natAbs ≤ supK k :=
    Finset.le_sup (f := fun j => (k j).valMinAbs.natAbs) (Finset.mem_univ j)
  have h2 : (k j).valMinAbs = 0 := by omega
  exact (ZMod.valMinAbs_eq_zero _).1 h2

theorem term_nonneg (z : ZMod L) : 0 ≤ 2 - 2 * Real.cos (2 * Real.pi / L * z.val) := by
  linarith [Real.cos_le_one (2 * Real.pi / L * z.val)]

theorem bigE_lower (k : Torus d L) : 16 * ((supK k : ℝ) / L) ^ 2 ≤ bigE k := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun j => (k j).valMinAbs.natAbs
  have h1 : supK k = (k j).valMinAbs.natAbs := hj
  rw [h1]
  exact (term_lower (k j)).trans (Finset.single_le_sum
    (f := fun j => 2 - 2 * Real.cos (2 * Real.pi / L * (k j).val)) (fun j _ => term_nonneg (k j))
    (Finset.mem_univ j))

theorem bigE_pos {k : Torus d L} (hk : k ≠ 0) : 0 < bigE k := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have h1 : (0 : ℝ) < supK k := Nat.cast_pos.2 (supK_pos hk)
  exact lt_of_lt_of_le (by positivity) (bigE_lower k)

theorem bigEperp_pos {k : Torus d L} (hk : ∃ j, j ≠ 0 ∧ k j ≠ 0) : 0 < bigEperp k := by
  obtain ⟨j, hj, hkj⟩ := hk
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have h1 : (0 : ℝ) < (k j).valMinAbs.natAbs := by
    refine Nat.cast_pos.2 (Int.natAbs_pos.2 fun h => hkj ((ZMod.valMinAbs_eq_zero _).1 h))
  refine lt_of_lt_of_le (b := 16 * (((k j).valMinAbs.natAbs : ℝ) / L) ^ 2) (by positivity) ?_
  exact (term_lower (k j)).trans (Finset.single_le_sum
    (f := fun j => 2 - 2 * Real.cos (2 * Real.pi / L * (k j).val)) (fun j _ => term_nonneg (k j))
    (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩))

/-- The number of wave vectors with all coordinates below `n`. -/
theorem card_supK_lt {n : ℕ} (hn : 0 < n) :
    ((Finset.univ : Finset (Torus d L)).filter fun k => supK k < n).card ≤ (2 * n) ^ d := by
  have hone : ((Finset.univ : Finset (ZMod L)).filter fun z => z.valMinAbs.natAbs < n).card ≤
      2 * n := by
    have hinj : Set.InjOn (fun z : ZMod L => z.valMinAbs)
        ((Finset.univ : Finset (ZMod L)).filter fun z => z.valMinAbs.natAbs < n) :=
      fun z _ w _ h => ZMod.injective_valMinAbs h
    calc _ ≤ (Finset.Ioo (-(n : ℤ)) n).card := by
          refine Finset.card_le_card_of_injOn (fun z => z.valMinAbs) (fun z hz => ?_) hinj
          have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
          simp only [Finset.coe_Ioo, Set.mem_Ioo]
          omega
      _ ≤ 2 * n := by
          rw [Int.card_Ioo]
          omega
  calc _ ≤ (Fintype.piFinset fun _ : Fin d =>
        (Finset.univ : Finset (ZMod L)).filter fun z => z.valMinAbs.natAbs < n).card := by
        refine Finset.card_le_card fun k hk => Fintype.mem_piFinset.2 fun j => ?_
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        exact lt_of_le_of_lt (Finset.le_sup (f := fun j => (k j).valMinAbs.natAbs)
          (Finset.mem_univ j)) (Finset.mem_filter.1 hk).2
    _ ≤ (2 * n) ^ d := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact Nat.pow_le_pow_left hone d

/-- Dyadic shells: the sum of `|k|^{-a}` over `0 < |k| ≤ R`. -/
theorem sum_supK_le {a : ℕ} (had : a < d) {R : ℕ} (hR : 0 < R) :
    ∑ k ∈ (Finset.univ : Finset (Torus d L)).filter (fun k => k ≠ 0 ∧ supK k ≤ R),
      ((supK k : ℝ) ^ a)⁻¹ ≤ 4 ^ d * (2 * R : ℝ) ^ (d - a) := by
  set I := Nat.log 2 R with hI
  have hpoint : ∀ k ∈ (Finset.univ : Finset (Torus d L)).filter (fun k => k ≠ 0 ∧ supK k ≤ R),
      ((supK k : ℝ) ^ a)⁻¹ ≤ ∑ i ∈ Finset.range (I + 1),
        if supK k < 2 ^ (i + 1) then (((2 : ℝ) ^ i) ^ a)⁻¹ else 0 := by
    intro k hk
    obtain ⟨-, hk0, hkR⟩ := Finset.mem_filter.1 hk
    have hpos := supK_pos hk0
    set i := Nat.log 2 (supK k) with hi
    have hi1 : 2 ^ i ≤ supK k := Nat.pow_log_le_self 2 hpos.ne'
    have hi2 : supK k < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have hiI : i ∈ Finset.range (I + 1) := Finset.mem_range.2
      (Nat.lt_succ_of_le (Nat.log_mono_right hkR))
    have h1 : ((supK k : ℝ) ^ a)⁻¹ ≤ (((2 : ℝ) ^ i) ^ a)⁻¹ := by
      refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ a)
      exact_mod_cast hi1
    refine h1.trans ?_
    have h2 := Finset.single_le_sum (f := fun i =>
      if supK k < 2 ^ (i + 1) then (((2 : ℝ) ^ i) ^ a)⁻¹ else 0) (fun i _ => by
        split_ifs <;> positivity) hiI
    simpa only [hi2, if_true] using h2
  have hgeom : ∑ i ∈ Finset.range (I + 1), ((2 : ℝ) ^ (d - a)) ^ i ≤ ((2 : ℝ) ^ (d - a)) ^ (I + 1) := by
    have hx : (2 : ℝ) ≤ 2 ^ (d - a) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ one_le_two (by omega)
    generalize (2 : ℝ) ^ (d - a) = x at hx
    induction I + 1 with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have := pow_nonneg (zero_le_two.trans hx) m
      nlinarith
  calc _ ≤ ∑ k ∈ (Finset.univ : Finset (Torus d L)).filter (fun k => k ≠ 0 ∧ supK k ≤ R),
        ∑ i ∈ Finset.range (I + 1), (if supK k < 2 ^ (i + 1) then (((2 : ℝ) ^ i) ^ a)⁻¹ else 0) :=
        Finset.sum_le_sum hpoint
    _ ≤ ∑ k : Torus d L, ∑ i ∈ Finset.range (I + 1),
          (if supK k < 2 ^ (i + 1) then (((2 : ℝ) ^ i) ^ a)⁻¹ else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
          Finset.sum_nonneg fun i _ => ?_
        split_ifs <;> positivity
    _ = ∑ i ∈ Finset.range (I + 1),
          ((Finset.univ : Finset (Torus d L)).filter fun k => supK k < 2 ^ (i + 1)).card *
            (((2 : ℝ) ^ i) ^ a)⁻¹ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range (I + 1), 4 ^ d * ((2 : ℝ) ^ (d - a)) ^ i := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hc : (((Finset.univ : Finset (Torus d L)).filter
            fun k => supK k < 2 ^ (i + 1)).card : ℝ) ≤ (2 * 2 ^ (i + 1)) ^ d := by
          exact_mod_cast card_supK_lt (d := d) (L := L) (n := 2 ^ (i + 1)) (by positivity)
        refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq ?_)
        have hx : (0 : ℝ) < 2 ^ i := by positivity
        rw [show ((2 : ℝ) ^ (d - a)) ^ i = (2 ^ i) ^ (d - a) by rw [← pow_mul, ← pow_mul, mul_comm],
          show (2 : ℝ) * 2 ^ (i + 1) = 4 * 2 ^ i by ring, mul_pow, mul_assoc]
        congr 1
        generalize (2 : ℝ) ^ i = x at hx
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt had
        rw [show a + b + 1 - a = b + 1 by omega]
        field_simp
        ring
    _ ≤ 4 ^ d * ((2 : ℝ) ^ (d - a)) ^ (I + 1) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← pow_mul, mul_comm, pow_mul]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have h3 : 2 ^ I ≤ R := Nat.pow_log_le_self 2 hR.ne'
        have h4 : ((2 : ℝ) ^ I) ≤ R := by exact_mod_cast h3
        rw [pow_succ]
        linarith

/-- The mean of `𝓔(k)^{-a/2}` over the wave vectors with `γ(k) > 1 - κ`, for `a < d`. -/
theorem mean_supK_le {a : ℕ} (had : a < d) {κ : ℝ} (hκ : 0 < κ) :
    ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ Finset.univ.filter (fun k : Torus d L => k ≠ 0 ∧ 1 - κ < gam k),
      (((L : ℝ) / supK k) ^ a) ≤ 4 ^ d * (2 * (d * κ / 8).sqrt) ^ (d - a) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  set ρ := (d * κ / 8).sqrt with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  set R := ⌊(L : ℝ) * ρ⌋₊ with hRdef
  have hmem : ∀ k : Torus d L, 1 - κ < gam k → supK k ≤ R := by
    intro k hk
    refine Nat.le_floor ?_
    have h1 := bigE_lower k
    rw [bigE_eq_gam] at h1
    have h2 : ((supK k : ℝ) / L) ^ 2 ≤ d * κ / 8 := by
      have h3 : 2 * (d : ℝ) * (1 - gam k) ≤ 2 * d * κ :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h4 := Real.le_sqrt_of_sq_le h2
    rw [div_le_iff₀ hL] at h4
    rw [mul_comm]
    exact h4
  rcases Nat.eq_zero_or_pos R with h0 | hR
  · have hempty : (Finset.univ.filter fun k : Torus d L => k ≠ 0 ∧ 1 - κ < gam k) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun k _ hk => ?_
      have h1 := hmem k hk.2
      have h2 := supK_pos hk.1
      omega
    rw [hempty, Finset.sum_empty, mul_zero]
    positivity
  · have h1 : ∑ k ∈ Finset.univ.filter (fun k : Torus d L => k ≠ 0 ∧ 1 - κ < gam k),
        (((L : ℝ) / supK k) ^ a) ≤ (L : ℝ) ^ a * (4 ^ d * (2 * R : ℝ) ^ (d - a)) := by
      calc _ = (L : ℝ) ^ a * ∑ k ∈ Finset.univ.filter
            (fun k : Torus d L => k ≠ 0 ∧ 1 - κ < gam k), ((supK k : ℝ) ^ a)⁻¹ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by rw [div_pow, div_eq_mul_inv]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => by positivity)
              (sum_supK_le (d := d) (L := L) had hR)
            intro k hk
            obtain ⟨-, h2, h3⟩ := Finset.mem_filter.1 hk
            exact Finset.mem_filter.2 ⟨Finset.mem_univ k, h2, hmem k h3⟩
    have hRle : (R : ℝ) ≤ L * ρ := Nat.floor_le (by positivity)
    calc _ ≤ ((L : ℝ) ^ d)⁻¹ * ((L : ℝ) ^ a * (4 ^ d * (2 * R : ℝ) ^ (d - a))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((L : ℝ) ^ d)⁻¹ * ((L : ℝ) ^ a * (4 ^ d * (2 * (L * ρ)) ^ (d - a))) := by gcongr
      _ = _ := by
          obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt had
          rw [show a + b + 1 - a = b + 1 by omega, show 2 * ((L : ℝ) * ρ) = L * (2 * ρ) by ring,
            mul_pow (L : ℝ), show a + b + 1 = a + (b + 1) by ring, pow_add (L : ℝ) a]
          field_simp

theorem inv_sqrt_bigE_le {k : Torus d L} (hk : k ≠ 0) : (bigE k).sqrt⁻¹ ≤ (L : ℝ) / supK k := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have h1 : (0 : ℝ) < supK k := Nat.cast_pos.2 (supK_pos hk)
  have h2 : (supK k : ℝ) / L ≤ (bigE k).sqrt := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (bigE_lower k))
    nlinarith [sq_nonneg ((supK k : ℝ) / L)]
  rw [← inv_div]
  exact inv_anti₀ (by positivity) h2

theorem inv_bigE_le {k : Torus d L} (hk : k ≠ 0) : (bigE k)⁻¹ ≤ ((L : ℝ) / supK k) ^ 2 := by
  have h := inv_sqrt_bigE_le hk
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  rwa [inv_pow, Real.sq_sqrt (bigE_pos hk).le] at h2

end

/-- The mean of `𝓔(k)^{-1/2}` over the small wave vectors is small, uniformly in `L`. -/
theorem sum_inv_sqrt_bigE {d : ℕ} [NeZero d] (hd : d = 2 ∨ d = 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ (L : ℕ) [NeZero L], ((L : ℝ) ^ d)⁻¹ *
      ∑ k ∈ Finset.univ.filter (fun k : Torus d L => k ≠ 0 ∧ 1 - κ < gam k), (bigE k).sqrt⁻¹ ≤ ε := by
  have hlim : ∃ κ : ℝ, 0 < κ ∧ (4 : ℝ) ^ d * (2 * (d * κ / 8).sqrt) ^ (d - 1) ≤ ε := by
    have hc : Filter.Tendsto (fun κ : ℝ => 4 ^ d * (2 * (d * κ / 8).sqrt) ^ (d - 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Continuous fun κ : ℝ => (4 : ℝ) ^ d * (2 * (d * κ / 8).sqrt) ^ (d - 1) := by fun_prop
      have h2 := h1.tendsto 0
      have h3 : (4 : ℝ) ^ d * (2 * (d * (0 : ℝ) / 8).sqrt) ^ (d - 1) = 0 := by
        rcases hd with rfl | rfl <;> simp
      rw [h3] at h2
      exact tendsto_nhdsWithin_of_tendsto_nhds h2
    obtain ⟨κ, h1, h2⟩ := ((hc.eventually (ge_mem_nhds hε)).and self_mem_nhdsWithin).exists
    exact ⟨κ, h2, h1⟩
  obtain ⟨κ, hκ, hle⟩ := hlim
  refine ⟨κ, hκ, fun L _ => le_trans ?_ hle⟩
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by positivity))
    (mean_supK_le (d := d) (L := L) (a := 1) (by omega) hκ)
  rw [pow_one]
  exact inv_sqrt_bigE_le (Finset.mem_filter.1 hk).2.1

/-- In three dimensions the same is true for `𝓔(k)^{-1}`. -/
theorem sum_inv_bigE {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ (L : ℕ) [NeZero L], ((L : ℝ) ^ 3)⁻¹ *
      ∑ k ∈ Finset.univ.filter (fun k : Torus 3 L => k ≠ 0 ∧ 1 - κ < gam k), (bigE k)⁻¹ ≤ ε := by
  have hlim : ∃ κ : ℝ, 0 < κ ∧ (4 : ℝ) ^ 3 * (2 * ((3 : ℕ) * κ / 8 : ℝ).sqrt) ^ (3 - 2) ≤ ε := by
    have hc : Filter.Tendsto (fun κ : ℝ => (4 : ℝ) ^ 3 * (2 * ((3 : ℕ) * κ / 8 : ℝ).sqrt) ^ (3 - 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Continuous fun κ : ℝ => (4 : ℝ) ^ 3 * (2 * ((3 : ℕ) * κ / 8 : ℝ).sqrt) ^ (3 - 2) := by
        fun_prop
      have h2 := h1.tendsto 0
      have h3 : (4 : ℝ) ^ 3 * (2 * ((3 : ℕ) * (0 : ℝ) / 8 : ℝ).sqrt) ^ (3 - 2) = 0 := by simp
      rw [h3] at h2
      exact tendsto_nhdsWithin_of_tendsto_nhds h2
    obtain ⟨κ, h1, h2⟩ := ((hc.eventually (ge_mem_nhds hε)).and self_mem_nhdsWithin).exists
    exact ⟨κ, h2, h1⟩
  obtain ⟨κ, hκ, hle⟩ := hlim
  refine ⟨κ, hκ, fun L _ => le_trans ?_ hle⟩
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by positivity))
    (mean_supK_le (d := 3) (L := L) (a := 2) (by omega) hκ)
  exact inv_bigE_le (Finset.mem_filter.1 hk).2.1

end MeissnerFlux
