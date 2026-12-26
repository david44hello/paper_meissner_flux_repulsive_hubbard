-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Defs

/-!
# Reflections of the torus and the signs of the hopping (Lemma 2.2, conditions on the signs)
-/

@[expose] public section

namespace MeissnerFlux

variable {d L : ℕ} [NeZero d] [NeZero L]

/-- The reflection at the two planes perpendicular to `e_j` of which one lies between the layers
`x_j = a` and `x_j = a + 1`. -/
def refl (j : Fin d) (a : ZMod L) (x : Torus d L) : Torus d L :=
  Function.update x j (2 * a + 1 - x j)

/-- The left half: the `L / 2` layers `a - L/2 + 1, ..., a`. -/
def leftHalf (j : Fin d) (a : ZMod L) : Set (Torus d L) := {x | (a - x j).val < L / 2}

/-! ### Arithmetic in `ZMod L` -/

omit [NeZero d] in
private theorem two_le_of_even (hL : Even L) : 2 ≤ L := by
  have h0 := NeZero.ne L
  obtain ⟨k, hk⟩ := hL
  omega

private theorem val_one_of_even (hL : Even L) : (1 : ZMod L).val = 1 := by
  have : Fact (1 < L) := ⟨two_le_of_even hL⟩
  exact ZMod.val_one L

private theorem val_neg_one_eq : (-1 : ZMod L).val = L - 1 := by
  cases L with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n => simp

private theorem val_eq_iff (u : ZMod L) : u.val = L - 1 ↔ u = -1 := by
  rw [← val_neg_one_eq (L := L)]
  exact (ZMod.val_injective L).eq_iff

private theorem val_neg_sub_one (u : ZMod L) : (-u - 1).val = L - 1 - u.val := by
  have hu := ZMod.val_lt u
  have h : (-u - 1 : ZMod L) = ((L - 1 - u.val : ℕ) : ZMod L) := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring
  rw [h, ZMod.val_cast_of_lt (by omega)]

private theorem val_sub_one (hL : Even L) (u : ZMod L) :
    (u - 1).val = if u.val = 0 then L - 1 else u.val - 1 := by
  split_ifs with h
  · rw [(ZMod.val_eq_zero u).1 h, zero_sub, val_neg_one_eq]
  · have h1 := val_one_of_even hL
    rw [ZMod.val_sub (by omega), h1]

omit [NeZero L] in
private theorem half_add_half (hL : Even L) :
    ((L / 2 : ℕ) : ZMod L) + ((L / 2 : ℕ) : ZMod L) = 0 := by
  obtain ⟨k, hk⟩ := hL
  rw [← Nat.cast_add, show L / 2 + L / 2 = L by omega, ZMod.natCast_self]

private theorem sgn_add (hL : Even L) (u v : ZMod L) :
    (-1 : ℤˣ) ^ (u + v).val = (-1) ^ u.val * (-1) ^ v.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.mod_add_div (u.val + v.val) L]
  rw [pow_add, pow_mul, hL.neg_one_pow, one_pow, mul_one]

private theorem sgn_add_one (hL : Even L) (u : ZMod L) :
    (-1 : ℤˣ) ^ (u + 1).val = -(-1) ^ u.val := by
  rw [sgn_add hL, val_one_of_even hL, pow_one, mul_neg_one]

private theorem sgn_refl (hL : Even L) (a u : ZMod L) :
    (-1 : ℤˣ) ^ (2 * a + 1 - u).val = -(-1) ^ u.val := by
  have h : (-1 : ℤˣ) ^ (2 * a + 1 - u).val * (-1) ^ u.val = -1 := by
    rw [← sgn_add hL, show 2 * a + 1 - u + u = a + a + 1 by ring, sgn_add_one hL, sgn_add hL,
      Int.units_mul_self]
  calc (-1 : ℤˣ) ^ (2 * a + 1 - u).val
      = (-1 : ℤˣ) ^ (2 * a + 1 - u).val * ((-1) ^ u.val * (-1) ^ u.val) := by
        rw [Int.units_mul_self, mul_one]
    _ = -(-1) ^ u.val := by rw [← mul_assoc, h, neg_one_mul]

omit [NeZero d] [NeZero L] in
private theorem add_unitVec (x : Torus d L) (l : Fin d) :
    x + unitVec l = Function.update x l (x l + 1) := by
  funext m
  by_cases h : m = l
  · subst h; simp [unitVec]
  · simp [unitVec, h]

omit [NeZero d] [NeZero L] in
/-- The product of the signs changes if the parity of one coordinate changes. -/
private theorem prod_sgn_update (s : Finset (Fin d)) (x : Torus d L) (m : Fin d) (v : ZMod L)
    (h : (-1 : ℤˣ) ^ v.val = -(-1) ^ (x m).val) :
    ∏ l ∈ s, (-1 : ℤˣ) ^ (Function.update x m v l).val =
      if m ∈ s then -∏ l ∈ s, (-1 : ℤˣ) ^ (x l).val else ∏ l ∈ s, (-1 : ℤˣ) ^ (x l).val := by
  split_ifs with hm
  · rw [← Finset.mul_prod_erase s _ hm,
      ← Finset.mul_prod_erase s (fun l => (-1 : ℤˣ) ^ (x l).val) hm,
      Function.update_self, h, neg_mul]
    congr 2
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  · refine Finset.prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hl hm)]

theorem refl_refl (j : Fin d) (a : ZMod L) (x : Torus d L) : refl j a (refl j a x) = x := by
  simp [refl]

theorem refl_mem_leftHalf_iff (hL : Even L) (j : Fin d) (a : ZMod L) (x : Torus d L) :
    refl j a x ∈ leftHalf j a ↔ x ∉ leftHalf j a := by
  have hu := ZMod.val_lt (a - x j)
  have h : a - (2 * a + 1 - x j) = -(a - x j) - 1 := by ring
  simp only [leftHalf, refl, Set.mem_ofPred_eq, Function.update_self, h, val_neg_sub_one]
  obtain ⟨k, hk⟩ := hL
  omega

/-- The reflection changes the parity of a cell. -/
theorem eps_refl (hL : Even L) (j : Fin d) (a : ZMod L) (x : Torus d L) :
    eps (refl j a x) = -eps x := by
  unfold eps refl
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    prod_sgn_update _ _ _ _ (sgn_refl hL a (x j)), ite_eq_left (Finset.mem_univ j)]

/-- The image of the bond `{x, x + e_l}`: it starts at `θx`, or at `θ(x + e_j)` if the bond is
perpendicular to the planes. -/
def reflBond (j : Fin d) (a : ZMod L) (b : Torus d L × Fin d) : Torus d L × Fin d :=
  if b.2 = j then (refl j a (b.1 + unitVec j), j) else (refl j a b.1, b.2)

/-- The cut bonds are those from `x_j = a` to `a + 1` and from `x_j = a + L/2` to
`a + L/2 + 1`. -/
theorem leftHalf_bond_cases (hL : Even L) (hL4 : 4 ≤ L) (j l : Fin d) (a : ZMod L)
    (x : Torus d L) :
    (x ∈ leftHalf j a ∧ x + unitVec l ∉ leftHalf j a ↔ l = j ∧ x j = a) ∧
      (x ∉ leftHalf j a ∧ x + unitVec l ∈ leftHalf j a ↔ l = j ∧ x j = a + (L / 2 : ℕ)) := by
  rw [add_unitVec]
  by_cases hl : l = j
  · subst hl
    have hu := ZMod.val_lt (a - x l)
    have h : a - (x l + 1) = a - x l - 1 := by ring
    have h0 : x l = a ↔ (a - x l).val = 0 := by
      rw [ZMod.val_eq_zero, sub_eq_zero, eq_comm]
    have h1 : x l = a + (L / 2 : ℕ) ↔ (a - x l).val = L / 2 := by
      have h2 : ((L / 2 : ℕ) : ZMod L).val = L / 2 := ZMod.val_cast_of_lt (by omega)
      have h3 := half_add_half hL
      constructor
      · intro hx
        rw [hx, show a - (a + ((L / 2 : ℕ) : ZMod L)) = ((L / 2 : ℕ) : ZMod L) by
          linear_combination -h3, h2]
      · intro hx
        have h4 : a - x l = ((L / 2 : ℕ) : ZMod L) := ZMod.val_injective L (hx.trans h2.symm)
        linear_combination -h4 - h3
    simp only [leftHalf, Set.mem_ofPred_eq, Function.update_self, h, val_sub_one hL, h0, h1,
      true_and]
    obtain ⟨k, hk⟩ := hL
    split_ifs <;> omega
  · have h : Function.update x l (x l + 1) j = x j := Function.update_of_ne (Ne.symm hl) _ _
    simp only [leftHalf, Set.mem_ofPred_eq, h, hl, false_and, iff_false]
    omega

/-- On a cut bond the two ends are mirror images of each other. -/
theorem refl_eq_add_unitVec (hL : Even L) (j : Fin d) (a : ZMod L) (x : Torus d L)
    (hx : x j = a ∨ x j = a + (L / 2 : ℕ)) : refl j a x = x + unitVec j := by
  rw [add_unitVec, refl]
  congr 1
  rcases hx with hx | hx
  · rw [hx]; ring
  · rw [hx]; linear_combination -half_add_half hL

/-! ### The signs -/

/-- The product of the signs of the coordinates below `j`. -/
private def lowSign (j : Fin d) (x : Torus d L) : ℤˣ :=
  ∏ l ∈ Finset.univ.filter (· < j), (-1 : ℤˣ) ^ (x l).val

/-- The extra sign of a bond over the seam. -/
private def seam (u : ZMod L) : ℤˣ := if u.val = L - 1 then (-1) ^ (L / 2 - 1) else 1

omit [NeZero d] [NeZero L] in
private theorem bondSign_eq (x : Torus d L) (j : Fin d) :
    bondSign x j = lowSign j x * seam (x j) := by
  unfold bondSign lowSign seam
  rw [pow_add, Finset.prod_pow_eq_pow_sum]
  split_ifs <;> simp

omit [NeZero d] in
private theorem lowSign_update (i : Fin d) (x : Torus d L) (m : Fin d) (v : ZMod L)
    (h : (-1 : ℤˣ) ^ v.val = -(-1) ^ (x m).val) :
    lowSign i (Function.update x m v) = if m < i then -lowSign i x else lowSign i x := by
  unfold lowSign
  rw [prod_sgn_update _ _ _ _ h]
  simp

/-- The factor of `τ` that depends on the distance `n` from the layer `a`. -/
private def layerSign (a : ZMod L) : ℕ → ℤˣ
  | 0 => seam a
  | n + 1 => -(layerSign a n * (seam (a - ((n + 1 : ℕ) : ZMod L)) * seam (a + ((n + 1 : ℕ) : ZMod L))))

omit [NeZero L] in
private theorem layerSign_eq (a : ZMod L) (n : ℕ) :
    layerSign a n = (-1) ^ n * ∏ i ∈ Finset.range (2 * n + 1), seam (a - (n : ZMod L) + (i : ZMod L)) := by
  induction n with
  | zero => simp [layerSign]
  | succ n ih =>
    have h1 : ∏ i ∈ Finset.range (2 * n + 1),
        seam (a - ((n + 1 : ℕ) : ZMod L) + ((i + 1 : ℕ) : ZMod L)) = ∏ i ∈ Finset.range (2 * n + 1), seam (a - (n : ZMod L) + (i : ZMod L)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      push_cast
      ring
    have h2 : a - ((n + 1 : ℕ) : ZMod L) + ((2 * n + 1 + 1 : ℕ) : ZMod L) =
        a + ((n + 1 : ℕ) : ZMod L) := by
      push_cast
      ring
    have h3 : ∏ i ∈ Finset.range (2 * (n + 1) + 1),
        seam (a - ((n + 1 : ℕ) : ZMod L) + (i : ZMod L)) =
        (∏ i ∈ Finset.range (2 * n + 1), seam (a - (n : ZMod L) + (i : ZMod L))) *
          seam (a - ((n + 1 : ℕ) : ZMod L)) * seam (a + ((n + 1 : ℕ) : ZMod L)) := by
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.prod_range_succ, h2,
        Finset.prod_range_succ', h1, Nat.cast_zero, add_zero]
    rw [layerSign, ih, h3, pow_succ]
    simp only [mul_neg, mul_one, neg_mul]
    congr 1
    ac_rfl

private theorem prod_seam (b : ZMod L) :
    ∏ i ∈ Finset.range L, seam (b + (i : ZMod L)) = (-1) ^ (L / 2 - 1) := by
  have h1 : ∏ i ∈ Finset.range L, seam (b + (i : ZMod L)) = ∏ u : ZMod L, seam (b + u) := by
    refine Finset.prod_bij' (fun i _ => (i : ZMod L)) (fun u _ => u.val) ?_ ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro u _; exact Finset.mem_range.2 (ZMod.val_lt u)
    · intro i hi; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hi)
    · intro u _; exact ZMod.natCast_zmod_val u
    · intro i _; rfl
  have h2 : ∏ u : ZMod L, seam (b + u) = ∏ u : ZMod L, seam u :=
    Fintype.prod_equiv (Equiv.addLeft b) _ _ fun u => rfl
  rw [h1, h2]
  simp only [seam, val_eq_iff]
  rw [Finset.prod_ite_eq' Finset.univ (-1 : ZMod L) (fun _ => (-1 : ℤˣ) ^ (L / 2 - 1)),
    ite_eq_left (Finset.mem_univ _)]

/-- The value at the other cut. -/
private theorem layerSign_last (hL : Even L) (a : ZMod L) :
    layerSign a (L / 2 - 1) = seam (a + ((L / 2 : ℕ) : ZMod L)) := by
  have h2 := two_le_of_even hL
  have h3 := half_add_half hL
  have hk : 2 * (L / 2 - 1) + 1 + 1 = L := by
    obtain ⟨k, hk⟩ := hL
    omega
  have h4 : a - ((L / 2 - 1 : ℕ) : ZMod L) + ((2 * (L / 2 - 1) + 1 : ℕ) : ZMod L)
      = a + (L / 2 : ℕ) := by
    have h5 : ((L / 2 : ℕ) : ZMod L) = ((L / 2 - 1 : ℕ) : ZMod L) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
    rw [h5]
    push_cast
    ring
  have h6 := prod_seam (a - ((L / 2 - 1 : ℕ) : ZMod L))
  have h7 : ∏ i ∈ Finset.range (2 * (L / 2 - 1) + 1 + 1),
      seam (a - ((L / 2 - 1 : ℕ) : ZMod L) + (i : ZMod L)) = (-1) ^ (L / 2 - 1) := by
    rw [hk]; exact h6
  rw [Finset.prod_range_succ, h4] at h7
  rw [layerSign_eq, ← h7, mul_right_comm, Int.units_mul_self, one_mul]

/-- **Lemma 2.2, (R2) and (R3), as conditions on the signs.** There are signs `τ` with
`τ_x τ_y = -s_b s_{b̄}` for each bond `b = {x, y}` inside of the left half, and with `τ_x = s_b`
for each bond that is cut, `x` being its end in the left half. -/
theorem exists_mirror_signs (hL : Even L) (hL4 : 4 ≤ L) (j : Fin d) (a : ZMod L) :
    ∃ τ : Torus d L → ℤˣ,
      (∀ x l, x ∈ leftHalf j a → x + unitVec l ∈ leftHalf j a →
        τ x * τ (x + unitVec l) =
          -(bondSign x l * bondSign (reflBond j a (x, l)).1 (reflBond j a (x, l)).2)) ∧
      (∀ x : Torus d L, x j = a → τ x = bondSign x j) ∧
      (∀ x : Torus d L, x j = a + (L / 2 : ℕ) → τ (x + unitVec j) = bondSign x j) := by
  have hstep : ∀ (x : Torus d L) (i l : Fin d),
      lowSign i (x + unitVec l) = if l < i then -lowSign i x else lowSign i x := fun x i l => by
    rw [add_unitVec, lowSign_update _ _ _ _ (sgn_add_one hL (x l))]
  have hrefl : ∀ (x : Torus d L) (i : Fin d),
      lowSign i (refl j a x) = if j < i then -lowSign i x else lowSign i x := fun x i => by
    rw [refl, lowSign_update _ _ _ _ (sgn_refl hL a (x j))]
  refine ⟨fun x => lowSign j x * layerSign a (a - x j).val, ?_, ?_, ?_⟩
  · intro x l hx hy
    rcases lt_trichotomy l j with hl | hl | hl
    · have h1 : (x + unitVec l : Torus d L) j = x j := by
        rw [add_unitVec, Function.update_of_ne hl.ne']
      have h2 : refl j a x l = x l := by rw [refl, Function.update_of_ne hl.ne]
      simp only [reflBond, ite_eq_right hl.ne, bondSign_eq, hstep, hrefl, h1, h2, ite_eq_left hl,
        ite_eq_right hl.asymm, neg_mul, mul_neg, Int.units_mul_self]
    · subst hl
      have h1 : (x + unitVec l : Torus d L) l = x l + 1 := by rw [add_unitVec, Function.update_self]
      have h2 : refl l a (x + unitVec l) l = 2 * a - x l := by
        rw [refl, Function.update_self, h1]; ring
      have h3 : a - (x l + 1) = a - x l - 1 := by ring
      simp only [leftHalf, Set.mem_ofPred_eq, h1, h3, val_sub_one hL] at hx hy
      have h4 : (a - x l).val ≠ 0 := by
        intro h0
        rw [ite_eq_left h0] at hy
        omega
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h4
      have h5 : ((n + 1 : ℕ) : ZMod L) = a - x l := by
        rw [← ZMod.natCast_zmod_val (a - x l), hn]
      have h6 : a - (a - x l) = x l := by ring
      have h7 : a + (a - x l) = 2 * a - x l := by ring
      simp only [reflBond, ite_true, bondSign_eq, hstep, hrefl, h1, h2, h3, val_sub_one hL,
        lt_irrefl, ite_false, hn, Nat.succ_eq_add_one, Nat.add_sub_cancel, layerSign,
        h5, h6, h7]
      have hP := Int.units_mul_self (lowSign l x)
      have hG := Int.units_mul_self (layerSign a n)
      calc lowSign l x * -(layerSign a n * (seam (x l) * seam (2 * a - x l))) *
            (lowSign l x * layerSign a n)
          = -((lowSign l x * lowSign l x) * (layerSign a n * layerSign a n) *
              (seam (x l) * seam (2 * a - x l))) := by
            simp only [mul_neg, neg_mul]; congr 1; ac_rfl
        _ = -((lowSign l x * lowSign l x) * (seam (x l) * seam (2 * a - x l))) := by
            rw [hG, mul_one]
        _ = _ := by congr 1; ac_rfl
    · have h1 : (x + unitVec l : Torus d L) j = x j := by
        rw [add_unitVec, Function.update_of_ne hl.ne]
      have h2 : refl j a x l = x l := by rw [refl, Function.update_of_ne hl.ne']
      simp only [reflBond, ite_eq_right hl.ne', bondSign_eq, hstep, hrefl, h1, h2, ite_eq_left hl,
        ite_eq_right hl.asymm, neg_mul, mul_neg, Int.units_mul_self, neg_neg]
  · intro x hx
    simp only [bondSign_eq, hx, sub_self, ZMod.val_zero, layerSign]
  · intro x hx
    have h1 : (x + unitVec j : Torus d L) j = x j + 1 := by rw [add_unitVec, Function.update_self]
    have h2 : (a - (x j + 1)).val = L / 2 - 1 := by
      have h3 : a - (x j + 1) = ((L / 2 - 1 : ℕ) : ZMod L) := by
        rw [Nat.cast_sub (by omega), hx]
        linear_combination -half_add_half hL
      rw [h3, ZMod.val_cast_of_lt (by omega)]
    simp only [bondSign_eq, hstep, lt_irrefl, ite_false, h1, h2, layerSign_last hL]
    rw [hx]

end MeissnerFlux
