-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Defs

/-!
# Canonical anticommutation relations and their uniqueness

The matrices `ann m` satisfy the canonical anticommutation relations, and every family of
matrices of the right size with these relations is unitarily equivalent to them.
-/

@[expose] public section

namespace MeissnerFlux

open scoped Matrix

variable {M : Type*} [Fintype M] [LinearOrder M]

/-- A family of matrices with the canonical anticommutation relations. -/
structure IsCar {ι n : Type*} [DecidableEq ι] [Fintype n] [DecidableEq n]
    (a : ι → Matrix n n ℂ) : Prop where
  anti : ∀ i j, a i * a j + a j * a i = 0
  mixed : ∀ i j, a i * (a j)ᴴ + (a j)ᴴ * a i = if i = j then 1 else 0

/-! ### Signs and matrix entries -/

omit [Fintype M] in
private lemma jwSign_mul_self(m : M) (s : Finset M) : jwSign m s * jwSign m s = 1 := by
  rw [jwSign, ← mul_pow]
  norm_num

omit [Fintype M] in
private lemma star_jwSign(m : M) (s : Finset M) : star (jwSign m s) = jwSign m s := by
  simp [jwSign]

omit [Fintype M] in
private lemma jwSign_insert(i : M) {j : M} {t : Finset M} (hj : j ∉ t) :
    jwSign i (insert j t) = if j < i then -jwSign i t else jwSign i t := by
  unfold jwSign
  rw [Finset.filter_insert]
  split_ifs with hji
  · rw [Finset.card_insert_of_notMem (by simp [hj]), pow_succ]
    ring
  · rfl

omit [Fintype M] in
private lemma jwSign_erase(i : M) {j : M} {t : Finset M} (hj : j ∈ t) :
    jwSign i (t.erase j) = if j < i then -jwSign i t else jwSign i t := by
  have key := jwSign_insert i (Finset.notMem_erase j t)
  rw [Finset.insert_erase hj] at key
  rw [key]
  split_ifs <;> simp

private lemma mul_ann_apply {n : Type*} (A : Matrix n (Finset M) ℂ) (m : M) (x : n)
    (t : Finset M) :
    (A * ann m) x t = if m ∈ t then jwSign m t * A x (t.erase m) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hm : m ∈ t
  · simp [ann, hm, mul_comm]
  · simp [ann, hm]

omit [Fintype M] in
private lemma annH_apply(m : M) (s t : Finset M) :
    (ann m)ᴴ s t = if m ∉ t ∧ s = insert m t then jwSign m t else 0 := by
  rw [Matrix.conjTranspose_apply]
  unfold ann
  by_cases hst : m ∉ t ∧ s = insert m t
  · obtain ⟨hm, rfl⟩ := hst
    rw [ite_eq_left ⟨Finset.mem_insert_self m t, (Finset.erase_insert hm).symm⟩, ite_eq_left ⟨hm, rfl⟩,
      star_jwSign, jwSign_insert m hm, ite_eq_right (lt_irrefl m)]
  · rw [ite_eq_right hst, ite_eq_right, star_zero]
    rintro ⟨hm, rfl⟩
    exact hst ⟨Finset.notMem_erase m s, (Finset.insert_erase hm).symm⟩

private lemma mul_annH_apply {n : Type*} (A : Matrix n (Finset M) ℂ) (m : M) (x : n)
    (t : Finset M) :
    (A * (ann m)ᴴ) x t = if m ∉ t then jwSign m t * A x (insert m t) else 0 := by
  rw [Matrix.mul_apply]
  simp only [annH_apply]
  by_cases hm : m ∈ t
  · simp [hm]
  · simp [hm, mul_comm]

private lemma ann_anti (i j : M) : (ann i * ann j + ann j * ann i : Op M) = 0 := by
  ext s t
  rw [Matrix.add_apply, mul_ann_apply, mul_ann_apply, Matrix.zero_apply]
  unfold ann
  rcases eq_or_ne i j with rfl | hij
  · simp
  by_cases hi : i ∈ t
  · by_cases hj : j ∈ t
    · rw [Finset.erase_right_comm (a := i) (b := j)]
      by_cases hs : s = (t.erase j).erase i
      · rw [ite_eq_left hj, ite_eq_left hi, ite_eq_left ⟨Finset.mem_erase.2 ⟨hij, hi⟩, hs⟩,
          ite_eq_left ⟨Finset.mem_erase.2 ⟨hij.symm, hj⟩, hs⟩, jwSign_erase i hj, jwSign_erase j hi]
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · rw [ite_eq_right hlt.not_gt, ite_eq_left hlt]
          ring
        · rw [ite_eq_left hlt, ite_eq_right hlt.not_gt]
          ring
      · simp [hs]
    · simp [hj]
  · simp [hi]

private lemma ann_mixed (i j : M) :
    (ann i * (ann j)ᴴ + (ann j)ᴴ * ann i : Op M) = if i = j then 1 else 0 := by
  ext s t
  rw [Matrix.add_apply, mul_annH_apply, mul_ann_apply, annH_apply]
  unfold ann
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left rfl, Matrix.one_apply]
    by_cases hi : i ∈ t
    · rw [ite_eq_right (not_not.2 hi), ite_eq_left hi, Finset.insert_erase hi, jwSign_erase i hi,
        ite_eq_right (lt_irrefl i), zero_add]
      by_cases hs : s = t
      · rw [ite_eq_left ⟨Finset.notMem_erase i t, hs⟩, ite_eq_left hs, jwSign_mul_self]
      · simp [hs]
    · rw [ite_eq_left hi, ite_eq_right hi, Finset.erase_insert hi, jwSign_insert i hi,
        ite_eq_right (lt_irrefl i), add_zero]
      by_cases hs : s = t
      · rw [ite_eq_left ⟨Finset.mem_insert_self i t, hs⟩, ite_eq_left hs, jwSign_mul_self]
      · simp [hs]
  · rw [ite_eq_right hij, Matrix.zero_apply]
    by_cases hi : i ∈ t
    · by_cases hj : j ∈ t
      · simp [hj, hij.symm]
      · rw [← Finset.erase_insert_of_ne hij.symm]
        by_cases hs : s = (insert j t).erase i
        · rw [ite_eq_left hj, ite_eq_left hi, ite_eq_left ⟨Finset.mem_insert_of_mem hi, hs⟩,
            ite_eq_left ⟨fun hmem => hj (Finset.mem_of_mem_erase hmem), hs⟩, jwSign_insert i hj,
            jwSign_erase j hi]
          rcases lt_or_gt_of_ne hij with hlt | hlt
          · rw [ite_eq_right hlt.not_gt, ite_eq_left hlt]
            ring
          · rw [ite_eq_left hlt, ite_eq_right hlt.not_gt]
            ring
        · simp [hs]
    · simp [hi, hij]

/-- The annihilation operators satisfy the canonical anticommutation relations. -/
theorem isCar_ann : IsCar (ann : M → Op M) :=
  ⟨ann_anti, ann_mixed⟩

/-- The matrices of the annihilation operators are real. -/
theorem ann_map_conj (m : M) : (ann m).map (starRingEnd ℂ) = ann m := by
  ext s t
  rw [Matrix.map_apply]
  unfold ann
  split_ifs
  · exact star_jwSign m t
  · exact map_zero _

/-! ### The occupation basis of an abstract family -/

section Vacuum

variable {n : Type*} [Fintype n] [DecidableEq n] {a : M → Matrix n n ℂ}

omit [Fintype M] in
private lemma IsCar.sq_zero(ha : IsCar a) (i : M) : a i * a i = 0 := by
  have key := ha.anti i i
  rw [← two_smul ℂ] at key
  exact (smul_eq_zero.1 key).resolve_left two_ne_zero

omit [Fintype M] in
/-- A nonzero vector which is annihilated by all modes in a finite set. -/
private lemma IsCar.exists_vacuum_on (ha : IsCar a) [Nonempty n] (modes : Finset M) :
    ∃ v : n → ℂ, v ≠ 0 ∧ ∀ m ∈ modes, a m *ᵥ v = 0 := by
  induction modes using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert k modes _ ih =>
    obtain ⟨v, hv, hann⟩ := ih
    by_cases hk : a k *ᵥ v = 0
    · refine ⟨v, hv, fun m hm => ?_⟩
      rcases Finset.mem_insert.1 hm with rfl | hm
      · exact hk
      · exact hann m hm
    · refine ⟨a k *ᵥ v, hk, fun m hm => ?_⟩
      rcases Finset.mem_insert.1 hm with rfl | hm
      · rw [Matrix.mulVec_mulVec, ha.sq_zero, Matrix.zero_mulVec]
      · rw [Matrix.mulVec_mulVec, eq_neg_of_add_eq_zero_left (ha.anti m k), Matrix.neg_mulVec,
          ← Matrix.mulVec_mulVec, hann m hm, Matrix.mulVec_zero, neg_zero]

open scoped ComplexOrder in
/-- A unit vector which is annihilated by all modes. -/
private lemma IsCar.exists_vacuum (ha : IsCar a) [Nonempty n] :
    ∃ v : n → ℂ, star v ⬝ᵥ v = 1 ∧ ∀ m, a m *ᵥ v = 0 := by
  obtain ⟨v, hv, hann⟩ := ha.exists_vacuum_on Finset.univ
  have hnorm : star v ⬝ᵥ v = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  have hne : (∑ x, ‖v x‖ ^ 2 : ℝ) ≠ 0 := by
    intro hzero
    rw [hzero, Complex.ofReal_zero] at hnorm
    exact hv (dotProduct_star_self_eq_zero.1 hnorm)
  have hnonneg : (0 : ℝ) ≤ ∑ x, ‖v x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨(((√(∑ x, ‖v x‖ ^ 2))⁻¹ : ℝ) : ℂ) • v, ?_, fun m => ?_⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul, hnorm, smul_eq_mul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hnonneg, inv_mul_cancel₀ hne,
      Complex.ofReal_one]
  · rw [Matrix.mulVec_smul, hann m (Finset.mem_univ m), smul_zero]

/-- The basis vector with the occupied modes `s`, built from the vacuum `v`. -/
private noncomputable def occVec (a : M → Matrix n n ℂ) (v : n → ℂ) (s : Finset M) : n → ℂ :=
  (s.sort (· ≤ ·)).foldr (fun m w => (a m)ᴴ *ᵥ w) v

omit [Fintype M] [DecidableEq n] in
private lemma occVec_empty(v : n → ℂ) : occVec a v ∅ = v := by
  simp [occVec]

omit [Fintype M] [DecidableEq n] in
private lemma occVec_insert(v : n → ℂ) {k : M} {s : Finset M} (hk : ∀ x ∈ s, k < x) :
    occVec a v (insert k s) = (a k)ᴴ *ᵥ occVec a v s := by
  unfold occVec
  rw [Finset.sort_insert _ (fun x hx => (hk x hx).le) (fun hmem => lt_irrefl k (hk k hmem)),
    List.foldr_cons]

omit [Fintype M] in
private lemma jwSign_of_le{k : M} {s : Finset M} (hk : ∀ x ∈ s, k ≤ x) : jwSign k s = 1 := by
  unfold jwSign
  rw [Finset.filter_eq_empty_iff.2 fun x hx => (hk x hx).not_gt, Finset.card_empty, pow_zero]

omit [Fintype M] in
private lemma IsCar.mulVec_occVec(ha : IsCar a) {v : n → ℂ} (hv : ∀ m, a m *ᵥ v = 0)
    (t : Finset M) : ∀ m, a m *ᵥ occVec a v t =
      if m ∈ t then jwSign m t • occVec a v (t.erase m) else 0 := by
  induction t using Finset.induction_on_min with
  | empty => intro m; simp [occVec_empty, hv]
  | insert k t hk ih =>
    intro m
    have hkt : k ∉ t := fun hmem => lt_irrefl k (hk k hmem)
    rw [occVec_insert v hk, Matrix.mulVec_mulVec]
    rcases eq_or_ne m k with rfl | hmk
    · have key := ha.mixed m m
      rw [ite_eq_left rfl] at key
      rw [eq_sub_of_add_eq key, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
        ih m, ite_eq_right hkt, Matrix.mulVec_zero, sub_zero, ite_eq_left (Finset.mem_insert_self m t),
        Finset.erase_insert hkt, jwSign_of_le, one_smul]
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact le_rfl
      · exact (hk x hx).le
    · have key := ha.mixed m k
      rw [ite_eq_right hmk] at key
      rw [eq_neg_of_add_eq_zero_left key, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ih m]
      by_cases hm : m ∈ t
      · rw [ite_eq_left hm, ite_eq_left (Finset.mem_insert_of_mem hm), Matrix.mulVec_smul,
          jwSign_insert m hkt, ite_eq_left (hk m hm), Finset.erase_insert_of_ne hmk.symm,
          occVec_insert v fun x hx => hk x (Finset.mem_of_mem_erase hx), neg_smul]
      · rw [ite_eq_right hm, ite_eq_right (by simp [hmk, hm]), Matrix.mulVec_zero, neg_zero]

omit [DecidableEq n] in
private lemma star_conjTranspose_mulVec_dotProduct(A : Matrix n n ℂ) (v w : n → ℂ) :
    star (Aᴴ *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (A *ᵥ w) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

omit [Fintype M] in
private lemma IsCar.occVec_orthonormal(ha : IsCar a) {v : n → ℂ} (hv : ∀ m, a m *ᵥ v = 0)
    (hunit : star v ⬝ᵥ v = 1) (s : Finset M) :
    ∀ t, star (occVec a v s) ⬝ᵥ occVec a v t = if s = t then 1 else 0 := by
  induction s using Finset.induction_on_min with
  | empty =>
    intro t
    induction t using Finset.induction_on_min with
    | empty => simp [occVec_empty, hunit]
    | insert k t hk _ =>
      rw [occVec_insert v hk, occVec_empty, ite_eq_right (Finset.insert_nonempty k t).ne_empty.symm,
        Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hv k, star_zero, zero_dotProduct]
  | insert k s hk ih =>
    intro t
    have hks : k ∉ s := fun hmem => lt_irrefl k (hk k hmem)
    rw [occVec_insert v hk, star_conjTranspose_mulVec_dotProduct, ha.mulVec_occVec hv]
    by_cases hkt : k ∈ t
    · rw [ite_eq_left hkt, dotProduct_smul, ih]
      by_cases hst : insert k s = t
      · subst hst
        rw [Finset.erase_insert hks, ite_eq_left rfl, ite_eq_left rfl, jwSign_of_le, one_smul]
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact le_rfl
        · exact (hk x hx).le
      · rw [ite_eq_right hst, ite_eq_right, smul_zero]
        rintro rfl
        exact hst (Finset.insert_erase hkt)
    · rw [ite_eq_right hkt, dotProduct_zero, ite_eq_right]
      rintro rfl
      exact hkt (Finset.mem_insert_self k s)

end Vacuum

/-- Uniqueness of the canonical anticommutation relations, compared with the standard matrices. -/
theorem IsCar.exists_isometry_ann {n : Type*} [Fintype n] [DecidableEq n]
    {a : M → Matrix n n ℂ} (ha : IsCar a) (hn : Fintype.card n = 2 ^ Fintype.card M) :
    ∃ W : Matrix n (Finset M) ℂ, Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ ∀ m, W * ann m * Wᴴ = a m := by
  have hcard : Fintype.card (Finset M) = Fintype.card n := by rw [Fintype.card_finset, hn]
  have : Nonempty n := Fintype.card_pos_iff.1 (by rw [hn]; positivity)
  obtain ⟨v, hunit, hv⟩ := ha.exists_vacuum
  let W : Matrix n (Finset M) ℂ := Matrix.of fun x s => occVec a v s x
  have hW : Wᴴ * W = 1 := by
    ext s t
    rw [Matrix.one_apply, ← ha.occVec_orthonormal hv hunit s t]
    rfl
  have hW' : W * Wᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).1 hW
  have hcomm : ∀ m, W * ann m = a m * W := by
    intro m
    ext x t
    have key := congrFun (ha.mulVec_occVec hv t m) x
    rw [mul_ann_apply]
    refine Eq.trans ?_ key.symm
    split_ifs
    · rfl
    · rfl
  exact ⟨W, hW, hW', fun m => by rw [hcomm m, Matrix.mul_assoc, hW', Matrix.mul_one]⟩

/-- Two families with the canonical anticommutation relations on spaces of the smallest
dimension are unitarily equivalent. -/
theorem IsCar.exists_unitary {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] {a : M → Matrix n n ℂ} {b : M → Matrix n' n' ℂ} (ha : IsCar a)
    (hb : IsCar b) (hn : Fintype.card n = 2 ^ Fintype.card M)
    (hn' : Fintype.card n' = 2 ^ Fintype.card M) :
    ∃ W : Matrix n' n ℂ, Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ ∀ m, W * a m * Wᴴ = b m := by
  obtain ⟨U, hU1, hU2, hU⟩ := ha.exists_isometry_ann hn
  obtain ⟨V, hV1, hV2, hV⟩ := hb.exists_isometry_ann hn'
  refine ⟨V * Uᴴ, ?_, ?_, fun m => ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᴴ, hV1, Matrix.one_mul, hU2]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ, hU1, Matrix.one_mul, hV2]
  · rw [← hU m, ← hV m, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc V * Uᴴ * (U * ann m * Uᴴ) * (U * Vᴴ)
        = V * (Uᴴ * U) * ann m * (Uᴴ * U) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * ann m * Vᴴ := by rw [hU1, Matrix.mul_one, Matrix.mul_one]

end MeissnerFlux
