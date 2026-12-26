-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.LoopsTrace
public import MeissnerFlux.Proofs.LoopsComb

/-!
# The expansion of the partition function in loops, at a finite number of time steps
-/

@[expose] public section

namespace MeissnerFlux.Loops

open scoped Matrix ComplexOrder

/-! ### Ordered products -/

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem oprod_eq_zero {Y : ℕ → Matrix n n ℂ} {m j : ℕ} (hj : j < m) (h : Y j = 0) :
    oprod Y m = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [oprod_succ]
    rcases Nat.lt_or_ge j m with h1 | h1
    · rw [ih h1, zero_mul]
    · obtain rfl : j = m := by omega
      rw [h, mul_zero]

theorem oprod_smul (a : ℕ → ℂ) (Y : ℕ → Matrix n n ℂ) (m : ℕ) :
    oprod (fun j => a j • Y j) m = (∏ j ∈ Finset.range m, a j) • oprod Y m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [oprod_succ, ih, oprod_succ, Finset.prod_range_succ, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]

theorem oprod_sum_aux {I : Type*} [Fintype I] (F : ℕ → I → Matrix n n ℂ) (m : ℕ) :
    oprod (fun j => ∑ i, F j i) m =
      ∑ g : Fin m → I, oprod (fun j => if h : j < m then F j (g ⟨j, h⟩) else 1) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [oprod_succ, ih, ← (Fin.snocEquiv fun _ : Fin (m + 1) => I).sum_comp,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [oprod_succ]
    congr 1
    · refine oprod_congr fun j hj => ?_
      rw [dite_eq_left hj, dite_eq_left (by omega)]
      exact congrArg (F j) (Fin.snoc_castSucc (α := fun _ => I) i g ⟨j, hj⟩).symm
    · rw [dite_eq_left (by omega)]
      exact congrArg (F m) (Fin.snoc_last (α := fun _ => I) i g).symm

/-- The time step `j`, on the circle of `N` steps. -/
def tick (N : ℕ) [NeZero N] (j : ℕ) : Fin N := Fin.ofNat N j

theorem tick_of_lt {N : ℕ} [NeZero N] {j : ℕ} (h : j < N) : tick N j = ⟨j, h⟩ :=
  Fin.ext (Nat.mod_eq_of_lt h)

theorem tick_succ (N : ℕ) [NeZero N] (j : ℕ) : tick N (j + 1) = tick N j + 1 := by
  apply Fin.ext
  simp [tick, Fin.val_add]

theorem tick_self (N : ℕ) [NeZero N] : tick N N = tick N 0 := by
  apply Fin.ext
  simp [tick]

theorem prod_tick {R : Type*} [CommMonoid R] (N : ℕ) [NeZero N] (f : Fin N → R) :
    ∏ j ∈ Finset.range N, f (tick N j) = ∏ k, f k := by
  rw [Finset.prod_range]
  exact Finset.prod_congr rfl fun k _ => by rw [tick_of_lt k.2]

/-- The expansion of an ordered product of sums. -/
theorem oprod_sum {I : Type*} [Fintype I] (N : ℕ) [NeZero N] (F : Fin N → I → Matrix n n ℂ) :
    oprod (fun j => ∑ i, F (tick N j) i) N =
      ∑ g : Fin N → I, oprod (fun j => F (tick N j) (g (tick N j))) N := by
  rw [oprod_sum_aux fun j => F (tick N j)]
  refine Finset.sum_congr rfl fun g _ => oprod_congr fun j hj => ?_
  rw [dite_eq_left hj, tick_of_lt hj]

theorem prod_ite_pow {T : Type*} [Fintype T] (act : T → Prop) [DecidablePred act] (a : ℝ)
    (N : ℕ) : ∏ k, (if act k then a ^ N else 1) = (a ^ (Finset.univ.filter act).card) ^ N := by
  rw [← Finset.prod_filter, Finset.prod_const, ← pow_mul, ← pow_mul, mul_comm]

/-- In a trace of a product each projection may be used twice. -/
theorem trace_oprod_insert {P Z : ℕ → Matrix n n ℂ} (hP : ∀ j, P j * P j = P j) {N : ℕ}
    (hN : N ≠ 0) (hper : P N = P 0) :
    (oprod (fun j => P j * Z j) N).trace = (oprod (fun j => P j * Z j * P (j + 1)) N).trace := by
  have h1 : ∀ m, oprod (fun j => P j * Z j * P (j + 1)) m * P m =
      oprod (fun j => P j * Z j) m * P m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [oprod_succ, oprod_succ]
      calc oprod (fun j => P j * Z j * P (j + 1)) m * (P m * Z m * P (m + 1)) * P (m + 1)
          = (oprod (fun j => P j * Z j * P (j + 1)) m * P m) * Z m * (P (m + 1) * P (m + 1)) := by
            simp only [mul_assoc]
        _ = oprod (fun j => P j * Z j) m * (P m * Z m) * P (m + 1) := by
            rw [ih, hP]; simp only [mul_assoc]
  have h2 : ∀ m, P 0 * oprod (fun j => P j * Z j) (m + 1) = oprod (fun j => P j * Z j) (m + 1) := by
    intro m
    induction m with
    | zero => rw [oprod_succ, oprod_zero, one_mul, ← mul_assoc, hP]
    | succ m ih => rw [oprod_succ, ← mul_assoc, ih]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have h3 : oprod (fun j => P j * Z j * P (j + 1)) (m + 1) =
      oprod (fun j => P j * Z j) (m + 1) * P 0 := by
    rw [oprod_succ, ← mul_assoc, ← mul_assoc, h1, ← hper, oprod_succ]
    simp only [Nat.succ_eq_add_one, mul_assoc]
  rw [Nat.succ_eq_add_one, h3, Matrix.trace_mul_comm, h2]

theorem exists_of_mul_apply_ne_zero {A C : Matrix n n ℂ} {s t : n} (h : (A * C) s t ≠ 0) :
    ∃ u, A s u ≠ 0 ∧ C u t ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, left_ne_zero_of_mul hu, right_ne_zero_of_mul hu⟩

end General

/-- The operators of one time step. Each basis state `s` has a set `o s` of odd cells. -/
structure HopData {V B : Type*} [DecidableEq V] (p q : B → V) (n : Type*) [Fintype n]
    [DecidableEq n] where
  o : n → Finset V
  E : Matrix n n ℂ
  K : B → Matrix n n ℂ
  E_herm : E.IsHermitian
  K_herm : ∀ b, (K b).IsHermitian
  E_apply : ∀ s t, o s ≠ o t → E s t = 0
  K_apply : ∀ b s t, o s ≠ symmDiff (o t) {p b, q b} → K b s t = 0

namespace HopData

variable {V B : Type*} [DecidableEq V] [Fintype V] [Fintype B] {p q : B → V} {n : Type*}
  [Fintype n] [DecidableEq n] (D : HopData p q n)

/-- The step operator without the hops that touch the cells of `U`. -/
noncomputable def stepU (U : Finset V) : Matrix n n ℂ :=
  D.E * (1 - ∑ b with p b ∉ U ∧ q b ∉ U, D.K b) * D.E

/-- The projection onto the states in which the cells of `U` are odd. -/
noncomputable def proj (U : Finset V) : Matrix n n ℂ :=
  Matrix.diagonal fun s => if U ⊆ D.o s then 1 else 0

open scoped Classical in
/-- The step operator with the opposite sign of the hops on the plane. -/
noncomputable def flipStep (pl : B → Prop) : Matrix n n ℂ :=
  D.E * (1 - ∑ b, (if pl b then (-1 : ℂ) else 1) • D.K b) * D.E

/-! ### Parities -/

omit [Fintype V] [Fintype B] in
theorem E_ne {s t : n} (h : D.E s t ≠ 0) : D.o s = D.o t := by
  by_contra h1
  exact h (D.E_apply s t h1)

omit [Fintype V] [Fintype B] in
theorem K_ne {b : B} {s t : n} (h : D.K b s t ≠ 0) (x : V) :
    x ∈ D.o t ↔ (x ∈ D.o s ↔ ¬ (x = p b ∨ x = q b)) := by
  have h1 : D.o s = symmDiff (D.o t) {p b, q b} := by
    by_contra h1
    exact h (D.K_apply b s t h1)
  rw [h1, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The operator of a hop. -/
noncomputable def hopOp (h : Option B) : Matrix n n ℂ := h.elim 1 fun b => -D.K b

/-- The projection onto the states with the odd cells `A`. -/
noncomputable def exact (A : Finset V) : Matrix n n ℂ :=
  Matrix.diagonal fun s => if D.o s = A then 1 else 0

omit [Fintype V] [Fintype B] in
theorem hopStep_ne {h : Option B} {s t : n} (hst : (D.E * D.hopOp h * D.E) s t ≠ 0) (x : V) :
    x ∈ D.o t ↔ (x ∈ D.o s ↔ ¬ Touch p q h x) := by
  obtain ⟨u, h1, h2⟩ := exists_of_mul_apply_ne_zero hst
  obtain ⟨v, h3, h4⟩ := exists_of_mul_apply_ne_zero h1
  rw [← D.E_ne h2, D.E_ne h3]
  rcases h with _ | b
  · have h5 : v = u := by
      by_contra h5
      exact h4 (by simp [hopOp, h5])
    simp [h5, Touch]
  · have h5 : D.K b v u ≠ 0 := fun h5 => h4 (by simp [hopOp, h5])
    rw [D.K_ne h5 x]
    simp [Touch]

/-- An operator that keeps the parities of the cells of `U`. -/
def Keeps (U : Finset V) (C : Matrix n n ℂ) : Prop :=
  ∀ s t, C s t ≠ 0 → ∀ x ∈ U, (x ∈ D.o s ↔ x ∈ D.o t)

variable {D}

omit [Fintype V] [Fintype B] in
theorem Keeps.mul {U : Finset V} {C C' : Matrix n n ℂ} (h : D.Keeps U C) (h' : D.Keeps U C') :
    D.Keeps U (C * C') := fun s t hst x hx => by
  obtain ⟨u, h1, h2⟩ := exists_of_mul_apply_ne_zero hst
  exact (h s u h1 x hx).trans (h' u t h2 x hx)

omit [Fintype V] [Fintype B] in
theorem Keeps.one (U : Finset V) : D.Keeps U 1 := fun s t hst x _ => by
  have h1 : s = t := by
    by_contra h1
    exact hst (Matrix.one_apply_ne h1)
  rw [h1]

omit [Fintype V] [Fintype B] in
theorem Keeps.pow {U : Finset V} {C : Matrix n n ℂ} (h : D.Keeps U C) (k : ℕ) :
    D.Keeps U (C ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact Keeps.one U
  | succ k ih => rw [pow_succ]; exact ih.mul h

omit [Fintype V] [Fintype B] in
theorem Keeps.proj_comm {U W : Finset V} {C : Matrix n n ℂ} (h : D.Keeps U C) (hW : W ⊆ U) :
    D.proj W * C = C * D.proj W := by
  ext s t
  rw [proj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hst : C s t = 0
  · simp [hst]
  · have h1 : W ⊆ D.o s ↔ W ⊆ D.o t := by
      simp only [Finset.subset_iff]
      exact forall₂_congr fun x hx => h s t hst x (hW hx)
    simp [h1, mul_comm]

variable (D)

omit [Fintype V] [Fintype B] in
theorem keeps_E (U : Finset V) : D.Keeps U D.E := fun s t h x _ => by rw [D.E_ne h]

omit [Fintype V] in
theorem keeps_stepU (U : Finset V) : D.Keeps U (D.stepU U) := by
  refine ((D.keeps_E U).mul fun s t h x hx => ?_).mul (D.keeps_E U)
  by_cases h1 : s = t
  · rw [h1]
  · rw [Matrix.sub_apply, Matrix.one_apply_ne h1, zero_sub, neg_ne_zero, Matrix.sum_apply] at h
    obtain ⟨b, hb, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h3 := D.K_ne h2 x
    have h4 := (Finset.mem_filter.1 hb).2
    have h5 : ¬ (x = p b ∨ x = q b) := by
      rintro (rfl | rfl)
      · exact h4.1 hx
      · exact h4.2 hx
    tauto

omit [Fintype V] in
theorem stepU_isHermitian (U : Finset V) : (D.stepU U).IsHermitian := by
  have h1 : (1 - ∑ b with p b ∉ U ∧ q b ∉ U, D.K b : Matrix n n ℂ)ᴴ =
      1 - ∑ b with p b ∉ U ∧ q b ∉ U, D.K b := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
    exact congrArg _ (Finset.sum_congr rfl fun b _ => (D.K_herm b).eq)
  rw [Matrix.IsHermitian, stepU, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h1,
    D.E_herm.eq, Matrix.mul_assoc]

theorem stepU_univ : D.stepU Finset.univ = D.E * D.E := by
  simp [stepU]

omit [Fintype V] [Fintype B] in
theorem proj_mul_proj (U : Finset V) : D.proj U * D.proj U = D.proj U := by
  rw [proj, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  split_ifs <;> simp

omit [Fintype V] [Fintype B] in
theorem proj_isHermitian (U : Finset V) : (D.proj U).IsHermitian := by
  rw [Matrix.IsHermitian, proj, Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  simp only [Pi.star_apply]
  split_ifs <;> simp

omit [Fintype V] [Fintype B] in
theorem exact_mul_exact (A : Finset V) : D.exact A * D.exact A = D.exact A := by
  rw [exact, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  split_ifs <;> simp

omit [Fintype B] in
theorem proj_eq_sum (U : Finset V) :
    D.proj U = ∑ A : Finset V, if U ⊆ A then D.exact A else 0 := by
  ext s t
  rw [Matrix.sum_apply, Finset.sum_eq_single (D.o s)]
  · by_cases h : s = t
    · subst h
      by_cases h1 : U ⊆ D.o s <;> simp [proj, exact, h1]
    · by_cases h1 : U ⊆ D.o s <;> simp [proj, exact, h1, h]
  · intro A _ hA
    by_cases h : s = t
    · subst h
      by_cases h1 : U ⊆ A <;> simp [exact, h1, hA.symm]
    · by_cases h1 : U ⊆ A <;> simp [exact, h1, h]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [Fintype V] in
/-- The hops that touch `U` have the mean value zero in the state without them. -/
theorem trace_stepU_le (m : ℕ) (U : Finset V) :
    (D.stepU U ^ (2 ^ (m + 1))).trace.re ≤ (D.stepU ∅ ^ (2 ^ (m + 1))).trace.re := by
  refine trace_pow_le_of_trace_eq m (D.stepU_isHermitian ∅) (D.stepU_isHermitian U) ?_
  have h1 : D.stepU ∅ = D.stepU U -
      ∑ b with ¬ (p b ∉ U ∧ q b ∉ U), D.E * D.K b * D.E := by
    have h2 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => p b ∉ U ∧ q b ∉ U) D.K
    simp only [stepU, Finset.notMem_empty, not_false_eq_true, and_self, Finset.filter_true]
    rw [← h2, ← Finset.sum_mul, ← Finset.mul_sum]
    noncomm_ring
  have h3 : ∀ b, ¬ (p b ∉ U ∧ q b ∉ U) →
      (D.stepU U ^ (2 ^ (m + 1) - 1) * (D.E * D.K b * D.E)).trace = 0 := by
    intro b hb
    refine Finset.sum_eq_zero fun s _ => ?_
    by_contra h4
    rw [Matrix.diag_apply] at h4
    obtain ⟨u, h5, h6⟩ := exists_of_mul_apply_ne_zero h4
    have h7 := (D.keeps_stepU U).pow _ s u h5
    have h8 : (D.E * D.hopOp (some b) * D.E) u s ≠ 0 := by
      simpa [hopOp] using h6
    have h9 := D.hopStep_ne h8
    have hx : ∀ x ∈ U, ¬ (x = p b ∨ x = q b) := fun x hx h => by
      have h10 := h7 x hx
      have h11 := h9 x
      have h12 : Touch p q (some b) x := ⟨b, rfl, h⟩
      tauto
    exact hb ⟨fun h => hx _ h (Or.inl rfl), fun h => hx _ h (Or.inr rfl)⟩
  rw [h1, mul_sub, ← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, Matrix.trace_sub,
    Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_zero fun b hb =>
      h3 b (Finset.mem_filter.1 hb).2, sub_zero]

/-! ### The bounds for one time step -/

section Bounds

variable {D} (m : ℕ) {a z : ℝ}
  (hdec : ∀ U W : Finset V, W ⊆ U → (D.proj W * D.stepU U ^ (2 ^ (m + 1))).trace.re ≤
      (z ^ (2 ^ (m + 1))) ^ W.card * (D.stepU U ^ (2 ^ (m + 1))).trace.re)

include hdec

omit [Fintype V] in
theorem tpow_stay_le (hz : 0 ≤ z) (U : Finset V) :
    tpow m (D.proj U * D.stepU U * D.proj U) ≤
      (z ^ (2 ^ m)) ^ (U.card + U.card) * (D.stepU ∅ ^ (2 ^ (m + 1))).trace.re := by
  have h1 := (D.keeps_stepU U).proj_comm subset_rfl
  have h2 : D.proj U * D.stepU U * D.proj U = D.proj U * D.stepU U := by
    rw [h1, Matrix.mul_assoc, D.proj_mul_proj]
  have h3 : (D.proj U * D.stepU U).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (D.proj_isHermitian U).eq,
      (D.stepU_isHermitian U).eq, h1]
  have h4 : (D.proj U * D.stepU U) ^ (2 ^ (m + 1)) = D.proj U * D.stepU U ^ (2 ^ (m + 1)) := by
    rw [(show Commute (D.proj U) (D.stepU U) from h1).mul_pow,
      (show IsIdempotentElem (D.proj U) from D.proj_mul_proj U).pow_eq (by positivity)]
  rw [h2, tpow_of_isHermitian m h3, h4]
  refine (hdec U U subset_rfl).trans ?_
  rw [← two_mul, ← pow_mul, ← pow_mul, show 2 ^ (m + 1) * U.card = 2 ^ m * (2 * U.card) by ring]
  exact mul_le_mul_of_nonneg_left (D.trace_stepU_le m U) (by positivity)

theorem tpow_proj_E_le (hz : 0 ≤ z) (U : Finset V) :
    tpow (m + 1) (D.proj U * D.E) ≤
      (z ^ (2 ^ (m + 1))) ^ U.card * (D.stepU ∅ ^ (2 ^ (m + 1))).trace.re := by
  have h1 := (D.keeps_E U).proj_comm subset_rfl
  have h3 : (D.proj U * D.E).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (D.proj_isHermitian U).eq, D.E_herm.eq, h1]
  have h4 : (D.proj U * D.E) ^ (2 ^ (m + 1 + 1)) =
      D.proj U * D.stepU Finset.univ ^ (2 ^ (m + 1)) := by
    rw [(show Commute (D.proj U) D.E from h1).mul_pow,
      (show IsIdempotentElem (D.proj U) from D.proj_mul_proj U).pow_eq (by positivity),
      D.stepU_univ, ← pow_two, ← pow_mul, ← pow_succ']
  rw [tpow_of_isHermitian _ h3, h4]
  refine (hdec Finset.univ U (Finset.subset_univ U)).trans ?_
  exact mul_le_mul_of_nonneg_left (D.trace_stepU_le m _) (by positivity)

theorem tpow_hop_le (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hnorm : ∀ b, (((a ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - (D.K b)ᴴ * D.K b).PosSemidef)
    (b : B) (U U' : Finset V) :
    tpow m (D.proj U * (D.E * D.hopOp (some b) * D.E) * D.proj U') ≤
      a ^ (2 ^ (m + 1)) * ((z ^ (2 ^ m)) ^ (U.card + U'.card) *
        (D.stepU ∅ ^ (2 ^ (m + 1))).trace.re) := by
  set Z := (D.stepU ∅ ^ (2 ^ (m + 1))).trace.re with hZ
  have hZ0 : 0 ≤ Z := by
    rw [hZ, ← tpow_of_isHermitian m (D.stepU_isHermitian ∅)]
    exact tpow_nonneg _ _
  have h1 : D.proj U * (D.E * D.hopOp (some b) * D.E) * D.proj U' =
      (D.proj U * D.E) * (D.hopOp (some b) * (D.proj U' * D.E)) := by
    rw [(D.keeps_E U').proj_comm subset_rfl]
    simp only [Matrix.mul_assoc]
  have h2 : (((a ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
      (D.hopOp (some b))ᴴ * D.hopOp (some b)).PosSemidef := by
    simpa [hopOp] using hnorm b
  have h3 := tpow_mul_sq_le m (D.proj U * D.E) (D.hopOp (some b) * (D.proj U' * D.E))
  have h4 := tpow_mul_le m (D.proj U' * D.E) h2
  have h5 := tpow_proj_E_le m hdec hz U
  have h6 := tpow_proj_E_le m hdec hz U'
  rw [h1]
  refine (pow_le_pow_iff_left₀ (tpow_nonneg _ _) (by positivity) two_ne_zero).1 (h3.trans ?_)
  calc tpow (m + 1) (D.proj U * D.E) * tpow (m + 1) (D.hopOp (some b) * (D.proj U' * D.E))
      ≤ ((z ^ (2 ^ (m + 1))) ^ U.card * Z) *
          (a ^ (2 ^ (m + 2)) * ((z ^ (2 ^ (m + 1))) ^ U'.card * Z)) :=
        mul_le_mul h5 (h4.trans (mul_le_mul_of_nonneg_left h6 (by positivity)))
          (tpow_nonneg _ _) (by positivity)
    _ = (a ^ (2 ^ (m + 1)) * ((z ^ (2 ^ m)) ^ (U.card + U'.card) * Z)) ^ 2 := by
        rw [show 2 ^ (m + 2) = 2 ^ (m + 1) * 2 by ring, pow_mul a]
        rw [show 2 ^ (m + 1) = 2 ^ m * 2 by ring, pow_mul z, pow_add]
        ring

end Bounds

/-! ### The expansion -/

/-- The term of the time step with the odd cells `y.1` and the hop `y.2`. -/
noncomputable def term (y : Finset V × Option B) : Matrix n n ℂ :=
  D.exact y.1 * (D.E * D.hopOp y.2 * D.E)

section Expansion

variable (N : ℕ) [NeZero N]

/-- The trace of a history. -/
noncomputable def hist (c : Conf V B (Fin N)) : ℂ :=
  (oprod (fun j => D.term (c (tick N j))) N).trace

omit [Fintype V] [Fintype B] in
theorem hist_eq_zero {c : Conf V B (Fin N)}
    (hc : ¬ Consistent p q (Equiv.addRight (1 : Fin N)) c) : D.hist N c = 0 := by
  have h1 : ∃ k x, ¬ (x ∈ (c (k + 1)).1 ↔ (x ∈ (c k).1 ↔ ¬ Touch p q (c k).2 x)) := by
    simpa [Consistent] using hc
  obtain ⟨k, x, hkx⟩ := h1
  have h2 := trace_oprod_insert (P := fun j => D.exact (c (tick N j)).1)
    (Z := fun j => D.E * D.hopOp (c (tick N j)).2 * D.E) (fun j => D.exact_mul_exact _)
    (NeZero.ne N) (by rw [tick_self])
  unfold hist term
  rw [h2, oprod_eq_zero k.2, Matrix.trace_zero]
  rw [tick_succ, tick_of_lt k.2]
  ext s t
  rw [exact, exact, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply]
  by_contra h3
  have h4 : D.o s = (c k).1 := by
    by_contra h4
    exact h3 (by simp [h4])
  have h5 : D.o t = (c (k + 1)).1 := by
    by_contra h5
    exact h3 (by simp [h5])
  have h6 := D.hopStep_ne (right_ne_zero_of_mul (left_ne_zero_of_mul h3)) x
  rw [h4, h5] at h6
  exact hkx h6

open scoped Classical in
/-- The sign of the hop of a step. -/
noncomputable def hopSign (pl : B → Prop) (h : Option B) : ℂ :=
  if ∃ b, h = some b ∧ pl b then -1 else 1

theorem flipStep_eq (pl : B → Prop) :
    D.flipStep pl = ∑ y : Finset V × Option B, hopSign pl y.2 • D.term y := by
  classical
  have h1 : (∑ A : Finset V, D.exact A) = 1 := by
    have h2 := D.proj_eq_sum ∅
    simp only [Finset.empty_subset, ite_true] at h2
    rw [← h2, proj]
    simp
  have h3 : (1 - ∑ b, (if pl b then (-1 : ℂ) else 1) • D.K b : Matrix n n ℂ) =
      ∑ h : Option B, hopSign pl h • D.hopOp h := by
    rw [Fintype.sum_option, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp [hopSign, hopOp]
    · exact Finset.sum_congr rfl fun b _ => by simp [hopSign, hopOp]
  rw [Fintype.sum_prod_type, flipStep, h3]
  simp only [term, ← Matrix.mul_smul, ← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul]
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun h _ => by
    simp only [Matrix.mul_smul, Matrix.smul_mul]

theorem trace_flipStep (pl : B → Prop) :
    (D.flipStep pl ^ N).trace = ∑ c : Conf V B (Fin N), (-1) ^ planeHops pl c * D.hist N c := by
  classical
  rw [← oprod_const, flipStep_eq,
    oprod_sum N fun _ (y : Finset V × Option B) => hopSign pl y.2 • D.term y, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [oprod_smul, Matrix.trace_smul, smul_eq_mul, hist,
    prod_tick N fun k => hopSign pl (c k).2]
  congr 1
  simp only [hopSign, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rfl

open scoped Classical in
/-- The sum over the histories that contain the loops of `G`. -/
noncomputable def histSum (G : Finset (Conf V B (Fin N))) : ℂ :=
  ∑ c : Conf V B (Fin N), if ∀ γ ∈ G, Sub p q γ c then D.hist N c else 0

theorem trace_flipStep_eq (hpq : ∀ b, p b ≠ q b) (pl : B → Prop) :
    (D.flipStep pl ^ N).trace =
      ∑ G ∈ (loops p q (Equiv.addRight (1 : Fin N)) pl).powerset,
        (-2 : ℂ) ^ G.card * D.histSum N G := by
  classical
  rw [trace_flipStep]
  simp only [histSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : Consistent p q (Equiv.addRight (1 : Fin N)) c
  · rw [sign_eq hpq pl hc]
    have h1 := Finset.sum_pow_mul_eq_add_pow (-2 : ℂ) 1
      ((loops p q (Equiv.addRight (1 : Fin N)) pl).filter fun γ => Sub p q γ c)
    rw [show (-2 : ℂ) + 1 = -1 by norm_num] at h1
    rw [← h1, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
      (loops p q (Equiv.addRight (1 : Fin N)) pl).powerset (fun G => ∀ γ ∈ G, Sub p q γ c),
      Finset.sum_eq_zero (s := Finset.filter (fun G => ¬ ∀ γ ∈ G, Sub p q γ c) _)
        fun G hG => by rw [ite_eq_right (Finset.mem_filter.1 hG).2, mul_zero], add_zero]
    refine Finset.sum_congr ?_ fun G hG => ?_
    · ext G
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_iff]
      exact ⟨fun h => ⟨fun γ hγ => (h hγ).1, fun γ hγ => (h hγ).2⟩,
        fun h γ hγ => ⟨h.1 hγ, h.2 γ hγ⟩⟩
    · rw [one_pow, mul_one, ite_eq_left (Finset.mem_filter.1 hG).2]
  · rw [D.hist_eq_zero N hc]
    simp

/-! ### The histories with given loops -/

/-- The cells of the loops of `G` at the time `k`. -/
def cells (G : Finset (Conf V B (Fin N))) (k : Fin N) : Finset V := G.biUnion fun γ => (γ k).1

open scoped Classical in
/-- The operator of the time step `k` for the histories which contain the loops of `G`. -/
noncomputable def loopStep (G : Finset (Conf V B (Fin N))) (c₀ : Conf V B (Fin N)) (k : Fin N) :
    Matrix n n ℂ :=
  if ∀ γ ∈ G, (γ k).2 = none then D.stepU (cells N G k) else D.E * D.hopOp (c₀ k).2 * D.E

variable {N}

open scoped Classical in
theorem sum_term_eq {G : Finset (Conf V B (Fin N))} {c₀ : Conf V B (Fin N)}
    (h₀ : ∀ γ ∈ G, Sub p q γ c₀) (k : Fin N) :
    (∑ y : Finset V × Option B, if ∀ γ ∈ G, (γ k).1 ⊆ y.1 ∧
      ((γ k).2 = y.2 ∨ ((γ k).2 = none ∧ ∀ x ∈ (γ k).1, ¬ Touch p q y.2 x))
      then D.term y else 0) = D.proj (cells N G k) * D.loopStep N G c₀ k := by
  have hcells : ∀ A : Finset V, cells N G k ⊆ A ↔ ∀ γ ∈ G, (γ k).1 ⊆ A := fun A => by
    simp [cells]
  by_cases hG : ∀ γ ∈ G, (γ k).2 = none
  · have h1 : ∀ y : Finset V × Option B, (∀ γ ∈ G, (γ k).1 ⊆ y.1 ∧
        ((γ k).2 = y.2 ∨ ((γ k).2 = none ∧ ∀ x ∈ (γ k).1, ¬ Touch p q y.2 x))) ↔
        (cells N G k ⊆ y.1 ∧ ∀ x ∈ cells N G k, ¬ Touch p q y.2 x) := by
      intro y
      rw [hcells]
      constructor
      · refine fun h => ⟨fun γ hγ => (h γ hγ).1, fun x hx => ?_⟩
        obtain ⟨γ, hγ, hxγ⟩ := Finset.mem_biUnion.1 hx
        rcases (h γ hγ).2 with h2 | h2
        · rw [← h2, hG γ hγ]
          simp [Touch]
        · exact h2.2 x hxγ
      · exact fun h γ hγ => ⟨h.1 γ hγ, Or.inr ⟨hG γ hγ, fun x hx =>
          h.2 x (Finset.mem_biUnion.2 ⟨γ, hγ, hx⟩)⟩⟩
    have h2 : D.stepU (cells N G k) = ∑ h : Option B,
        if ∀ x ∈ cells N G k, ¬ Touch p q h x then D.E * D.hopOp h * D.E else 0 := by
      rw [Fintype.sum_option, ite_eq_left (by simp [Touch]), stepU, mul_sub, sub_mul,
        sub_eq_add_neg, Finset.mul_sum, Finset.sum_mul, Finset.sum_filter,
        ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      have h3 : (∀ x ∈ cells N G k, ¬ Touch p q (some b) x) ↔
          (p b ∉ cells N G k ∧ q b ∉ cells N G k) := by
        constructor
        · exact fun h => ⟨fun hx => h _ hx ⟨b, rfl, Or.inl rfl⟩,
            fun hx => h _ hx ⟨b, rfl, Or.inr rfl⟩⟩
        · rintro ⟨h4, h5⟩ x hx ⟨b', hb', rfl | rfl⟩ <;>
            obtain rfl := Option.some_injective _ hb'
          · exact h4 hx
          · exact h5 hx
      by_cases h4 : p b ∉ cells N G k ∧ q b ∉ cells N G k
      · rw [ite_eq_left h4, ite_eq_left (h3.2 h4)]
        simp [hopOp]
      · rw [ite_eq_right h4, ite_eq_right fun h => h4 (h3.1 h), neg_zero]
    rw [loopStep, ite_eq_left hG, h2, proj_eq_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun h _ => ?_
    have h5 := h1 (A, h)
    dsimp only at h5 ⊢
    by_cases h3 : cells N G k ⊆ A <;> by_cases h4 : ∀ x ∈ cells N G k, ¬ Touch p q h x
    · rw [ite_eq_left (h5.2 ⟨h3, h4⟩), ite_eq_left h3, ite_eq_left h4, term]
    · rw [ite_eq_right fun h => h4 (h5.1 h).2, ite_eq_right h4, mul_zero]
    · rw [ite_eq_right fun h => h3 (h5.1 h).1, ite_eq_right h3, zero_mul]
    · rw [ite_eq_right fun h => h3 (h5.1 h).1, ite_eq_right h3, zero_mul]
  · have h1 : ∀ y : Finset V × Option B, (∀ γ ∈ G, (γ k).1 ⊆ y.1 ∧
        ((γ k).2 = y.2 ∨ ((γ k).2 = none ∧ ∀ x ∈ (γ k).1, ¬ Touch p q y.2 x))) ↔
        (cells N G k ⊆ y.1 ∧ y.2 = (c₀ k).2) := by
      intro y
      rw [hcells]
      constructor
      · refine fun h => ⟨fun γ hγ => (h γ hγ).1, ?_⟩
        push Not at hG
        obtain ⟨γ, hγ, hne⟩ := hG
        have h2 := (h γ hγ).2.resolve_right fun h3 => hne h3.1
        have h3 := (h₀ γ hγ k).2.resolve_right fun h3 => hne h3.1
        exact h2.symm.trans h3
      · rintro ⟨h2, h3⟩ γ hγ
        refine ⟨h2 γ hγ, ?_⟩
        rw [h3]
        exact (h₀ γ hγ k).2
    rw [loopStep, ite_eq_right hG, proj_eq_sum, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_eq_single (c₀ k).2]
    · have h5 := h1 (A, (c₀ k).2)
      dsimp only at h5 ⊢
      by_cases h3 : cells N G k ⊆ A
      · rw [ite_eq_left (h5.2 ⟨h3, rfl⟩), ite_eq_left h3, term]
      · rw [ite_eq_right fun h => h3 (h5.1 h).1, ite_eq_right h3, zero_mul]
    · exact fun h _ hne => ite_eq_right fun h2 => hne ((h1 (A, h)).1 h2).2
    · exact fun h => absurd (Finset.mem_univ _) h

theorem histSum_eq {G : Finset (Conf V B (Fin N))} {c₀ : Conf V B (Fin N)}
    (h₀ : ∀ γ ∈ G, Sub p q γ c₀) :
    D.histSum N G = (oprod (fun j => D.proj (cells N G (tick N j)) *
      D.loopStep N G c₀ (tick N j)) N).trace := by
  classical
  simp only [← D.sum_term_eq h₀]
  rw [oprod_sum N fun k (y : Finset V × Option B) => if ∀ γ ∈ G, (γ k).1 ⊆ y.1 ∧
      ((γ k).2 = y.2 ∨ ((γ k).2 = none ∧ ∀ x ∈ (γ k).1, ¬ Touch p q y.2 x))
      then D.term y else 0, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : ∀ γ ∈ G, Sub p q γ c
  · rw [ite_eq_left hc, hist]
    congr 1
    exact oprod_congr fun j _ => (ite_eq_left fun γ hγ => hc γ hγ (tick N j)).symm
  · rw [ite_eq_right hc]
    push Not at hc
    obtain ⟨γ, hγ, hsub⟩ := hc
    obtain ⟨k, hk⟩ := not_forall.1 hsub
    rw [oprod_eq_zero k.2, Matrix.trace_zero]
    rw [tick_of_lt k.2]
    exact ite_eq_right fun h => hk (h γ hγ)

end Expansion

/-- The bound for the sum over the histories which contain the loops of `G`. -/
theorem norm_histSum_le (m N : ℕ) [NeZero N] (hN : N = 2 ^ (m + 1)) {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hpq : ∀ b, p b ≠ q b) (pl : B → Prop)
    (hnorm : ∀ b, (((a ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - (D.K b)ᴴ * D.K b).PosSemidef)
    (hdec : ∀ U W : Finset V, W ⊆ U → (D.proj W * D.stepU U ^ N).trace.re ≤
      (z ^ N) ^ W.card * (D.stepU U ^ N).trace.re)
    (G : Finset (Conf V B (Fin N)))
    (hG : G ⊆ loops p q (Equiv.addRight (1 : Fin N)) pl) :
    ‖D.histSum N G‖ ≤
      (∏ γ ∈ G, weight a z γ) * (D.stepU ∅ ^ N).trace.re := by
  classical
  have hdec' := hdec
  rw [hN] at hdec'
  set Z := (D.stepU ∅ ^ N).trace.re with hZ
  have hZ0 : 0 ≤ Z := by
    rw [hZ, hN, ← tpow_of_isHermitian m (D.stepU_isHermitian ∅)]
    exact tpow_nonneg _ _
  have hw : ∀ γ : Conf V B (Fin N), 0 ≤ weight a z γ := fun γ => by unfold weight; positivity
  by_cases hex : ∃ c₀, Consistent p q (Equiv.addRight (1 : Fin N)) c₀ ∧ ∀ γ ∈ G, Sub p q γ c₀
  swap
  · have h1 : D.histSum N G = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      split_ifs with h2
      · exact D.hist_eq_zero N fun h3 => hex ⟨c, h3, h2⟩
      · rfl
    rw [h1, norm_zero]
    exact mul_nonneg (Finset.prod_nonneg fun γ _ => hw γ) hZ0
  obtain ⟨c₀, hc₀, h₀⟩ := hex
  have hloop : ∀ γ ∈ G, IsLoop p q (Equiv.addRight (1 : Fin N)) pl γ := fun γ hγ =>
    (Finset.mem_filter.1 (hG hγ)).2
  let U : Fin N → Finset V := cells N G
  let act : Fin N → Prop := fun k => ¬ ∀ γ ∈ G, (γ k).2 = none
  have hstay : ∀ k, ¬ act k → U (k + 1) = U k := by
    intro k hk
    have hk' : ∀ γ ∈ G, (γ k).2 = none := not_not.1 hk
    ext x
    simp only [U, cells, Finset.mem_biUnion]
    refine exists_congr fun γ => and_congr_right fun hγ => ?_
    exact (hloop γ hγ).1.not_touched (k := k) (by simp [Touch, hk' γ hγ])
  have hstep : ∀ k, tpow m (D.proj (U k) * D.loopStep N G c₀ k * D.proj (U (k + 1))) ≤
      (if act k then a ^ N else 1) * ((z ^ (2 ^ m)) ^ ((U k).card + (U (k + 1)).card) * Z) := by
    intro k
    by_cases hk : act k
    · rw [loopStep, ite_eq_right hk, ite_eq_left hk]
      have h1 : ∃ b, (c₀ k).2 = some b := by
        have hk' : ∃ γ ∈ G, (γ k).2 ≠ none := by simpa [act] using hk
        obtain ⟨γ, hγ, hne⟩ := hk'
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hne
        exact ⟨b, (h₀ γ hγ).hop_eq hb⟩
      obtain ⟨b, hb⟩ := h1
      rw [hb]
      have h2 := tpow_hop_le m hdec' ha hz hnorm b (U k) (U (k + 1))
      rwa [← hN] at h2
    · rw [loopStep, ite_eq_left (not_not.1 hk), ite_eq_right hk, hstay k hk, one_mul]
      have h2 := tpow_stay_le m hdec' hz (U k)
      rwa [← hN] at h2
  have hNpos : N ≠ 0 := NeZero.ne N
  -- Hoelder
  have h1 : ‖D.histSum N G‖ ^ N ≤
      ∏ k : Fin N, ((if act k then a ^ N else 1) *
        ((z ^ (2 ^ m)) ^ ((U k).card + (U (k + 1)).card) * Z)) := by
    rw [D.histSum_eq h₀, trace_oprod_insert (P := fun j => D.proj (U (tick N j)))
      (Z := fun j => D.loopStep N G c₀ (tick N j)) (fun j => D.proj_mul_proj _) hNpos
      (by rw [tick_self])]
    have h2 := holder_dyadic m fun j => D.proj (U (tick N j)) * D.loopStep N G c₀ (tick N j) *
      D.proj (U (tick N (j + 1)))
    rw [← hN] at h2
    refine h2.trans ?_
    simp only [tick_succ]
    rw [prod_tick N fun k => tpow m (D.proj (U k) * D.loopStep N G c₀ k * D.proj (U (k + 1)))]
    exact Finset.prod_le_prod₀ (fun k _ => tpow_nonneg _ _) fun k _ => hstep k
  -- the product of the bounds
  have h2 : ∏ k : Fin N, ((if act k then a ^ N else 1) *
        ((z ^ (2 ^ m)) ^ ((U k).card + (U (k + 1)).card) * Z)) =
      (a ^ (Finset.univ.filter act).card * z ^ (∑ k, (U k).card) * Z) ^ N := by
    have h3 : ∏ k : Fin N, (z ^ (2 ^ m)) ^ (U (k + 1)).card =
        ∏ k : Fin N, (z ^ (2 ^ m)) ^ (U k).card :=
      Equiv.prod_comp (Equiv.addRight (1 : Fin N)) fun k => (z ^ (2 ^ m)) ^ (U k).card
    have h4 : ∏ k : Fin N, (if act k then a ^ N else 1) =
        (a ^ (Finset.univ.filter act).card) ^ N := by
      convert prod_ite_pow act a N
    simp only [pow_add, Finset.prod_mul_distrib, h3, h4, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
    rw [mul_pow, mul_pow, ← mul_assoc]
    congr 2
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    generalize ∑ k, (U k).card = x
    rw [hN, pow_succ]
    ring
  have h4 : ‖D.histSum N G‖ ≤ a ^ (Finset.univ.filter act).card * z ^ (∑ k, (U k).card) * Z :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) hNpos).1 (h1.trans h2.le)
  -- the loops of `G` are disjoint
  have hdisj : ∀ γ ∈ G, ∀ γ' ∈ G, γ ≠ γ' → ∀ k,
      Disjoint (γ k).1 (γ' k).1 ∧ ((γ k).2 = none ∨ (γ' k).2 = none) :=
    fun γ hγ γ' hγ' hne k => disjoint_of_ne hpq hc₀ (hloop γ hγ) (hloop γ' hγ') (h₀ γ hγ)
      (h₀ γ' hγ') hne k
  have h5 : (Finset.univ.filter act).card = ∑ γ ∈ G, hops γ := by
    have h6 : Finset.univ.filter act =
        G.biUnion fun γ => Finset.univ.filter fun k => (γ k).2 ≠ none := by
      ext k
      simp [act]
    rw [h6, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun γ _ => by unfold hops; congr!
    · intro γ hγ γ' hγ' hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro k hk hk'
      rcases (hdisj γ hγ γ' hγ' hne k).2 with h7 | h7
      · exact (Finset.mem_filter.1 hk).2 h7
      · exact (Finset.mem_filter.1 hk').2 h7
  have h6 : ∑ k, (U k).card = ∑ γ ∈ G, size γ := by
    simp only [size]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Finset.card_biUnion fun γ hγ γ' hγ' hne => (hdisj γ hγ γ' hγ' hne k).1
  rw [h5, h6] at h4
  simpa only [weight, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] using h4

/-- The change of the sign of the hops on the plane changes the partition function at most by the
factor that is given by the winding loops. -/
theorem trace_flipStep_le (m : ℕ) {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hpq : ∀ b, p b ≠ q b) (pl : B → Prop)
    (hnorm : ∀ b, (((a ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - (D.K b)ᴴ * D.K b).PosSemidef)
    (hdec : ∀ U W : Finset V, W ⊆ U → (D.proj W * D.stepU U ^ (2 ^ (m + 1))).trace.re ≤
      (z ^ (2 ^ (m + 1))) ^ W.card * (D.stepU U ^ (2 ^ (m + 1))).trace.re) :
    (D.flipStep pl ^ (2 ^ (m + 1))).trace.re ≤
      (∏ γ ∈ loops p q (Equiv.addRight (1 : Fin (2 ^ (m + 1)))) pl, (1 + 2 * weight a z γ)) *
        (D.stepU ∅ ^ (2 ^ (m + 1))).trace.re := by
  classical
  set Z := (D.stepU ∅ ^ (2 ^ (m + 1))).trace.re with hZ
  refine (Complex.re_le_norm _).trans ?_
  rw [D.trace_flipStep_eq (2 ^ (m + 1)) hpq pl, Finset.prod_one_add, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun G hG => ?_)
  rw [norm_mul, norm_pow, norm_neg, Complex.norm_ofNat, Finset.prod_mul_distrib,
    Finset.prod_const, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (D.norm_histSum_le m _ rfl ha hz hpq pl hnorm hdec G (Finset.mem_powerset.1 hG)) (by positivity)

end HopData

end MeissnerFlux.Loops
