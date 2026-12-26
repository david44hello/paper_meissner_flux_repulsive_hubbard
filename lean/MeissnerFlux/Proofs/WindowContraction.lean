-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.WindowMirror

/-!
# Kernels with contractions, and the inequality of Cauchy and Schwarz

An operator of a window is a sum `∑ χ(k) (κ a)_k Θ(b_k)` with a contraction `κ`. Products of such
operators are of the same kind, and the trace obeys the inequality of Cauchy and Schwarz.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux.Win

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Contractions -/

section Contr

/-- The matrix is a contraction of the space `ℓ²(K)`. -/
def Contr {K : Type*} [Fintype K] (κ : K → K → ℂ) : Prop :=
  ∀ x : K → ℂ, ∑ k, ‖∑ k', κ k k' * x k'‖ ^ 2 ≤ ∑ k, ‖x k‖ ^ 2

theorem contr_of_norm_le {K : Type*} [Fintype K] [DecidableEq K] {κ : Matrix K K ℂ}
    (h : ‖κ‖ ≤ 1) : Contr κ := by
  intro x
  have h1 := Matrix.l2_opNorm_mulVec κ (WithLp.toLp 2 x)
  have h2 := h1.trans (mul_le_of_le_one_left (norm_nonneg _) h)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h3
  exact h3

theorem Contr.prod {K K' : Type*} [Fintype K] [Fintype K'] {κ : K → K → ℂ} {κ' : K' → K' → ℂ}
    (h : Contr κ) (h' : Contr κ') :
    Contr (fun (p q : K × K') => κ p.1 q.1 * κ' p.2 q.2) := by
  intro x
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  set y : K → K' → ℂ := fun k l' => ∑ k', κ k k' * x (k', l') with hy
  have e : ∀ k l, ∑ q : K × K', κ k q.1 * κ' l q.2 * x q = ∑ l', κ' l l' * y k l' := by
    intro k l
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [hy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    ring
  calc ∑ k, ∑ l, ‖∑ q : K × K', κ k q.1 * κ' l q.2 * x q‖ ^ 2
      = ∑ k, ∑ l, ‖∑ l', κ' l l' * y k l'‖ ^ 2 := by simp only [e]
    _ ≤ ∑ k, ∑ l', ‖y k l'‖ ^ 2 := Finset.sum_le_sum fun k _ => h' (y k)
    _ = ∑ l', ∑ k, ‖y k l'‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ l', ∑ k', ‖x (k', l')‖ ^ 2 := Finset.sum_le_sum fun l' _ => h fun k' => x (k', l')

/-- `cos φ + sin φ X` with an anti-Hermitian contraction `X`. -/
theorem norm_cos_add_sin_le {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}
    (hX : Xᴴ = -X) (hX1 : ‖X‖ ≤ 1) {r t : ℝ} (h : r ^ 2 + t ^ 2 = 1) :
    ‖(r : ℂ) • (1 : Matrix n n ℂ) + (t : ℂ) • X‖ ≤ 1 := by
  set Y := (r : ℂ) • (1 : Matrix n n ℂ) + (t : ℂ) • X with hY
  have h1 : Yᴴ * Y = ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - ((t ^ 2 : ℝ) : ℂ) • (X * X) := by
    have hs : ∀ q : ℝ, star (q : ℂ) = q := fun q => Complex.conj_ofReal q
    rw [hY, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hX, hs, hs]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.neg_mul, smul_neg, smul_smul, smul_add]
    push_cast
    module
  have h0 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty n with hn | hn
    · rw [Subsingleton.elim (1 : Matrix n n ℂ) 0, norm_zero]
      exact zero_le_one
    · exact le_of_eq CStarRing.norm_one
  have h2 : ‖Yᴴ * Y‖ ≤ 1 := by
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r), abs_of_nonneg (sq_nonneg t), ← h]
    refine add_le_add (mul_le_of_le_one_right (sq_nonneg _) h0)
      (mul_le_of_le_one_right (sq_nonneg _) ((norm_mul_le _ _).trans ?_))
    exact mul_le_one₀ hX1 (norm_nonneg _) hX1
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at h2
  nlinarith [norm_nonneg Y]

end Contr

theorem chi_add (n k : ℕ) : chi (n + k) = chi n * chi k * (-1) ^ (n * k) := by
  rw [chi_eq, chi_eq, chi_eq, choose_two_add]
  ring

theorem chi_congr {n k : ℕ} (h : (-1 : ℂ) ^ n = (-1) ^ k) : chi n = chi k := by
  unfold chi
  rcases Nat.even_or_odd n with hn | hn <;> rcases Nat.even_or_odd k with hk | hk
  · rw [ite_eq_left hn, ite_eq_left hk]
  · rw [hn.neg_one_pow, hk.neg_one_pow] at h
    norm_num at h
  · rw [hn.neg_one_pow, hk.neg_one_pow] at h
    norm_num at h
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 hn), ite_eq_right (Nat.not_even_iff_odd.2 hk)]

/-! ### Kernels -/

section Ker

variable {N : Type*} [Fintype N] [LinearOrder N]

/-- `T` is a sum over the vectors `κ a` and `b` with a contraction `κ`, and `T₁`, `T₂` are the
reflected sums. -/
def IsKer (S : Set N) (W : Op N) (T T₁ T₂ : Op N) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (p : K → ℕ) (κ : K → K → ℂ) (a b : K → Op N),
    Contr κ ∧ (∀ k k', κ k k' ≠ 0 → (-1 : ℂ) ^ p k' = (-1) ^ p k) ∧
    (∀ k, a k ∈ modeAlg S ∧ IsGraded (p k) (a k)) ∧
    (∀ k, b k ∈ modeAlg S ∧ IsGraded (p k) (b k)) ∧
    T = ∑ k, chi (p k) • ((∑ k', κ k k' • a k') * mirror W (b k)) ∧
    T₁ = ∑ k, chi (p k) • (a k * mirror W (a k)) ∧
    T₂ = ∑ k, chi (p k) • (b k * mirror W (b k))

variable {S : Set N} {W : Op N}

theorem IsKer.one (hW : Wᴴ * W = 1) : IsKer S W 1 1 1 := by
  refine ⟨Unit, inferInstance, fun _ => 0, fun _ _ => 1, fun _ => 1, fun _ => 1, fun x => by simp,
    fun _ _ _ => rfl, fun _ => ⟨one_mem _, isEvenOp_one.isGraded⟩,
    fun _ => ⟨one_mem _, isEvenOp_one.isGraded⟩, ?_, ?_, ?_⟩ <;>
    simp [chi, Mir.one hW]

theorem isGraded_finset_sum {k : ℕ} {ι : Type*} (s : Finset ι) (X : ι → Op N)
    (hX : ∀ i ∈ s, IsGraded k (X i)) : IsGraded k (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isGraded_zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hX a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hX i (Finset.mem_insert_of_mem hi))

theorem kernel_graded {K : Type*} [Fintype K] {p : K → ℕ} {κ : K → K → ℂ} {a : K → Op N}
    (hκ : ∀ k k', κ k k' ≠ 0 → (-1 : ℂ) ^ p k' = (-1) ^ p k)
    (ha : ∀ k, a k ∈ modeAlg S ∧ IsGraded (p k) (a k)) (k : K) :
    (∑ k', κ k k' • a k') ∈ modeAlg S ∧ IsGraded (p k) (∑ k', κ k k' • a k') := by
  refine ⟨Subalgebra.sum_mem _ fun k' _ => Subalgebra.smul_mem _ (ha k').1 _,
    isGraded_finset_sum _ _ fun k' _ => ?_⟩
  by_cases h : κ k k' = 0
  · rw [h, zero_smul]
    exact isGraded_zero _
  · exact ((ha k').2.congr (hκ k k' h)).smul _

theorem sum_mul_sum_mirror (hW : Wᴴ * W = 1) (hmap : ∀ A ∈ modeAlg S, mirror W A ∈ modeAlg Sᶜ)
    (hpar : mirror W (parity N) = parity N) {K K' : Type*} [Fintype K] [Fintype K']
    {p : K → ℕ} {p' : K' → ℕ} {a b : K → Op N} {a' b' : K' → Op N}
    (hb : ∀ k, b k ∈ modeAlg S ∧ IsGraded (p k) (b k))
    (ha' : ∀ k, a' k ∈ modeAlg S ∧ IsGraded (p' k) (a' k)) :
    (∑ k, chi (p k) • (a k * mirror W (b k))) * (∑ k, chi (p' k) • (a' k * mirror W (b' k))) =
      ∑ q : K × K', chi (p q.1 + p' q.2) • (a q.1 * a' q.2 * mirror W (b q.1 * b' q.2)) := by
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  have hswap := mul_comm_of_isGraded (ha' k').1 (hmap _ (hb k).1) (ha' k').2
    ((hb k).2.mirror hW hpar)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, chi_add, Mir.mul hW]
  calc (chi (p k) * chi (p' k')) • (a k * mirror W (b k) * (a' k' * mirror W (b' k')))
      = (chi (p k) * chi (p' k')) • (a k * (mirror W (b k) * a' k') * mirror W (b' k')) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hswap, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        simp only [Matrix.mul_assoc]

theorem IsKer.mul (hW : Wᴴ * W = 1) (hmap : ∀ A ∈ modeAlg S, mirror W A ∈ modeAlg Sᶜ)
    (hpar : mirror W (parity N) = parity N) {T T₁ T₂ R R₁ R₂ : Op N} (hT : IsKer S W T T₁ T₂)
    (hR : IsKer S W R R₁ R₂) : IsKer S W (T * R) (T₁ * R₁) (T₂ * R₂) := by
  obtain ⟨K, _, p, κ, a, b, hκ, hp, ha, hb, rfl, rfl, rfl⟩ := hT
  obtain ⟨K', _, p', κ', a', b', hκ', hp', ha', hb', rfl, rfl, rfl⟩ := hR
  refine ⟨K × K', inferInstance, fun q => p q.1 + p' q.2,
    fun q r => κ q.1 r.1 * κ' q.2 r.2, fun q => a q.1 * a' q.2, fun q => b q.1 * b' q.2,
    hκ.prod hκ', fun q r h => ?_, fun q => ⟨mul_mem (ha _).1 (ha' _).1, (ha _).2.mul (ha' _).2⟩,
    fun q => ⟨mul_mem (hb _).1 (hb' _).1, (hb _).2.mul (hb' _).2⟩, ?_, ?_, ?_⟩
  · rw [pow_add, pow_add, hp _ _ (left_ne_zero_of_mul h), hp' _ _ (right_ne_zero_of_mul h)]
  · rw [sum_mul_sum_mirror hW hmap hpar hb (kernel_graded hp' ha')]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 2
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · exact sum_mul_sum_mirror hW hmap hpar ha ha'
  · exact sum_mul_sum_mirror hW hmap hpar hb hb'

theorem IsKer.ofFn (hW : Wᴴ * W = 1) (hmap : ∀ A ∈ modeAlg S, mirror W A ∈ modeAlg Sᶜ)
    (hpar : mirror W (parity N) = parity N) {n : ℕ} (T T₁ T₂ : Fin n → Op N)
    (h : ∀ w, IsKer S W (T w) (T₁ w) (T₂ w)) :
    IsKer S W (List.ofFn T).prod (List.ofFn T₁).prod (List.ofFn T₂).prod := by
  induction n with
  | zero => simpa using IsKer.one hW
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact (h 0).mul hW hmap hpar (ih _ _ _ fun w => h _)

theorem trace_graded (p : ℕ) {X : Op N} (hX : IsGraded p X) : chi p * X.trace = X.trace := by
  rcases Nat.even_or_odd p with h | h
  · simp [chi, h]
  · rw [(hX.isOddOp h).trace_eq_zero, mul_zero]

theorem IsKer.norm_trace_sq_le (hW : Wᴴ * W = 1)
    (hmap : ∀ A ∈ modeAlg S, mirror W A ∈ modeAlg Sᶜ) {T T₁ T₂ : Op N}
    (hT : IsKer S W T T₁ T₂) : ‖T.trace‖ ^ 2 ≤ ‖T₁.trace‖ * ‖T₂.trace‖ := by
  obtain ⟨K, _, p, κ, a, b, hκ, hp, ha, hb, rfl, rfl, rfl⟩ := hT
  set r : ℝ := ((2 : ℝ) ^ Fintype.card N)⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hself : ∀ c : K → Op N, (∀ k, c k ∈ modeAlg S ∧ IsGraded (p k) (c k)) →
      ‖(∑ k, chi (p k) • (c k * mirror W (c k))).trace‖ = r * ∑ k, ‖(c k).trace‖ ^ 2 := by
    intro c hc
    have h1 : (∑ k, chi (p k) • (c k * mirror W (c k))).trace =
        ((r * ∑ k, ‖(c k).trace‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.trace_sum]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.trace_smul, trace_mul_mirror hW hmap (hc k).1 (hc k).1, smul_eq_mul]
      have h2 := trace_graded (p k) (hc k).2
      have h3 : (c k).trace * starRingEnd ℂ (c k).trace = (‖(c k).trace‖ : ℂ) ^ 2 :=
        Complex.mul_conj' _
      rw [← h3]
      linear_combination ((r : ℂ) * starRingEnd ℂ (c k).trace) * h2
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg hr0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hself a ha, hself b hb]
  set y : K → ℂ := fun k => ∑ k', κ k k' * (a k').trace with hy
  have h1 : ‖(∑ k, chi (p k) • ((∑ k', κ k k' • a k') * mirror W (b k))).trace‖ ≤
      r * ∑ k, ‖y k‖ * ‖(b k).trace‖ := by
    rw [Matrix.trace_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
    rw [Matrix.trace_smul, trace_mul_mirror hW hmap (kernel_graded hp ha k).1 (hb k).1,
      smul_eq_mul, norm_mul, norm_chi, one_mul, norm_mul, norm_mul, RCLike.norm_conj,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, Matrix.trace_sum]
    simp only [Matrix.trace_smul, smul_eq_mul, hy]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖y k‖) fun k => ‖(b k).trace‖
  have h3 : ∑ k, ‖y k‖ ^ 2 ≤ ∑ k, ‖(a k).trace‖ ^ 2 := hκ fun k => (a k).trace
  have h4 : 0 ≤ ∑ k, ‖(b k).trace‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ‖(∑ k, chi (p k) • ((∑ k', κ k k' • a k') * mirror W (b k))).trace‖ ^ 2
      ≤ (r * ∑ k, ‖y k‖ * ‖(b k).trace‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = r ^ 2 * (∑ k, ‖y k‖ * ‖(b k).trace‖) ^ 2 := by ring
    _ ≤ r ^ 2 * ((∑ k, ‖(a k).trace‖ ^ 2) * ∑ k, ‖(b k).trace‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h3 h4)) (sq_nonneg _)
    _ = _ := by ring

end Ker

/-! ### Diagonal operators on the Fock space over the events -/

section Gam

variable {E : Type*} [Fintype E] [LinearOrder E]

/-- The multiplication of each event `m` by the number `μ m`. -/
noncomputable def gam (μ : E → ℂ) : Op E := Matrix.diagonal fun h => ∏ m ∈ h, μ m

theorem ann_mul_gam (μ : E → ℂ) (m : E) : ann m * gam μ = μ m • (gam μ * ann m) := by
  ext s t
  rw [gam, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
  unfold ann
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    rw [← Finset.mul_prod_erase t μ h1]
    ring
  · simp

theorem gam_conjTranspose (μ : E → ℂ) : (gam μ)ᴴ = gam fun m => starRingEnd ℂ (μ m) := by
  unfold gam
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext h
  rw [Pi.star_apply]
  exact map_prod (starRingEnd ℂ) _ _

theorem norm_gam_le {μ : E → ℂ} (h : ∀ m, ‖μ m‖ ≤ 1) : ‖gam μ‖ ≤ 1 := by
  unfold gam
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => ?_
  rw [norm_prod]
  exact (Finset.prod_induction (fun m => ‖μ m‖) (fun r => 0 ≤ r ∧ r ≤ 1)
    (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) ⟨zero_le_one, le_rfl⟩
    fun m _ => ⟨norm_nonneg _, h m⟩).2

theorem isEvenOp_gam (μ : E → ℂ) : IsEvenOp (gam μ) := by
  unfold IsEvenOp gam parity
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  have : ((-1 : ℂ) ^ s.card) * (-1) ^ s.card = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination (∏ m ∈ s, μ m) * this

variable {N : Type*} [Fintype N] [LinearOrder N]

theorem act_gam (μ : E → ℂ) (v : Finset E → Op N) (h : Finset E) :
    act (gam μ) v h = (∏ m ∈ h, μ m) • v h := by
  unfold act gam
  rw [Finset.sum_eq_single h]
  · rw [Matrix.diagonal_apply_eq]
  · intro h' _ hne
    rw [Matrix.diagonal_apply_ne _ hne.symm, zero_smul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

theorem _root_.MeissnerFlux.IsEvenOp.mul' {X Y : Op E} (hX : IsEvenOp X) (hY : IsEvenOp Y) : IsEvenOp (X * Y) := by
  unfold IsEvenOp at *
  rw [parity_conj_mul, hX, hY]

theorem _root_.MeissnerFlux.IsEvenOp.apply {V : Op E} (hV : IsEvenOp V) {h k : Finset E} (hne : V h k ≠ 0) :
    (-1 : ℂ) ^ k.card = (-1) ^ h.card := by
  have h1 := congrFun (congrFun hV h) k
  unfold parity at h1
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
  have h2 : (-1 : ℂ) ^ h.card * (-1) ^ k.card = 1 := by
    apply mul_right_cancel₀ hne
    linear_combination h1
  have h3 : (-1 : ℂ) ^ h.card * (-1) ^ h.card = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination (-1 : ℂ) ^ h.card * h2 - (-1 : ℂ) ^ k.card * h3

/-- The pairing of two vectors of the left half over the sets of the hops. -/
noncomputable def pairing (W : Op N) (X Y : Finset E → Op N) : Op N :=
  ∑ h : Finset E, chi h.card • (X h * mirror W (Y h))

theorem pairing_act_right (W : Op N) {V : Op E} (hV : IsEvenOp V) (X Y : Finset E → Op N) :
    pairing W X (act V Y) = pairing W (act Vᴴ X) Y := by
  unfold pairing act
  have h1 : ∀ h, chi h.card • (X h * mirror W (∑ k, V h k • Y k)) =
      ∑ k, (chi h.card * starRingEnd ℂ (V h k)) • (X h * mirror W (Y k)) := by
    intro h
    rw [Mir.sum, Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Mir.smul, Matrix.mul_smul, smul_smul]
  have h2 : ∀ k, chi k.card • ((∑ h, Vᴴ k h • X h) * mirror W (Y k)) =
      ∑ h, (chi k.card * starRingEnd ℂ (V h k)) • (X h * mirror W (Y k)) := by
    intro k
    rw [Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.smul_mul, smul_smul]
    rfl
  simp only [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => ?_
  by_cases hne : V h k = 0
  · simp [hne]
  · rw [chi_congr (hV.apply hne)]

theorem pairing_add_left (W : Op N) (X X' Y : Finset E → Op N) :
    pairing W (X + X') Y = pairing W X Y + pairing W X' Y := by
  unfold pairing
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Pi.add_apply, Matrix.add_mul, smul_add]

theorem pairing_smul_left (W : Op N) (z : ℂ) (X Y : Finset E → Op N) :
    pairing W (z • X) Y = z • pairing W X Y := by
  unfold pairing
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Pi.smul_apply, Matrix.smul_mul, smul_comm]

end Gam

end MeissnerFlux.Win
