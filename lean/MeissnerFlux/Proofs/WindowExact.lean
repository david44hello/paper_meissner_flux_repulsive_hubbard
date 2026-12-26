-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.WindowLattice

/-!
# The exact formula for one window

The factors of the cut bonds act as contractions on the Fock space over the hops through the
planes, equation (RPsource) of the paper.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MeissnerFlux.Win

open scoped Matrix Matrix.Norms.L2Operator

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]
variable {S : CellData C} {j : Fin d} {a : ZMod L} {τ : Torus d L → ℤˣ} {W : Op (Mode d L C)}

/-! ### The weights of the hops through the planes -/

open scoped Classical in
/-- The potential on the cut bond with the left end `x`, with the orientation of the bond. -/
noncomputable def cutPot (j : Fin d) (a : ZMod L) (A : Bond d L → ℝ) (x : Torus d L) : ℝ :=
  ∑ b : {b : Bond d L // IsCut j a b}, if leftEnd j a b.1 = x then cutOrient j a b.1 * A b.1 else 0

open scoped Classical in
theorem cutPot_leftEnd (hL : Even L) (hL4 : 4 ≤ L) (A : Bond d L → ℝ) {b : Bond d L}
    (hb : IsCut j a b) : cutPot j a A (leftEnd j a b) = cutOrient j a b * A b := by
  unfold cutPot
  rw [Finset.sum_eq_single ⟨b, hb⟩]
  · simp
  · intro b' _ hne
    rw [ite_eq_right]
    exact fun h => hne (Subtype.ext (leftEnd_inj hL hL4 b'.2 hb h))
  · intro h
    exact absurd (Finset.mem_univ _) h

open scoped Classical in
theorem cutPot_zero {A : Bond d L → ℝ} (hA : ∀ b, IsCut j a b → A b = 0) (x : Torus d L) :
    cutPot j a A x = 0 := by
  unfold cutPot
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [hA b.1 b.2]
  simp

open scoped Classical in
/-- The square root of the weight of a hop, zero for all letters away from the planes. -/
noncomputable def hopMu (j : Fin d) (a : ZMod L) (t' s : ℝ) (M : ℕ) (l : PLetter d L C) : ℝ :=
  if ∃ b, IsCut j a b ∧ leftEnd j a b = (ofLex l).1.cell then √(s * t' / M) else 0

/-- The square root of the phase of a hop. -/
noncomputable def hopNu (j : Fin d) (a : ZMod L) (A : Bond d L → ℝ) (l : PLetter d L C) : ℂ :=
  Complex.exp (Complex.I *
    (((if (ofLex l).2 then 1 else -1) * (cutPot j a A (ofLex l).1.cell / 2) : ℝ) : ℂ))

/-- The weight of a hop with its phase. -/
noncomputable def hopG (j : Fin d) (a : ZMod L) (t' s : ℝ) (M : ℕ) (A : Bond d L → ℝ)
    (l : PLetter d L C) : ℂ := (hopMu j a t' s M l : ℂ) ^ 2 * hopNu j a A l ^ 2

theorem norm_hopNu (A : Bond d L → ℝ) (l : PLetter d L C) : ‖hopNu j a A l‖ = 1 := by
  unfold hopNu
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

section Cut

variable {M : ℕ}

/-- The multiplication by the square roots of the weights. -/
noncomputable def gamMu (C : Type) [Fintype C] (j : Fin d) (a : ZMod L) (t' s : ℝ) (M : ℕ) :
    Op (Event M (PLetter d L C)) := gam fun m => (hopMu j a t' s M (evLetter m) : ℂ)

/-- The multiplication by the square roots of the phases. -/
noncomputable def gamNu (C : Type) [Fintype C] (j : Fin d) (a : ZMod L) (M : ℕ)
    (A : Bond d L → ℝ) : Op (Event M (PLetter d L C)) := gam fun m => hopNu j a A (evLetter m)

theorem lift_empty_eq (hW : IsMirrorMap S j a τ W) (hL : Even L) (t' s : ℝ) (A : Bond d L → ℝ)
    (v u : Finset (Event M (PLetter d L C)) → Op (Mode d L C)) :
    (halvesOf hW hL).lift (hopG j a t' s M A) 1 v u ∅ =
      pairing W (act (gamNu C j a M A * gamNu C j a M A) (act (gamMu C j a t' s M) v))
        (act (gamMu C j a t' s M) u) := by
  rw [Halves.lift_empty]
  unfold pairing gamNu gamMu
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [act_mul, act_gam, act_gam, act_gam, act_gam, Mir.smul, map_prod]
  simp only [Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  change _ • (v h * mirror W (u h)) = _
  congr 1
  unfold hopG
  rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow]
  ring

/-- The pair field at a cut cell, in terms of the operator `V`. -/
theorem gamMu_mul_pairSourceAt (S : CellData C) {t' s : ℝ} (ht' : 0 < t') (hs : 0 < s)
    (hM : 0 < M) (γ : ℝ) {b : Bond d L} (hb : IsCut j a b) :
    gamMu C j a t' s M * pairSourceAt S s M γ (leftEnd j a b) =
      hopV S t' s M γ (leftEnd j a b) * gamMu C j a t' s M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hq : 0 < s * t' / M := by positivity
  have h := pairSourceAt_mul_gam (M := M) S s γ (leftEnd j a b)
    (fun l : PLetter d L C => (hopMu j a t' s M l : ℂ)) ((√(s * t' / M) : ℝ) : ℂ) (by
      intro i σ b'
      unfold hopMu
      rw [ite_eq_left ⟨b, hb, rfl⟩])
  unfold gamMu hopV
  rw [Matrix.smul_mul, h, smul_smul, ← Complex.ofReal_pow, Real.sq_sqrt hq.le,
    ← Complex.ofReal_mul]
  have : (M / (s * t') * (s * t' / M) : ℝ) = 1 := by field_simp
  rw [this, Complex.ofReal_one, one_smul]

theorem hopV_mul_gamNu (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) (t' s γ : ℝ)
    (A : Bond d L → ℝ) {b : Bond d L} (hb : IsCut j a b) :
    hopV S t' s M γ (leftEnd j a b) * gamNu C j a M A =
      gamNu C j a M A * hopV S t' s M (γ - cutOrient j a b * A b) (leftEnd j a b) := by
  have h := pairSourceAt_mul_phase (M := M) S s γ (cutOrient j a b * A b / 2) (leftEnd j a b)
    (hopNu j a A : PLetter d L C → ℂ) (fun i σ => by
      unfold hopNu
      change Complex.exp (Complex.I * (((if false = true then 1 else -1) *
        (cutPot j a A (leftEnd j a b) / 2) : ℝ) : ℂ)) = _
      rw [cutPot_leftEnd hL hL4 A hb]
      congr 1
      push_cast
      simp) (fun i σ => by
      unfold hopNu
      change Complex.exp (Complex.I * (((if true = true then 1 else -1) *
        (cutPot j a A (leftEnd j a b) / 2) : ℝ) : ℂ)) = _
      rw [cutPot_leftEnd hL hL4 A hb]
      simp)
  have e : γ - 2 * (cutOrient j a b * A b / 2) = γ - cutOrient j a b * A b := by ring
  rw [e] at h
  unfold gamNu hopV
  rw [Matrix.smul_mul, Matrix.mul_smul, h]

open scoped Classical in
theorem gamNu_mul_hopV_conj (S : CellData C) (hL : Even L) (hL4 : 4 ≤ L) (t' s γ : ℝ)
    (A : Bond d L → ℝ) {b : Bond d L} (hb : IsCut j a b) :
    (hopV S t' s M (γ + cutOrient j a b * A b) (leftEnd j a b))ᴴ * gamNu C j a M A =
      gamNu C j a M A * (hopV S t' s M γ (leftEnd j a b))ᴴ := by
  have h := hopV_mul_gamNu (M := M) S hL hL4 t' s γ (fun b => -A b) hb
  have h1 := congrArg Matrix.conjTranspose h
  have h2 : (gamNu C j a M fun b => -A b)ᴴ = gamNu C j a M A := by
    unfold gamNu
    rw [gam_conjTranspose]
    congr 1
    funext m
    have h3 : ∀ x, cutPot j a (fun b => -A b) x = -cutPot j a A x := by
      intro x
      unfold cutPot
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b' _ => ?_
      split_ifs <;> ring
    unfold hopNu
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, h3]
    congr 1
    push_cast
    ring
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h2] at h1
  rw [h1]
  congr 3
  ring

/-- The operator of the factor of a cut bond. -/
noncomputable def cutCb (S : CellData C) (t' s γ : ℝ) (M : ℕ) (j : Fin d) (a : ZMod L)
    (φ : Bond d L → ℝ) (b : Bond d L) : Op (Event M (PLetter d L C)) :=
  cutC S t' s γ M (cutOrient j a b) (φ b) (leftEnd j a b)

/-- **Equation (RPsource) of the paper.** -/
theorem lift_cut (hW : IsMirrorMap S j a τ W) (hL : Even L) (hL4 : 4 ≤ L) {t' s : ℝ}
    (ht' : 0 < t') (hs : 0 < s) (hM : 0 < M) (γ : ℝ) (A φ : Bond d L → ℝ) (l : List (Bond d L))
    (hl : ∀ b ∈ l, IsCut j a b) (hn : l.Nodup)
    (v u : Finset (Event M (PLetter d L C)) → Op (Mode d L C)) (hu : SepSupp u) :
    act (l.map (srcFactor S t' s γ M A φ)).prod
        ((halvesOf hW hL).lift (hopG j a t' s M A) 1 v u) ∅ =
      pairing W (act (gamNu C j a M A * (l.map (cutCb S t' s γ M j a φ)).prod * gamNu C j a M A)
        (act (gamMu C j a t' s M) v)) (act (gamMu C j a t' s M) u) := by
  induction l using List.reverseRecOn generalizing v u with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, act_one, Matrix.mul_one]
    exact lift_empty_eq hW hL t' s A v u
  | append_singleton l b ih =>
    have hb : IsCut j a b := hl b (by simp)
    have ih' := ih (fun b' hb' => hl b' (by simp [hb'])) (List.nodup_append.1 hn).1
    have hnot : b ∉ l := fun h =>
      (List.nodup_append.1 hn).2.2 b h b (by simp) rfl
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, act_mul,
      lift_srcFactor_cut hW hL hL4 _ t' s γ A φ hb v hu, act_add_right, act_smul_right,
      act_smul_right, act_add_right, act_smul_right]
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [ih' v u hu, ih' _ u hu, ih' v _ (hu.pairSourceAt S s _ _), List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]
    set G := gamNu C j a M A with hG
    set P := (l.map (cutCb S t' s γ M j a φ)).prod with hP
    set X := act (gamMu C j a t' s M) v with hX
    set V := (hopV S t' s M γ (leftEnd j a b) : Op (Event M (PLetter d L C))) with hV
    have hPV : Commute P Vᴴ := by
      refine Commute.list_prod_left _ _ fun Y hY => ?_
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hY
      refine (commute_cutC S t' s γ _ _ fun e => hnot ?_).2
      rw [← leftEnd_inj hL hL4 (hl b' (by simp [hb'])) hb e]
      exact hb'
    have hmove : ∀ (γ' : ℝ) (w : Finset (Event M (PLetter d L C)) → Op (Mode d L C)),
        act (gamMu C j a t' s M) (act (pairSourceAt S s M γ' (leftEnd j a b)) w) =
          act (hopV S t' s M γ' (leftEnd j a b)) (act (gamMu C j a t' s M) w) := by
      intro γ' w
      rw [← act_mul, gamMu_mul_pairSourceAt S ht' hs hM _ hb, act_mul]
    have hVe : ∀ γ' : ℝ, IsEvenOp (hopV S t' s M γ' (leftEnd j a b) :
        Op (Event M (PLetter d L C))) := fun γ' => (isEvenOp_pairSourceAt S s _ _).smul _
    have e1 : act (G * P * G) (act (gamMu C j a t' s M) (act (pairSourceAt S s M
        (γ - cutOrient j a b * A b) (leftEnd j a b)) v)) = act (G * (P * V) * G) X := by
      rw [hmove, ← hX, ← act_mul]
      congr 1
      rw [Matrix.mul_assoc (G * P), hG, ← hopV_mul_gamNu S hL hL4 t' s γ A hb]
      simp only [Matrix.mul_assoc]
      rfl
    have e2 : pairing W (act (G * P * G) X) (act (gamMu C j a t' s M) (act (pairSourceAt S s M
        (γ + cutOrient j a b * A b) (leftEnd j a b)) u)) =
        pairing W (act (G * (P * Vᴴ) * G) X) (act (gamMu C j a t' s M) u) := by
      rw [hmove, pairing_act_right W (hVe _), ← act_mul]
      congr 2
      rw [hPV.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hG,
        gamNu_mul_hopV_conj S hL hL4 t' s γ A hb]
      simp only [Matrix.mul_assoc]
      rfl
    rw [e1, e2, ← pairing_smul_left, ← pairing_smul_left, ← pairing_add_left,
      ← pairing_smul_left, ← pairing_add_left, ← act_smul, ← act_smul, ← act_add, ← act_smul,
      ← act_add]
    congr 2
    unfold cutCb cutC
    rw [← hV]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_sub, Matrix.sub_mul]
    congr 2
    rw [neg_one_smul, sub_eq_add_neg]

theorem isEvenOp_list_prod {E : Type*} [Fintype E] [LinearOrder E] (l : List (Op E))
    (h : ∀ X ∈ l, IsEvenOp X) : IsEvenOp l.prod := by
  induction l with
  | nil => simpa using isEvenOp_one
  | cons X l ih =>
    rw [List.prod_cons]
    exact (h X (by simp)).mul' (ih fun Y hY => h Y (by simp [hY]))

theorem norm_list_prod_le_one {E : Type*} [Fintype E] [LinearOrder E] (l : List (Op E))
    (h : ∀ X ∈ l, ‖X‖ ≤ 1) : ‖l.prod‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons X l ih =>
    rw [List.prod_cons]
    exact (norm_mul_le _ _).trans (mul_le_one₀ (h X (by simp)) (norm_nonneg _)
      (ih fun Y hY => h Y (by simp [hY])))

end Cut

end MeissnerFlux.Win
