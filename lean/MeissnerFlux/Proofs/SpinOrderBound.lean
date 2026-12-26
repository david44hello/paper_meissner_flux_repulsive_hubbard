-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SpinOrderExact
public import MeissnerFlux.Proofs.SpinOrderTorus

/-!
# The infrared bound for a state with nearly minimal energy
-/

@[expose] public section

namespace MeissnerFlux.SpinOrder

open scoped Matrix ComplexOrder

set_option linter.unusedSectionVars false

variable {d L : ℕ} [NeZero d] [NeZero L]

/-- The mean of a polynomial in `γ` over the wave vectors. -/
noncomputable def gamMean (d L : ℕ) [NeZero L] (P : Polynomial ℝ) : ℝ :=
  ((L : ℝ) ^ d)⁻¹ * ∑ k : Torus d L, P.eval (gam k)

/-! ### Columns of the matrices -/

theorem sum_polyMean_mul_polyMean (P Q : Polynomial ℝ) (x y : Torus d L) :
    ∑ v, polyMean d L P v x * polyMean d L Q v y = polyMean d L (P * Q) x y := by
  rw [polyMean_mul, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun v _ => by rw [polyMean_comm P v x]

theorem polyMean_self (P : Polynomial ℝ) (x : Torus d L) : polyMean d L P x x = gamMean d L P :=
  polyMean_diag P x

theorem polyMean_bond (P : Polynomial ℝ) (x : Torus d L) (j : Fin d) :
    polyMean d L P x (x + unitVec j) = gamMean d L (Polynomial.X * P) := by
  rw [polyMean_nbr, gamMean]
  simp

theorem sum_abs_polyMean_col (P : Polynomial ℝ) (x : Torus d L) :
    ∑ v, |polyMean d L P v x| ≤ polyNorm P := by
  refine le_trans (le_of_eq ?_) (sum_abs_polyMean_le P x)
  exact Finset.sum_congr rfl fun v _ => by rw [polyMean_comm]

theorem abs_polyMean_le (P : Polynomial ℝ) (x v : Torus d L) :
    |polyMean d L P v x| ≤ polyNorm P :=
  (Finset.single_le_sum (f := fun v => |polyMean d L P v x|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ v)).trans (sum_abs_polyMean_col P x)

theorem sum_sq_polyMean_le (P : Polynomial ℝ) (x : Torus d L) :
    ∑ v, polyMean d L P v x ^ 2 ≤ polyNorm P ^ 2 := by
  have h : ∀ v, polyMean d L P v x ^ 2 ≤ |polyMean d L P v x| * polyNorm P := by
    intro v
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (abs_polyMean_le P x v) (abs_nonneg _)
  refine (Finset.sum_le_sum fun v _ => h v).trans ?_
  rw [← Finset.sum_mul, sq]
  exact mul_le_mul_of_nonneg_right (sum_abs_polyMean_col P x) (polyNorm_nonneg P)

theorem sum_sq_eq_gamMean (P : Polynomial ℝ) (x : Torus d L) :
    ∑ v, polyMean d L P v x ^ 2 = gamMean d L (P * P) := by
  rw [← polyMean_self (P * P) x, ← sum_polyMean_mul_polyMean]
  exact Finset.sum_congr rfl fun v _ => sq _

theorem sum_mul_eq_gamMean (P : Polynomial ℝ) (x : Torus d L) (j : Fin d) :
    ∑ v, polyMean d L P v x * polyMean d L P v (x + unitVec j) =
      gamMean d L (Polynomial.X * (P * P)) := by
  rw [← polyMean_bond (P * P) x j, ← sum_polyMean_mul_polyMean]

theorem gamMean_sq_le (P : Polynomial ℝ) : gamMean d L (P * P) ≤ polyNorm P ^ 2 := by
  rw [← sum_sq_eq_gamMean P 0]
  exact sum_sq_polyMean_le P 0

/-! ### The factors of the energy -/

/-- The functions that are measured. -/
noncomputable def probe (d L : ℕ) [NeZero L] (P : Polynomial ℝ) (η : ℝ) :
    Torus d L → Torus d L → ℝ := fun v x => η * polyMean d L P v x

section Factors

variable (P : Polynomial ℝ) {η : ℝ} (hη : η ^ 2 * (4 * polyNorm P ^ 2) ≤ 1)

include hη

theorem cos_probe_aux {e : ℝ} (he : e = 1 ∨ e = -1) (x : Torus d L) (j : Fin d) :
    |∏ v, Real.cos (η * polyMean d L P v x + e * (η * polyMean d L P v (x + unitVec j))) -
      (1 - η ^ 2 * (gamMean d L (P * P) + e * gamMean d L (Polynomial.X * (P * P))))| ≤
      16 * polyNorm P ^ 4 * η ^ 4 := by
  have he2 : e ^ 2 = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  have h1 : ∑ v, (η * polyMean d L P v x + e * (η * polyMean d L P v (x + unitVec j))) ^ 2 =
      2 * (η ^ 2 * (gamMean d L (P * P) + e * gamMean d L (Polynomial.X * (P * P)))) := by
    have h2 : ∀ v, (η * polyMean d L P v x + e * (η * polyMean d L P v (x + unitVec j))) ^ 2 =
        η ^ 2 * (polyMean d L P v x ^ 2 + polyMean d L P v (x + unitVec j) ^ 2 +
          2 * e * (polyMean d L P v x * polyMean d L P v (x + unitVec j))) := by
      intro v
      linear_combination η ^ 2 * polyMean d L P v (x + unitVec j) ^ 2 * he2
    rw [Finset.sum_congr rfl fun v _ => h2 v, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, sum_sq_eq_gamMean, sum_sq_eq_gamMean,
      sum_mul_eq_gamMean]
    ring
  have h3 : ∑ v, (η * polyMean d L P v x + e * (η * polyMean d L P v (x + unitVec j))) ^ 2 ≤
      η ^ 2 * (4 * polyNorm P ^ 2) := by
    have h2 : ∀ v, (η * polyMean d L P v x + e * (η * polyMean d L P v (x + unitVec j))) ^ 2 ≤
        η ^ 2 * (2 * polyMean d L P v x ^ 2 + 2 * polyMean d L P v (x + unitVec j) ^ 2) := by
      intro v
      have h4 : 0 ≤ η ^ 2 * (polyMean d L P v x - e * polyMean d L P v (x + unitVec j)) ^ 2 := by
        positivity
      have h5 : η ^ 2 * polyMean d L P v (x + unitVec j) ^ 2 * (e ^ 2 - 1) = 0 := by
        rw [he2]
        ring
      linarith
    refine (Finset.sum_le_sum fun v _ => h2 v).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg η)
    linarith [sum_sq_polyMean_le P x, sum_sq_polyMean_le P (x + unitVec j)]
  have h4 := prod_cos_quadratic Finset.univ
    (fun v => η * polyMean d L P v x + e * (η * polyMean d L P v (x + unitVec j))) (h3.trans hη)
  have h5 : (∑ v, (η * polyMean d L P v x + e * (η * polyMean d L P v (x + unitVec j))) ^ 2) ^ 2 ≤
      16 * polyNorm P ^ 4 * η ^ 4 := by
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) h3 2).trans (le_of_eq ?_)
    ring
  refine le_trans (le_of_eq ?_) (h4.trans h5)
  rw [h1]
  congr 1
  ring

theorem abs_cosP_probe (x : Torus d L) (j : Fin d) :
    |cosP (probe d L P η) x (x + unitVec j) -
      (1 - η ^ 2 * (gamMean d L (P * P) + gamMean d L (Polynomial.X * (P * P))))| ≤
      16 * polyNorm P ^ 4 * η ^ 4 := by
  have h := cos_probe_aux P hη (Or.inl rfl) x j
  simp only [one_mul] at h
  exact h

theorem abs_cosM_probe (x : Torus d L) (j : Fin d) :
    |cosM (probe d L P η) x (x + unitVec j) -
      (1 - η ^ 2 * (gamMean d L (P * P) - gamMean d L (Polynomial.X * (P * P))))| ≤
      16 * polyNorm P ^ 4 * η ^ 4 := by
  have h := cos_probe_aux P hη (Or.inr rfl) x j
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at h
  exact h

theorem abs_cosO_probe (x : Torus d L) :
    |cosO (probe d L P η) x - (1 - η ^ 2 * gamMean d L (P * P) / 2)| ≤
      16 * polyNorm P ^ 4 * η ^ 4 := by
  have h1 : ∑ v, (η * polyMean d L P v x) ^ 2 = η ^ 2 * gamMean d L (P * P) := by
    simp only [mul_pow]
    rw [← Finset.mul_sum, sum_sq_eq_gamMean]
  have h2 : η ^ 2 * gamMean d L (P * P) ≤ η ^ 2 * polyNorm P ^ 2 :=
    mul_le_mul_of_nonneg_left (gamMean_sq_le P) (sq_nonneg η)
  have h3 : 0 ≤ η ^ 2 * polyNorm P ^ 2 := by positivity
  have h4 := prod_cos_quadratic Finset.univ (fun v => η * polyMean d L P v x) (by rw [h1]; linarith)
  rw [h1] at h4
  have h5 : 0 ≤ η ^ 2 * gamMean d L (P * P) := by
    rw [← h1]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine h4.trans ((pow_le_pow_left₀ h5 h2 2).trans ?_)
  have h6 : 0 ≤ polyNorm P ^ 4 * η ^ 4 := by positivity
  linarith [show (η ^ 2 * polyNorm P ^ 2) ^ 2 = polyNorm P ^ 4 * η ^ 4 by ring]

end Factors

theorem mul_le_of_abs {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : a * b ≤ A * B ∧ -(A * B) ≤ a * b := by
  have h : |a * b| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  exact ⟨(abs_le.1 h).2, (abs_le.1 h).1⟩

/-- The energy of a bond up to the fourth order. -/
theorem bondEnergy_le {D : SpinOp d L} (hD : D.PosSemidef) (hD1 : D.trace = 1) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hΔ1 : Δ ≤ 1) (P : Polynomial ℝ) {η : ℝ} (hη : η ^ 2 * (4 * polyNorm P ^ 2) ≤ 1)
    (x : Torus d L) (j : Fin d) :
    bondEnergy D (probe d L P η) Δ x (x + unitVec j) ≤
      -(2 * corrX D x (x + unitVec j)) - Δ * corrZ D x (x + unitVec j) +
        η ^ 2 * (gamMean d L (P * P) * (corrX D x (x + unitVec j) + Δ * corrZ D x (x + unitVec j)) +
          gamMean d L (Polynomial.X * (P * P)) *
            (corrZ D x (x + unitVec j) + Δ * corrX D x (x + unitVec j))) +
        16 * polyNorm P ^ 4 * η ^ 4 := by
  have h1 := abs_le.1 (abs_cosP_probe P hη x j)
  have h2 := abs_le.1 (abs_cosM_probe P hη x j)
  have h3 := abs_corrX_le hD hD1 x (x + unitVec j)
  have h4 := abs_corrZ_le hD hD1 x (x + unitVec j)
  rw [bondEnergy]
  set X := corrX D x (x + unitVec j)
  set Z := corrZ D x (x + unitVec j)
  set p := cosP (probe d L P η) x (x + unitVec j)
  set m := cosM (probe d L P η) x (x + unitVec j)
  set β := gamMean d L (P * P)
  set β' := gamMean d L (Polynomial.X * (P * P))
  set δ := 16 * polyNorm P ^ 4 * η ^ 4
  have hc : |(p + m) / 2 - (1 - η ^ 2 * β)| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
  have hs : |(p - m) / 2 + η ^ 2 * β'| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hc
  have e1 := mul_le_of_abs hc h3
  have e2 := mul_le_of_abs hs h4
  have e3 := mul_le_of_abs hc h4
  have e4 := mul_le_of_abs hs h3
  have e5 : -(Δ * (((p + m) / 2 - (1 - η ^ 2 * β)) * Z + ((p - m) / 2 + η ^ 2 * β') * X)) ≤ δ / 2 := by
    have h5 : -(((p + m) / 2 - (1 - η ^ 2 * β)) * Z + ((p - m) / 2 + η ^ 2 * β') * X) ≤ δ / 2 := by
      linarith [e3.2, e4.2]
    have h6 := mul_le_mul_of_nonneg_left h5 hΔ
    have h7 : Δ * (δ / 2) ≤ 1 * (δ / 2) := mul_le_mul_of_nonneg_right hΔ1 (by linarith)
    linarith
  linarith [e1.2, e2.2]

/-! ### The sources -/

/-- Replacing the sine by its argument. -/
theorem source_le {ι : Type*} [Fintype ι] (θ g : ι → ℝ) {t G c : ℝ} (ht : 0 ≤ t)
    (hθ : ∀ v, |θ v| ≤ t / 2) (hg : ∑ v, |g v| ≤ G) (hc : |c| ≤ 1) :
    (∑ v, Real.sin (2 * θ v) * g v) ^ 2 / 2 - (∑ v, Real.sin (2 * θ v) * g v) * c ≤
      t ^ 2 * G ^ 2 / 2 + t ^ 3 * G - (∑ v, 2 * θ v * g v) * c := by
  have hG : 0 ≤ G := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hg
  have h2 : ∀ v, |2 * θ v| ≤ t := by
    intro v
    rw [abs_mul, abs_two]
    linarith [hθ v]
  have h1 : |∑ v, Real.sin (2 * θ v) * g v| ≤ t * G := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg ht)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (Real.abs_sin_le_abs.trans (h2 v)) (abs_nonneg _)
  have h3 : |∑ v, 2 * θ v * g v - ∑ v, Real.sin (2 * θ v) * g v| ≤ t ^ 3 * G := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h4 : ∀ v, |2 * θ v * g v - Real.sin (2 * θ v) * g v| ≤ t ^ 3 * |g v| := by
      intro v
      rw [← sub_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ((Real.abs_sub_sin_le _).trans ?_) (abs_nonneg _)
      have h5 := pow_le_pow_left₀ (abs_nonneg _) (h2 v) 3
      have h6 : 0 ≤ t ^ 3 := by positivity
      linarith
    refine (Finset.sum_le_sum fun v _ => h4 v).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  have h5 : (∑ v, Real.sin (2 * θ v) * g v) ^ 2 ≤ (t * G) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h6 := (mul_le_of_abs h3 hc).1
  linarith [show (t * G) ^ 2 = t ^ 2 * G ^ 2 by ring]

theorem abs_angle_probe (P : Polynomial ℝ) {η : ℝ} (hη : 0 ≤ η) (s : Torus d L → Bool)
    (v : Torus d L) : |angle (probe d L P η) s v| ≤ η * polyNorm P / 2 := by
  rw [angle]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ x, |probe d L P η v x * spinVal (s x)| = η * |polyMean d L P v x| * (1 / 2) := by
    intro x
    rw [abs_mul, abs_spinVal, probe, abs_mul, abs_of_nonneg hη]
  rw [Finset.sum_congr rfl fun x _ => h x, ← Finset.sum_mul, ← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left (sum_abs_polyMean_le P v) hη
  linarith

/-- The mean of the linear term of the sources on a bond. -/
theorem mean_source (D : SpinOp d L) (P R : Polynomial ℝ) (η τ : ℝ) (x y : Torus d L) :
    ∑ s, probZ (rot D) s * ((∑ v, 2 * angle (probe d L P η) s v *
      (probe d L R (τ * η) v x - probe d L R (τ * η) v y)) * (spinVal (s x) - spinVal (s y))) =
      2 * τ * η ^ 2 * ∑ z, (polyMean d L (P * R) z x - polyMean d L (P * R) z y) *
        (corrX D z x - corrX D z y) := by
  have h1 : ∀ z, polyMean d L (P * R) z x - polyMean d L (P * R) z y =
      ∑ v, polyMean d L P v z * (polyMean d L R v x - polyMean d L R v y) := by
    intro z
    simp only [mul_sub, Finset.sum_sub_distrib, sum_polyMean_mul_polyMean]
  have h2 : ∀ z, corrX D z x - corrX D z y =
      ∑ s, probZ (rot D) s * (spinVal (s z) * (spinVal (s x) - spinVal (s y))) := by
    intro z
    simp only [corrX, corrZ, mul_sub, Finset.sum_sub_distrib]
  simp only [h1, h2, angle, probe]
  have h3 : ∀ s, probZ (rot D) s * ((∑ v, 2 * (∑ z, η * polyMean d L P v z * spinVal (s z)) *
      (τ * η * polyMean d L R v x - τ * η * polyMean d L R v y)) * (spinVal (s x) - spinVal (s y))) =
      ∑ v, ∑ z, 2 * τ * η ^ 2 * (polyMean d L P v z * (polyMean d L R v x - polyMean d L R v y) *
        (probZ (rot D) s * (spinVal (s z) * (spinVal (s x) - spinVal (s y))))) := by
    intro s
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [Finset.sum_congr rfl fun s _ => h3 s, Finset.sum_congr rfl fun s _ => Finset.sum_comm,
    Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]

/-- Summation by parts on the torus. -/
theorem sum_bond_mul (w g : Torus d L → ℝ) :
    ∑ x : Torus d L, ∑ j : Fin d, (w x - w (x + unitVec j)) * (g x - g (x + unitVec j)) =
      2 * d * ∑ x, (w x - ∑ y, nbrMean d L x y * w y) * g x := by
  have hd := natCast_d_ne_zero (d := d)
  have h1 : ∀ j : Fin d, ∑ x : Torus d L, (w x - w (x + unitVec j)) * g (x + unitVec j) =
      ∑ x : Torus d L, (w (x - unitVec j) - w x) * g x := by
    intro j
    rw [← Equiv.sum_comp (Equiv.addRight (unitVec j : Torus d L))
      fun x => (w (x - unitVec j) - w x) * g x]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.coe_addRight, add_sub_cancel_right]
  have h2 : ∀ x : Torus d L, 2 * d * ((w x - ∑ y, nbrMean d L x y * w y) * g x) =
      ∑ j : Fin d, (2 * w x - w (x + unitVec j) - w (x - unitVec j)) * g x := by
    intro x
    rw [sum_nbrMean_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, h1 j, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- The weight of the wave vector `k` in the correlations of `S^x`. -/
noncomputable def corrHat (D : SpinOp d L) (k : Torus d L) : ℝ :=
  ((L : ℝ) ^ d)⁻¹ * (((L : ℝ) ^ d)⁻¹ * ∑ x, ∑ y, phaseCos k (x - y) * corrX D x y)

theorem sum_polyMean_corrX (D : SpinOp d L) (P : Polynomial ℝ) :
    ∑ x, ∑ y, polyMean d L P x y * corrX D x y =
      (L : ℝ) ^ d * ∑ k : Torus d L, P.eval (gam k) * corrHat D k := by
  have hN := (torusCard_pos (d := d) (L := L)).ne'
  rw [sum_polyMean_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [corrHat]
  field_simp

theorem polyMean_one_sub : polyMean d L (1 - Polynomial.X) = 1 - nbrMean d L := by
  rw [polyMean, map_sub, map_one, Polynomial.aeval_X]

theorem sum_bond_corrX (D : SpinOp d L) (Q : Polynomial ℝ) :
    ∑ x : Torus d L, ∑ j : Fin d, ∑ z, (polyMean d L Q z x - polyMean d L Q z (x + unitVec j)) *
      (corrX D z x - corrX D z (x + unitVec j)) =
      2 * d * (L : ℝ) ^ d * ∑ k : Torus d L, ((1 - Polynomial.X) * Q).eval (gam k) * corrHat D k := by
  have h1 : ∀ z x, polyMean d L Q z x - ∑ y, nbrMean d L x y * polyMean d L Q z y =
      polyMean d L ((1 - Polynomial.X) * Q) z x := by
    intro z x
    rw [polyMean_comm ((1 - Polynomial.X) * Q), polyMean_mul, polyMean_one_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply,
      polyMean_comm Q z x]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by rw [polyMean_comm Q z y]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm, mul_assoc,
    ← sum_polyMean_corrX, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [sum_bond_mul (fun x => polyMean d L Q z x) fun x => corrX D z x]
  simp only [h1]

theorem sum_sq_probe_sub (R : Polynomial ℝ) (η : ℝ) (x : Torus d L) (j : Fin d) :
    ∑ v, (probe d L R η v x - probe d L R η v (x + unitVec j)) ^ 2 =
      2 * η ^ 2 * gamMean d L ((1 - Polynomial.X) * (R * R)) := by
  have h2 : ∀ v, (probe d L R η v x - probe d L R η v (x + unitVec j)) ^ 2 =
      η ^ 2 * (polyMean d L R v x ^ 2 + polyMean d L R v (x + unitVec j) ^ 2 -
        2 * (polyMean d L R v x * polyMean d L R v (x + unitVec j))) := by
    intro v
    simp only [probe]
    ring
  have h3 : gamMean d L ((1 - Polynomial.X) * (R * R)) =
      gamMean d L (R * R) - gamMean d L (Polynomial.X * (R * R)) := by
    simp only [gamMean, ← mul_sub, ← Finset.sum_sub_distrib, sub_mul, one_mul, Polynomial.eval_sub]
  rw [Finset.sum_congr rfl fun v _ => h2 v, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, sum_sq_eq_gamMean, sum_sq_eq_gamMean,
    sum_mul_eq_gamMean, h3]
  ring

theorem sum_abs_probe_sub (R : Polynomial ℝ) {η : ℝ} (hη : 0 ≤ η) (x y : Torus d L) :
    ∑ v, |probe d L R η v x - probe d L R η v y| ≤ 2 * η * polyNorm R := by
  have h2 : ∀ v, |probe d L R η v x - probe d L R η v y| ≤
      η * (|polyMean d L R v x| + |polyMean d L R v y|) := by
    intro v
    simp only [probe]
    rw [← mul_sub, abs_mul, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) hη
  refine (Finset.sum_le_sum fun v _ => h2 v).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have := mul_le_mul_of_nonneg_left (add_le_add (sum_abs_polyMean_col R x)
    (sum_abs_polyMean_col R y)) hη
  linarith

/-! ### The main inequality -/

/-- The mean of a function over the bonds. -/
noncomputable def bondMean (G : Torus d L → Torus d L → ℝ) : ℝ :=
  (d * (L : ℝ) ^ d)⁻¹ * ∑ x : Torus d L, ∑ j : Fin d, G x (x + unitVec j)

/-- The mean of a function over the cells. -/
noncomputable def cellMean (g : Torus d L → ℝ) : ℝ := ((L : ℝ) ^ d)⁻¹ * ∑ x : Torus d L, g x

/-- The number `a = ρ + Δ ρ_z + w`. -/
noncomputable def stiffA (D : SpinOp d L) (Δ f : ℝ) : ℝ :=
  bondMean (corrX D) + Δ * bondMean (corrZ D) + f * cellMean (meanZ D) / (2 * d)

/-- The number `a' = ρ_z + Δ ρ`. -/
noncomputable def stiffB (D : SpinOp d L) (Δ : ℝ) : ℝ :=
  bondMean (corrZ D) + Δ * bondMean (corrX D)

/-- The constant of the fourth order. -/
noncomputable def errConst (P R : Polynomial ℝ) : ℝ :=
  32 * polyNorm P ^ 4 + 2 * polyNorm P ^ 2 * polyNorm R ^ 2 + 2 * polyNorm P ^ 3 * polyNorm R

theorem errConst_nonneg (P R : Polynomial ℝ) : 0 ≤ errConst P R := by
  have h1 := polyNorm_nonneg P
  have h2 := polyNorm_nonneg R
  unfold errConst
  positivity

theorem card_torus : ((Finset.univ : Finset (Torus d L)).card : ℝ) = (L : ℝ) ^ d := by
  simp [ZMod.card]

theorem infrared_bound {D : SpinOp d L} (hL : Even L) (hL4 : 4 ≤ L) {Δ f : ℝ} (hΔ : 0 ≤ Δ)
    (hΔ1 : Δ ≤ 1) (hf : |f| ≤ d) (hD : D.PosSemidef) (hD1 : D.trace = 1)
    (hDc : Commute D (stagZ d L)) (P R : Polynomial ℝ) {η τ ε : ℝ} (hη0 : 0 < η)
    (hη : η ^ 2 * (4 * polyNorm P ^ 2) ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (henergy : (D * spinHam d L Δ f).trace.re ≤
      sInf (spectrum ℝ (spinHam d L Δ f)) + ε * (L : ℝ) ^ d) :
    4 * τ * ∑ k : Torus d L, ((1 - Polynomial.X) * (P * R)).eval (gam k) * corrHat D k ≤
      gamMean d L (P * P) * stiffA D Δ f + gamMean d L (Polynomial.X * (P * P)) * stiffB D Δ +
        τ ^ 2 * gamMean d L ((1 - Polynomial.X) * (R * R)) + ε / (d * η ^ 2) +
        errConst P R * η ^ 2 := by
  have hN := torusCard_pos (d := d) (L := L)
  have hd : (0 : ℝ) < d := lt_of_le_of_ne (Nat.cast_nonneg d) (natCast_d_ne_zero (d := d)).symm
  have hcP := polyNorm_nonneg P
  have hcR := polyNorm_nonneg R
  have hmain := measurement_bound hL hL4 hΔ f hD hD1 hDc (probe d L P η) (probe d L R (τ * η))
  have hself := re_trace_spinHam hL (by omega) hDc Δ f
  set N := (L : ℝ) ^ d with hNdef
  set β := gamMean d L (P * P) with hβ
  set β' := gamMean d L (Polynomial.X * (P * P)) with hβ'
  set ω := gamMean d L ((1 - Polynomial.X) * (R * R)) with hω
  set sX := ∑ x : Torus d L, ∑ j : Fin d, corrX D x (x + unitVec j) with hsX
  set sZ := ∑ x : Torus d L, ∑ j : Fin d, corrZ D x (x + unitVec j) with hsZ
  set sM := ∑ x : Torus d L, meanZ D x with hsM
  set S := ∑ k : Torus d L, ((1 - Polynomial.X) * (P * R)).eval (gam k) * corrHat D k with hS
  have hconst : ∀ r : ℝ, ∑ _x : Torus d L, ∑ _j : Fin d, r = d * N * r := by
    intro r
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_torus,
      Finset.card_univ, Fintype.card_fin]
    ring
  -- the energy of the bonds
  have h1 : ∑ x : Torus d L, ∑ j : Fin d, bondEnergy D (probe d L P η) Δ x (x + unitVec j) ≤
      -(2 * sX) - Δ * sZ + η ^ 2 * (β * (sX + Δ * sZ) + β' * (sZ + Δ * sX)) +
        d * N * (16 * polyNorm P ^ 4 * η ^ 4) := by
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ =>
      bondEnergy_le hD hD1 hΔ hΔ1 P hη x j).trans (le_of_eq ?_)
    rw [← hconst]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, hsX, hsZ]
    rfl
  -- the energy of the cells
  have h2 : -(f * ∑ x : Torus d L, cosO (probe d L P η) x * meanZ D x) ≤
      -(f * sM) + f * (η ^ 2 * β / 2) * sM + d * N * (16 * polyNorm P ^ 4 * η ^ 4) := by
    have h3 : ∀ x : Torus d L, -(f * (cosO (probe d L P η) x * meanZ D x)) ≤
        -(f * meanZ D x) + f * (η ^ 2 * β / 2) * meanZ D x +
          d * (16 * polyNorm P ^ 4 * η ^ 4) := by
      intro x
      have h4 := abs_cosO_probe P hη x
      have h5 : |meanZ D x| ≤ 1 := (abs_meanZ_le hD hD1 x).trans (by norm_num)
      have h6 : |(cosO (probe d L P η) x - (1 - η ^ 2 * β / 2)) * meanZ D x| ≤
          16 * polyNorm P ^ 4 * η ^ 4 := by
        rw [abs_mul]
        calc _ ≤ 16 * polyNorm P ^ 4 * η ^ 4 * 1 :=
              mul_le_mul h4 h5 (abs_nonneg _) (by positivity)
          _ = _ := mul_one _
      have h7 := (mul_le_of_abs hf h6).2
      linarith
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine (Finset.sum_le_sum fun x _ => h3 x).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, card_torus]
    ring
  -- the sources
  have h3 : ∑ s, probZ (rot D) s * ∑ x : Torus d L, ∑ j : Fin d,
        ((∑ v, (probe d L R (τ * η) v x - probe d L R (τ * η) v (x + unitVec j)) ^ 2) / 2 +
          (∑ v, Real.sin (2 * angle (probe d L P η) s v) *
            (probe d L R (τ * η) v x - probe d L R (τ * η) v (x + unitVec j))) ^ 2 / 2 -
          (∑ v, Real.sin (2 * angle (probe d L P η) s v) *
            (probe d L R (τ * η) v x - probe d L R (τ * η) v (x + unitVec j))) *
            (spinVal (s x) - spinVal (s (x + unitVec j)))) ≤
      d * N * (τ ^ 2 * η ^ 2 * ω + (2 * polyNorm P ^ 2 * polyNorm R ^ 2 +
        2 * polyNorm P ^ 3 * polyNorm R) * η ^ 4) - 4 * τ * η ^ 2 * (d * N) * S := by
    have hτη : 0 ≤ τ * η := mul_nonneg hτ0 hη0.le
    have h4 : ∀ (s : Torus d L → Bool) (x : Torus d L) (j : Fin d),
        ((∑ v, (probe d L R (τ * η) v x - probe d L R (τ * η) v (x + unitVec j)) ^ 2) / 2 +
          (∑ v, Real.sin (2 * angle (probe d L P η) s v) *
            (probe d L R (τ * η) v x - probe d L R (τ * η) v (x + unitVec j))) ^ 2 / 2 -
          (∑ v, Real.sin (2 * angle (probe d L P η) s v) *
            (probe d L R (τ * η) v x - probe d L R (τ * η) v (x + unitVec j))) *
            (spinVal (s x) - spinVal (s (x + unitVec j)))) ≤
        (τ ^ 2 * η ^ 2 * ω + (2 * polyNorm P ^ 2 * polyNorm R ^ 2 +
          2 * polyNorm P ^ 3 * polyNorm R) * η ^ 4) -
        (∑ v, 2 * angle (probe d L P η) s v *
          (probe d L R (τ * η) v x - probe d L R (τ * η) v (x + unitVec j))) *
          (spinVal (s x) - spinVal (s (x + unitVec j))) := by
      intro s x j
      have hg : ∑ v, |probe d L R (τ * η) v x - probe d L R (τ * η) v (x + unitVec j)| ≤
          2 * η * polyNorm R := by
        refine (sum_abs_probe_sub R hτη x _).trans ?_
        have : τ * η ≤ 1 * η := mul_le_mul_of_nonneg_right hτ1 hη0.le
        exact mul_le_mul_of_nonneg_right (by linarith) hcR
      have hc : |spinVal (s x) - spinVal (s (x + unitVec j))| ≤ 1 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_spinVal, abs_spinVal]
        norm_num
      have h5 := source_le (fun v => angle (probe d L P η) s v)
        (fun v => probe d L R (τ * η) v x - probe d L R (τ * η) v (x + unitVec j))
        (mul_nonneg hη0.le hcP) (abs_angle_probe P hη0.le s) hg hc
      rw [sum_sq_probe_sub]
      linarith
    refine (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => h4 s x j)
      (probZ_nonneg (rot_posSemidef hD) s)).trans (le_of_eq ?_)
    have h5 : ∑ s, probZ (rot D) s * ∑ x : Torus d L, ∑ j : Fin d,
        (∑ v, 2 * angle (probe d L P η) s v *
          (probe d L R (τ * η) v x - probe d L R (τ * η) v (x + unitVec j))) *
          (spinVal (s x) - spinVal (s (x + unitVec j))) = 4 * τ * η ^ 2 * (d * N) * S := by
      have h6 : ∀ s : Torus d L → Bool, probZ (rot D) s * ∑ x : Torus d L, ∑ j : Fin d,
          (∑ v, 2 * angle (probe d L P η) s v *
            (probe d L R (τ * η) v x - probe d L R (τ * η) v (x + unitVec j))) *
            (spinVal (s x) - spinVal (s (x + unitVec j))) =
          ∑ x : Torus d L, ∑ j : Fin d, probZ (rot D) s *
          ((∑ v, 2 * angle (probe d L P η) s v *
            (probe d L R (τ * η) v x - probe d L R (τ * η) v (x + unitVec j))) *
            (spinVal (s x) - spinVal (s (x + unitVec j)))) := by
        intro s
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      rw [Finset.sum_congr rfl fun s _ => h6 s, Finset.sum_comm,
        Finset.sum_congr rfl fun x _ => Finset.sum_comm]
      simp only [mean_source, ← Finset.mul_sum]
      rw [sum_bond_corrX]
      ring
    simp only [Finset.sum_sub_distrib, hconst, mul_sub]
    simp only [Finset.sum_sub_distrib, mul_sub] at h5
    rw [← h5, ← Finset.sum_mul, sum_probZ (by rw [trace_rot, hD1]), one_mul]
  have hdN : 0 < d * N := mul_pos hd hN
  have h4 : η ^ 2 * (4 * τ * S) * (d * N) ≤ η ^ 2 * (β * stiffA D Δ f + β' * stiffB D Δ + τ ^ 2 * ω +
      ε / (d * η ^ 2) + errConst P R * η ^ 2) * (d * N) := by
    have e1 : bondMean (corrX D) * (d * N) = sX := by
      rw [bondMean, ← hNdef, mul_comm, ← mul_assoc, mul_inv_cancel₀ hdN.ne', one_mul]
    have e2 : bondMean (corrZ D) * (d * N) = sZ := by
      rw [bondMean, ← hNdef, mul_comm, ← mul_assoc, mul_inv_cancel₀ hdN.ne', one_mul]
    have e3 : f * cellMean (meanZ D) / (2 * d) * (d * N) = f * sM / 2 := by
      rw [cellMean, ← hNdef, ← hsM]
      field_simp
    have e4 : stiffA D Δ f * (d * N) = sX + Δ * sZ + f * sM / 2 := by
      rw [stiffA, add_mul, add_mul, e1, mul_assoc, e2, e3]
    have e5 : stiffB D Δ * (d * N) = sZ + Δ * sX := by
      rw [stiffB, add_mul, e2, mul_assoc, e1]
    have e6 : η ^ 2 * (ε / (d * η ^ 2)) * (d * N) = ε * N := by
      field_simp
    have e7 : η ^ 2 * (β * stiffA D Δ f + β' * stiffB D Δ + τ ^ 2 * ω +
        ε / (d * η ^ 2) + errConst P R * η ^ 2) * (d * N) =
        η ^ 2 * (β * (stiffA D Δ f * (d * N)) + β' * (stiffB D Δ * (d * N))) +
          η ^ 2 * τ ^ 2 * ω * (d * N) + η ^ 2 * (ε / (d * η ^ 2)) * (d * N) +
          errConst P R * η ^ 4 * (d * N) := by ring
    have e8 : ∑ x : Torus d L, ∑ j : Fin d, (-(2 * corrX D x (x + unitVec j)) -
        Δ * corrZ D x (x + unitVec j)) = -(2 * sX) - Δ * sZ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, hsX, hsZ]
    rw [e8] at hself
    rw [e7, e4, e5, e6, errConst]
    linarith
  have h5 := le_of_mul_le_mul_right h4 hdN
  exact le_of_mul_le_mul_left h5 (by positivity)

end MeissnerFlux.SpinOrder
