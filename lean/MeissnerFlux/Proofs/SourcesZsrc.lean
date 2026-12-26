-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.SourcesWindow

/-!
# The partition function with sources in terms of the abstract window
-/

@[expose] public section

namespace MeissnerFlux.Src

open scoped Matrix Matrix.Norms.L2Operator

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C]
variable {H : Op (Mode d L C)} {s : ℝ} {M : ℕ} {K : ℝ}

/-- The phases of the two parts of a pair field. -/
noncomputable def ph (γ : ℝ) : Bool → ℂ
  | false => Complex.exp (Complex.I * γ)
  | true => Complex.exp (-(Complex.I * γ))

/-- The coefficients of the source of the bond `b`, multiplied by `y b / B`. -/
noncomputable def srcCoef (S : CellData C) (t' s γ : ℝ) (A y : Bond d L → ℝ) (b : Bond d L) :
    Torus d L → Bool → ℂ := fun x σ => ((y b / srcB S t' s : ℝ) : ℂ) *
  ((if x = b.1 then ph (γ - A b) σ else 0) - if x = bondEnd b then ph (γ + A b) σ else 0)

/-- The factor of a bond without the cosine, with rescaled letters. -/
noncomputable def facOp (S : CellData C) (t' s γ K : ℝ) (M : ℕ) (A y : Bond d L → ℝ)
    (b : Bond d L) : Op (Event M (PLetter d L C)) :=
  1 + ((y b / srcB S t' s : ℝ) : ℂ) • ((K : ℂ) ^ 2) •
    (pairSourceAt S s M (γ - A b) b.1 - pairSourceAt S s M (γ + A b) (bondEnd b))

omit [NeZero d] in
theorem scl_pairSource (hK : K ≠ 0) (S : CellData C) (s : ℝ) (x : Torus d L) (b : Bool) :
    scl K (pairSource S s M x b) = ((K : ℂ) ^ 2) • pairSource S s M x b := by
  rw [pairSource_eq, scl_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [scl_smul, scl_pair hK, smul_comm]

theorem scl_srcFactor (hK : K ≠ 0) (S : CellData C) (t' s γ : ℝ) (A y : Bond d L → ℝ)
    (b : Bond d L) : scl K (srcFactor S t' s γ M A (fun b => Real.arctan (y b)) b) =
      (Real.cos (Real.arctan (y b)) : ℂ) • facOp S t' s γ K M A y b := by
  have hsin : Real.sin (Real.arctan (y b)) = Real.cos (Real.arctan (y b)) * y b := by
    rw [mul_comm]
    conv_rhs => rw [← Real.tan_arctan (y b), Real.arctan_tan
      (Real.neg_pi_div_two_lt_arctan (y b)) (Real.arctan_lt_pi_div_two (y b))]
    rw [Real.tan_mul_cos (Real.cos_arctan_pos (y b)).ne']
  have h1 : ∀ (g : ℝ) (x : Torus d L), scl K (pairSourceAt S s M g x) =
      ((K : ℂ) ^ 2) • pairSourceAt S s M g x := by
    intro g x
    unfold pairSourceAt
    rw [scl_add, scl_smul, scl_smul, scl_pairSource hK, scl_pairSource hK, smul_add, smul_comm,
      smul_comm (Complex.exp (-(Complex.I * g)))]
  have h2 : ∀ X Y : Op (Event M (PLetter d L C)), scl K (X - Y) = scl K X - scl K Y := by
    intro X Y
    have h3 : X - Y = X + (-1 : ℂ) • Y := by
      rw [neg_one_smul]
      abel
    rw [h3, scl_add, scl_smul, neg_one_smul]
    abel
  unfold srcFactor facOp
  rw [scl_add, scl_smul, scl_smul, scl_one hK, h2, h1, h1, ← smul_sub, smul_add]
  congr 1
  simp only [smul_smul]
  rw [hsin]
  congr 1
  push_cast
  ring

theorem toSym_facOp (S : CellData C) (hM : 0 < M) (hB : LetterBounds H s M K) (t' γ : ℝ)
    (A y : Bond d L → ℝ) (b : Bond d L) :
    toSym (facOp S t' s γ K M A y b) = 1 + (winAlg S hM hB).lin (srcCoef S t' s γ A y b) := by
  have hone : toSym (1 : Op (Event M (PLetter d L C))) = 1 := rfl
  have hlin : (winAlg S hM hB).lin (srcCoef S t' s γ A y b) =
      toSym (∑ x, ∑ σ, srcCoef S t' s γ A y b x σ • ((K : ℂ) ^ 2) • pairSource S s M x σ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_smul]
    rfl
  unfold facOp
  rw [map_add, hone, hlin]
  congr 2
  simp only [Fintype.sum_bool, srcCoef, mul_sub, mul_ite, mul_zero, sub_smul, ite_smul, zero_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold pairSourceAt ph
  simp only [smul_sub, smul_add, mul_smul, smul_comm ((K : ℂ) ^ 2)]
  abel

/-- **The partition function with sources.** -/
theorem Zsrc_eq (S : CellData C) (hM : 0 < M) (t' h γ : ℝ) (n : ℕ) (A y : Bond d L → ℝ)
    (hB : LetterBounds (hamGen S t' h A) s M K) :
    Zsrc S t' h s γ n M A (fun _ b => Real.arctan (y b)) =
      ((∏ b, Real.cos (Real.arctan (y b)) : ℝ) : ℂ) ^ n *
        ((halfW (hamGen S t' h A) s * (winAlg S hM hB).W
          (((Finset.univ : Finset (Bond d L)).toList.map fun b =>
            1 + (winAlg S hM hB).lin (srcCoef S t' s γ A y b)).prod) *
          halfW (hamGen S t' h A) s) ^ n).trace := by
  have hK : K ≠ 0 := (zero_lt_one.trans_le hB.one_le).ne'
  have hwin : windowOp (halfSlice (hamGen S t' h A) s M) 1 letterOp M
      (srcProd S t' s γ M A fun b => Real.arctan (y b)) =
      ((∏ b, Real.cos (Real.arctan (y b)) : ℝ) : ℂ) • (halfW (hamGen S t' h A) s *
        (winAlg S hM hB).W (((Finset.univ : Finset (Bond d L)).toList.map fun b =>
            1 + (winAlg S hM hB).lin (srcCoef S t' s γ A y b)).prod) *
          halfW (hamGen S t' h A) s) := by
    rw [windowOp_eq _ _ hM, win_scale hK]
    have h1 : scl K (srcProd S t' s γ M A fun b => Real.arctan (y b)) =
        ((∏ b, Real.cos (Real.arctan (y b)) : ℝ) : ℂ) •
          ((Finset.univ : Finset (Bond d L)).toList.map (facOp S t' s γ K M A y)).prod := by
      unfold srcProd
      rw [scl_list_prod hK]
      simp only [scl_srcFactor hK]
      rw [list_smul_prod, Finset.prod_map_toList]
      push_cast
      rfl
    have h2 : ((Finset.univ : Finset (Bond d L)).toList.map fun b =>
        1 + (winAlg S hM hB).lin (srcCoef S t' s γ A y b)).prod =
        toSym ((Finset.univ : Finset (Bond d L)).toList.map (facOp S t' s γ K M A y)).prod := by
      rw [map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun b _ => ?_
      exact (toSym_facOp S hM hB t' γ A y b).symm
    rw [h1, h2, win_smul, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  unfold Zsrc
  simp only [hwin]
  rw [List.ofFn_const, List.prod_replicate, smul_pow, Matrix.trace_smul, smul_eq_mul]

/-! ### Reflection of the time -/

/-- The adjoint letter. -/
def barL : Equiv.Perm (PLetter d L C) where
  toFun l := toLex ((ofLex l).1, !(ofLex l).2)
  invFun l := toLex ((ofLex l).1, !(ofLex l).2)
  left_inv l := by simp
  right_inv l := by simp

omit [NeZero d] in
theorem letterOp_conjTranspose (l : PLetter d L C) : (letterOp l)ᴴ = letterOp (barL l) := by
  obtain ⟨m, b⟩ := l
  cases b
  · rfl
  · exact Matrix.conjTranspose_conjTranspose _

omit [NeZero d] in
theorem star_letE (hH : H.IsHermitian) (s : ℝ) (e : Event M (PLetter d L C)) :
    (letE H s e)ᴴ = letE H s (revE barL e) := by
  unfold letE
  rw [evo_conjTranspose hH, letterOp_conjTranspose, slice_revE, tm_rev]
  rfl

omit [NeZero d] in
theorem star_nrm (hH : H.IsHermitian) (s K : ℝ) (e : Event M (PLetter d L C)) :
    star (nrm H s K e) = nrm H s K (revE barL e) := by
  unfold nrm
  rw [star_smul, ← star_letE hH]
  congr 1
  simp

omit [NeZero d] in
theorem good_pairSource (S : CellData C) (s : ℝ) (x : Torus d L) (b : Bool) :
    Good barL (pairSource S s M x b) (pairSource S s M x !b) := by
  have h1 : pairSource S s M x (!b) = ∑ p, starRingEnd ℂ (zz S s M x b p) •
      (-(ann (revE barL (ev1 x b p)) * ann (revE barL (ev2 x b p)))) := by
    rw [pairSource_eq]
    refine (Fintype.sum_equiv (Equiv.prodCongr Fin.revPerm
      (Equiv.prodCongr Fin.revPerm (Equiv.refl (C × C)))) _ _ fun p => ?_).symm
    have e1 : ev1 x (!b) (Equiv.prodCongr Fin.revPerm
        (Equiv.prodCongr Fin.revPerm (Equiv.refl (C × C))) p) =
          revE (M := M) barL (ev1 x b p) := rfl
    have e2 : ev2 x (!b) (Equiv.prodCongr Fin.revPerm
        (Equiv.prodCongr Fin.revPerm (Equiv.refl (C × C))) p) =
          revE (M := M) barL (ev2 x b p) := rfl
    have e3 : zz S s M x (!b) (Equiv.prodCongr Fin.revPerm
        (Equiv.prodCongr Fin.revPerm (Equiv.refl (C × C))) p) = -starRingEnd ℂ (zz S s M x b p) := by
      unfold zz
      rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← neg_mul, ← Complex.ofReal_neg]
      congr 2
      cases b <;> simp
    rw [e1, e2, e3, smul_neg, neg_smul]
  rw [h1, pairSource_eq]
  exact Good.sum _ _ fun p _ => (Good.pair barL _ _).smul barL _

omit [NeZero d] in
theorem good_pairSourceAt (S : CellData C) (s γ : ℝ) (x : Torus d L) :
    Good barL (pairSourceAt S s M γ x) (pairSourceAt S s M γ x) := by
  have h := ((good_pairSource S s x false).smul barL (Complex.exp (Complex.I * γ))).add barL
    ((good_pairSource (M := M) S s x true).smul barL (Complex.exp (-(Complex.I * γ))))
  have h2 : pairSourceAt S s M γ x = starRingEnd ℂ (Complex.exp (Complex.I * γ)) •
      pairSource S s M x (!false) +
        starRingEnd ℂ (Complex.exp (-(Complex.I * γ))) • pairSource S s M x (!true) := by
    rw [conj_exp_I, conj_exp_neg_I]
    unfold pairSourceAt
    rw [add_comm]
    rfl
  unfold pairSourceAt at h ⊢
  unfold pairSourceAt at h2
  rw [← h2] at h
  exact h

theorem good_facOp (S : CellData C) (t' s γ K : ℝ) (A y : Bond d L → ℝ) (b : Bond d L) :
    Good barL (facOp S t' s γ K M A y b) (facOp S t' s γ K M A y b) := by
  have h1 := ((good_pairSourceAt (M := M) S s (γ - A b) b.1).add barL
    ((good_pairSourceAt S s (γ + A b) (bondEnd b)).smul barL (-1)))
  have h2 := (Good.one barL).add barL ((h1.smul barL ((K : ℂ) ^ 2)).smul barL
    ((y b / srcB S t' s : ℝ) : ℂ))
  have e1 : starRingEnd ℂ ((K : ℂ) ^ 2) = (K : ℂ) ^ 2 := by simp
  have e2 : starRingEnd ℂ (-1 : ℂ) = -1 := by simp
  rw [e1, e2, Complex.conj_ofReal, neg_one_smul, ← sub_eq_add_neg] at h2
  exact h2

/-- The window with all sources is Hermitian. -/
theorem isHermitian_W_prod (S : CellData C) (hH : H.IsHermitian) (hM : 0 < M)
    (hB : LetterBounds H s M K) (t' γ : ℝ) (A y : Bond d L → ℝ) :
    ((winAlg S hM hB).W (((Finset.univ : Finset (Bond d L)).toList.map fun b =>
      1 + (winAlg S hM hB).lin (srcCoef S t' s γ A y b)).prod)).IsHermitian := by
  have h2 : ((Finset.univ : Finset (Bond d L)).toList.map fun b =>
      1 + (winAlg S hM hB).lin (srcCoef S t' s γ A y b)).prod =
      toSym ((Finset.univ : Finset (Bond d L)).toList.map (facOp S t' s γ K M A y)).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    exact (toSym_facOp S hM hB t' γ A y b).symm
  rw [h2]
  exact star_win (star_nrm hH s K) (Good.list_prod barL _ fun b _ => good_facOp S t' s γ K A y b)

/-- The two parts of a pair field are adjoint to each other. -/
theorem W_Q_conjTranspose (S : CellData C) (hH : H.IsHermitian) (hM : 0 < M)
    (hB : LetterBounds H s M K) (x : Torus d L) (b : Bool) :
    ((winAlg S hM hB).W ((winAlg S hM hB).Q x b))ᴴ =
      (winAlg S hM hB).W ((winAlg S hM hB).Q x !b) := by
  have h := (good_pairSource (M := M) S s x b).smul barL ((K : ℂ) ^ 2)
  have e1 : starRingEnd ℂ ((K : ℂ) ^ 2) = (K : ℂ) ^ 2 := by simp
  rw [e1] at h
  exact star_win (star_nrm hH s K) h

theorem W_Q_eq (S : CellData C) (hM : 0 < M) (hB : LetterBounds H s M K) (x : Torus d L)
    (b : Bool) : (winAlg S hM hB).W ((winAlg S hM hB).Q x b) =
      ∑ p, zz S s M x b p • ordPair (letE H s) (ev1 x b p) (ev2 x b p) := by
  have hK : K ≠ 0 := (zero_lt_one.trans_le hB.one_le).ne'
  have hK' : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hK
  change win (nrm H s K) (((K : ℂ) ^ 2) • pairSource S s M x b) = _
  rw [win_smul, pairSource_eq]
  change ((K : ℂ) ^ 2) • winL (nrm H s K) _ = _
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, smul_comm]
  congr 1
  change ((K : ℂ) ^ 2) • win (nrm H s K) (ann (ev1 x b p) * ann (ev2 x b p)) = _
  rw [win_pair (norm_nrm_le hB)]
  unfold ordPair nrm
  have h1 : ∀ X Y : Op (Mode d L C), ((K : ℂ) ^ 2) • ((K : ℂ)⁻¹ • X * (K : ℂ)⁻¹ • Y) = X * Y := by
    intro X Y
    rw [smul_mul_smul_comm, smul_smul]
    have : (K : ℂ) ^ 2 * ((K : ℂ)⁻¹ * (K : ℂ)⁻¹) = 1 := by field_simp
    rw [this, one_smul]
  split_ifs
  · exact h1 _ _
  · rw [smul_neg, h1]
  · rw [smul_zero]

end MeissnerFlux.Src
