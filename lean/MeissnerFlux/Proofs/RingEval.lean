-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.RingTransfer
public import MeissnerFlux.Proofs.RingPair

/-!
# The Hamiltonian, the number of electrons and the pair operator of a cell with one ring

They are the images of the matrices of the computable model.
-/

@[expose] public section

namespace MeissnerFlux.RingModel

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Sums over the sites of the ring -/

/-- The site with the number `r`. -/
def site (r : Fin 4) : HSite 1 := (r, (0 : Fin 1))

theorem sum_site {M : Type*} [AddCommMonoid M] (g : HSite 1 → M) :
    ∑ i, g i = g (site 0) + g (site 1) + g (site 2) + g (site 3) := by
  rw [Fintype.sum_prod_type]
  refine (Fin.sum_univ_four fun r : Fin 4 => ∑ a : Fin 1, g (r, a)).trans ?_
  simp only [Fin.sum_univ_one]
  rfl

theorem sum_rmode {M : Type*} [AddCommMonoid M] (g : RMode → M) : ∑ m, g m = ∑ k, g (mode k) :=
  (Fintype.sum_equiv codeEquiv.symm (fun k => g (mode k)) g fun _ => rfl).symm

/-! ### The model side -/

theorem number_mulVec (m : Fin 8) (x : Conf → ℝ) (s : Conf) :
    (((annM m)ᵀ * annM m) *ᵥ x) s = if occ m s then x s else 0 := by
  have hsq : ((sg m s : ℤ) : ℝ) * ((sg m s : ℤ) : ℝ) = 1 := mod_cast sg_mul_self m s
  rw [← Matrix.mulVec_mulVec, annM_mulVec, annM_transpose_mulVec, up, lo, occ_tog_self, sg_tog_self,
    tog_tog]
  cases occ m s <;> simp [← mul_assoc, hsq]

theorem num_eq : ∀ s, num s = ∑ k, if occ k s then 1 else 0 := by decide +kernel

/-- The mode with spin up at the site `r`. -/
def upNo (r : Fin 4) : Fin 8 := ⟨r.val, r.isLt.trans (by norm_num)⟩

/-- The mode with spin down at the site `r`. -/
def downNo (r : Fin 4) : Fin 8 := ⟨r.val + 4, Nat.add_lt_add_right r.isLt 4⟩

theorem docc_eq : ∀ s, docc s = ∑ r, if occ (upNo r) s && occ (downNo r) s then 1 else 0 := by
  decide +kernel

/-- The number operator is the sum of the numbers of all modes. -/
theorem numM_eq : numM = ∑ k, (annM k)ᵀ * annM k := by
  refine ext_mulVec fun x s => ?_
  rw [numM_mulVec, num_eq, Matrix.sum_mulVec, Finset.sum_apply]
  simp only [number_mulVec]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- The product of the numbers of electrons with spin up and with spin down at the site `r`. -/
def both (r : Fin 4) : Matrix Conf Conf ℝ :=
  (annM (upNo r))ᵀ * annM (upNo r) * ((annM (downNo r))ᵀ * annM (downNo r))

theorem both_mulVec (r : Fin 4) (x : Conf → ℝ) (s : Conf) :
    (both r *ᵥ x) s = if occ (upNo r) s && occ (downNo r) s then x s else 0 := by
  rw [both, ← Matrix.mulVec_mulVec, number_mulVec, number_mulVec]
  cases occ (upNo r) s <;> cases occ (downNo r) s <;> simp

theorem docc_diag : Matrix.diagonal (fun s => ((2 * docc s : ℕ) : ℝ)) =
    (2 : ℝ) • ∑ r, both r := by
  refine ext_mulVec fun x s => ?_
  rw [Matrix.mulVec_diagonal, docc_eq, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply,
    Finset.sum_apply]
  simp only [both_mulVec]
  push_cast
  rw [smul_eq_mul, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

/-! ### The cell side -/

/-- The value of a polynomial of a cell with one ring as an additive map. -/
noncomputable def evalHom : CellPoly (HSite 1) →+ CellOp (HSite 1) :=
  AddMonoidHom.mk' (fun q => q.eval singleCell) fun P Q => cellPoly_eval_add P Q singleCell

theorem evalHom_word (r : ℝ) (w : List (Letter (HSite 1))) :
    evalHom (word r w) = r • (w.map singleCell).prod := by
  change (word r w).eval singleCell = _
  exact Finsupp.sum_single_index (zero_smul ℝ _)

variable {V : Matrix Conf (Finset RMode) ℝ} (hV : V * Vᵀ = 1) (hV' : Vᵀ * V = 1)

theorem site_next : ((((site 0).1 + 1, (site 0).2) : HSite 1) = site 1 ∧
    (((site 1).1 + 1, (site 1).2) : HSite 1) = site 2) ∧
    (((site 2).1 + 1, (site 2).2) : HSite 1) = site 3 ∧
    (((site 3).1 + 1, (site 3).2) : HSite 1) = site 0 := ⟨⟨rfl, rfl⟩, rfl, rfl⟩

theorem cell_up (r : Fin 4) : (⟨0, site r, Spin.up⟩ : RMode) = mode (upNo r) := by
  fin_cases r <;> rfl

theorem cell_down (r : Fin 4) : (⟨0, site r, Spin.down⟩ : RMode) = mode (downNo r) := by
  fin_cases r <;> rfl

theorem upNo_val : (upNo 0 = 0 ∧ upNo 1 = 1) ∧ upNo 2 = 2 ∧ upNo 3 = 3 := by decide

theorem downNo_val : (downNo 0 = 4 ∧ downNo 1 = 5) ∧ downNo 2 = 6 ∧ downNo 3 = 7 := by decide

theorem theta_ann' (hann : ∀ m, cpx V * ann m = cpx (annM (code m)) * cpx V) (k : Fin 8) :
    ann (mode k) = theta hV hV' (annM k) := by
  rw [← theta_ann hV hV' hann, code_mode]

theorem theta_cre' (hann : ∀ m, cpx V * ann m = cpx (annM (code m)) * cpx V) (k : Fin 8) :
    cre (mode k) = theta hV hV' (annM k)ᵀ := by
  rw [← theta_cre hV hV' hann, code_mode]

/-- The number of electrons. -/
theorem cellNum_eq (hann : ∀ m, cpx V * ann m = cpx (annM (code m)) * cpx V) :
    cellNum (HSite 1) = theta hV hV' numM := by
  rw [cellNum, sum_rmode, numM_eq, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [theta_ann' hV hV' hann, theta_cre' hV hV' hann, map_mul]

/-- The Hamiltonian of the cell. -/
theorem cellMatrix_eq (hann : ∀ m, cpx V * ann m = cpx (annM (code m)) * cpx V) (ν : ℝ) :
    cellMatrix (hubbard 1 0 2 ν) =
      theta hV hV' (hamM - (1 + ν) • numM + (2 + 4 * ν) • (1 : Matrix Conf Conf ℝ)) := by
  have hleft : cellMatrix (hubbard 1 0 2 ν) = evalHom (hubbardPoly 1 0 2 ν) := rfl
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := site_next
  obtain ⟨⟨u0, u1⟩, u2, u3⟩ := upNo_val
  obtain ⟨⟨d0, d1⟩, d2, d3⟩ := downNo_val
  rw [hleft, hubbardPoly, map_sum, sum_site, hamM, docc_diag, numM_eq, Fin.sum_univ_eight,
    Fin.sum_univ_four]
  simp only [map_add, map_sub, hopPoly, repulsionPoly, densityPoly, spin_sum, evalHom_word,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, singleCell, ite_true, h0, h1, h2, h3,
    Bool.false_eq_true, ite_false, cell_up, cell_down, u0, u1, u2, u3, d0, d1, d2, d3,
    theta_ann' hV hV' hann, theta_cre' hV hV' hann, neg_zero, zero_smul, add_zero, mul_one,
    map_smul, both, map_mul, map_one, hops, List.sum_cons, List.sum_nil, mul_assoc]
  module

/-! ### The pair operator -/

/-- The sign of a pair of the type `d`. -/
def pairSign (r t : Fin 4) : ℤ :=
  (-1) ^ r.val * ((if t = r + 1 then 1 else 0) - if t = r - 1 then 1 else 0)

theorem pairSign_val :
    (pairSign 0 0 = 0 ∧ pairSign 0 1 = 1 ∧ pairSign 0 2 = 0 ∧ pairSign 0 3 = -1) ∧
    (pairSign 1 0 = 1 ∧ pairSign 1 1 = 0 ∧ pairSign 1 2 = -1 ∧ pairSign 1 3 = 0) ∧
    (pairSign 2 0 = 0 ∧ pairSign 2 1 = -1 ∧ pairSign 2 2 = 0 ∧ pairSign 2 3 = 1) ∧
    (pairSign 3 0 = -1 ∧ pairSign 3 1 = 0 ∧ pairSign 3 2 = 1 ∧ pairSign 3 3 = 0) := by decide

theorem hubbardPair_site (r t : Fin 4) :
    hubbardPair (site r) (site t) = 1 / 2 * (pairSign r t : ℝ) := by
  have hval : hubbardPair (site r) (site t) =
      1 / 2 * (-1) ^ r.val * ((if t = r + 1 then 1 else 0) - if t = r - 1 then 1 else 0) := by
    unfold hubbardPair
    rw [ite_eq_left ⟨Subsingleton.elim (α := Fin 1) _ _, Subsingleton.elim (α := Fin 1) _ _⟩]
    rfl
  rw [hval, pairSign]
  push_cast
  ring

/-- The pair operator of the cell. -/
theorem cellPair_eq (hann : ∀ m, cpx V * ann m = cpx (annM (code m)) * cpx V) (ν : ℝ) :
    cellPair (hubbard 1 0 2 ν) = theta hV hV' ((1 / 2 : ℝ) • pairM) := by
  have hf : (hubbard 1 0 2 ν).f = hubbardPair := rfl
  obtain ⟨⟨u0, u1⟩, u2, u3⟩ := upNo_val
  obtain ⟨⟨d0, d1⟩, d2, d3⟩ := downNo_val
  have hval : ∀ r t : Fin 4, ((hubbardPair (site r) (site t) : ℝ) : ℂ) • (ann (⟨0, site r, Spin.up⟩ :
      RMode) * ann (⟨0, site t, Spin.down⟩ : RMode)) = (1 / 2 * (pairSign r t : ℝ)) •
        (theta hV hV' (annM (upNo r)) * theta hV hV' (annM (downNo t))) := by
    intro r t
    rw [cell_up, cell_down, theta_ann' hV hV' hann, theta_ann' hV hV' hann, real_smul_op,
      hubbardPair_site]
  obtain ⟨⟨p00, p01, p02, p03⟩, ⟨p10, p11, p12, p13⟩, ⟨p20, p21, p22, p23⟩, ⟨p30, p31, p32, p33⟩⟩ := pairSign_val
  rw [cellPair, hf]
  simp only [sum_site, hval]
  simp only [u0, u1, u2, u3, d0, d1, d2, d3,
    p00, p01, p02, p03, p10, p11, p12, p13, p20, p21, p22, p23, p30, p31, p32, p33, pairM, pairs, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, map_add, map_smul, map_mul, map_zero]
  push_cast
  module

end MeissnerFlux.RingModel
