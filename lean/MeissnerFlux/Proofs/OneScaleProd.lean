-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MeissnerFlux.Proofs.CellMap
public import MeissnerFlux.Proofs.Spin

/-!
# Products of operators, one for each cell

`cellProd f` is the product of the operators `f x` over all cells. If operators of different cells
commute, it behaves like a tensor product.
-/

@[expose] public section

namespace MeissnerFlux.OneScale

open scoped Matrix

variable {α : Type*} [Fintype α] {R : Type*} [Ring R]

/-- The product of `f x` over all `x`, in the order of `Finset.toList`. -/
noncomputable def cellProd (f : α → R) : R := ((Finset.univ : Finset α).toList.map f).prod

/-- The operators at different points commute. -/
def CommFam (f g : α → R) : Prop := ∀ x y, x ≠ y → Commute (f x) (g y)

private lemma list_prod_mul (f g : α → R) (h : CommFam f g) (l : List α) (hl : l.Nodup) :
    (l.map f).prod * (l.map g).prod = (l.map fun x => f x * g x).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hal, hl⟩ := List.nodup_cons.1 hl
    have hc : Commute (l.map f).prod (g a) := by
      refine Commute.list_prod_left _ _ fun Y hY => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hY
      exact h y a fun hya => hal (hya ▸ hy)
    simp only [List.map_cons, List.prod_cons]
    rw [← ih hl, mul_assoc, ← mul_assoc _ (g a), hc.eq]
    simp only [mul_assoc]

theorem cellProd_mul {f g : α → R} (h : CommFam f g) :
    cellProd f * cellProd g = cellProd fun x => f x * g x :=
  list_prod_mul f g h _ (Finset.nodup_toList _)

theorem cellProd_one : cellProd (fun _ : α => (1 : R)) = 1 := by
  unfold cellProd
  exact List.prod_eq_one fun Y hY => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hY
    rfl

private lemma list_prod_star [StarRing R] (f : α → R) (h : CommFam f f) (l : List α)
    (hl : l.Nodup) : star (l.map f).prod = (l.map fun x => star (f x)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hal, hl⟩ := List.nodup_cons.1 hl
    have hc : Commute (l.map f).prod (f a) := by
      refine Commute.list_prod_left _ _ fun Y hY => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hY
      exact h y a fun hya => hal (hya ▸ hy)
    simp only [List.map_cons, List.prod_cons]
    rw [← hc.eq, star_mul, ih hl]

theorem cellProd_star [StarRing R] {f : α → R} (h : CommFam f f) :
    star (cellProd f) = cellProd fun x => star (f x) :=
  list_prod_star f h _ (Finset.nodup_toList _)

private lemma list_prod_single [DecidableEq α] (x : α) (A : R) (l : List α) (hl : l.Nodup) :
    (l.map fun z => if z = x then A else 1).prod = if x ∈ l then A else 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hal, hl⟩ := List.nodup_cons.1 hl
    rw [List.map_cons, List.prod_cons, ih hl]
    by_cases hax : a = x
    · subst hax
      simp [hal]
    · simp [hax, Ne.symm hax]

theorem cellProd_single [DecidableEq α] (x : α) (A : R) :
    cellProd (fun z => if z = x then A else 1) = A := by
  unfold cellProd
  rw [list_prod_single x A _ (Finset.nodup_toList _)]
  simp

theorem cellProd_pair [DecidableEq α] {x y : α} (hxy : x ≠ y) {A B : R} (h : Commute A B) :
    cellProd (fun z => if z = x then A else if z = y then B else 1) = A * B := by
  have h1 : CommFam (fun z => if z = x then A else 1) (fun z => if z = y then B else 1) := by
    intro z w _
    dsimp only
    split_ifs
    · exact h
    · exact Commute.one_right _
    · exact Commute.one_left _
    · exact Commute.one_left _
  rw [← cellProd_single x A, ← cellProd_single y B, cellProd_mul h1]
  congr 1
  funext z
  by_cases hzx : z = x
  · subst hzx
    simp [hxy, cellProd_single]
  · simp [hzx, cellProd_single]

/-- A product of eigenvectors of a commutator. -/
theorem cellProd_deriv {A : Type*} [CommRing A] [Algebra A R] (T : R) (f : α → R) (z : α → A)
    (h : ∀ x, T * f x = f x * T + z x • f x) :
    T * cellProd f = cellProd f * T + (∑ x, z x) • cellProd f := by
  have key : ∀ l : List α, T * (l.map f).prod =
      (l.map f).prod * T + (l.map z).sum • (l.map f).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [← mul_assoc, h a, add_mul, mul_assoc, ih, mul_add, add_smul, smul_mul_assoc,
        mul_smul_comm, mul_assoc]
      abel
  have := key (Finset.univ : Finset α).toList
  rwa [Finset.sum_map_toList] at this

/-- The product of sums is the sum of the products. -/
theorem cellProd_sum {ι : Type*} [Fintype ι] [DecidableEq α] (g : α → ι → R) :
    cellProd (fun x => ∑ i, g x i) = ∑ s : α → ι, cellProd fun x => g x (s x) := by
  classical
  have hnd := Finset.nodup_toList (Finset.univ : Finset α)
  let e : Fin (Finset.univ : Finset α).toList.length ≃ α :=
    List.Nodup.getEquivOfForallMemList _ hnd fun x => by simp
  have hprod : ∀ f : α → R, cellProd f =
      ((MultilinearMap.mkPiAlgebraFin ℤ (Finset.univ : Finset α).toList.length R).domDomCongr e) f := by
    intro f
    rw [MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply]
    unfold cellProd
    congr 1
    refine List.ext_getElem (by simp) fun k h1 h2 => ?_
    simp [e]
  simp only [hprod]
  exact MultilinearMap.map_sum _ _

section Spin

variable {d L : ℕ} [NeZero L]

/-- The tensor product of matrices, one for each cell. -/
noncomputable def tens (a : Torus d L → Matrix Bool Bool ℂ) : SpinOp d L :=
  fun s t => ∏ x, a x (s x) (t x)

theorem tens_mul (a b : Torus d L → Matrix Bool Bool ℂ) :
    tens a * tens b = tens fun x => a x * b x := by
  classical
  ext s t
  simp only [tens, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib.symm

theorem siteOp_eq_tens (x : Torus d L) (a : Matrix Bool Bool ℂ) :
    siteOp x a = tens fun z => if z = x then a else 1 := by
  ext s t
  simp only [siteOp, tens]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
  simp only [ite_true]
  have h1 : ∏ z ∈ Finset.univ.erase x, (if z = x then a else 1 : Matrix Bool Bool ℂ) (s z) (t z) =
      if ∀ y, y ≠ x → s y = t y then 1 else 0 := by
    split_ifs with h
    · refine Finset.prod_eq_one fun z hz => ?_
      have hzx := Finset.ne_of_mem_erase hz
      rw [ite_eq_right hzx, h z hzx, Matrix.one_apply_eq]
    · push Not at h
      obtain ⟨y, hy, hst⟩ := h
      refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩) ?_
      simp [hy, hst]
  rw [h1]
  split_ifs <;> simp

theorem siteOp_mul_eq_tens {x y : Torus d L} (hxy : x ≠ y)
    (a b : Matrix Bool Bool ℂ) :
    siteOp x a * siteOp y b = tens fun z => if z = x then a else if z = y then b else 1 := by
  rw [siteOp_eq_tens, siteOp_eq_tens, tens_mul]
  congr 1
  funext z
  by_cases hzx : z = x
  · subst hzx
    simp [hxy]
  · simp [hzx]

end Spin

end MeissnerFlux.OneScale
