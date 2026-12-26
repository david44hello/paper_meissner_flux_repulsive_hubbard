-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The statements of the main theorems

This file holds every definition that the four compared theorems use, in the order of the library
file `MeissnerFlux/Defs.lean`, and then the statements of the theorems with open proofs. The proofs
are in the library `MeissnerFlux`.
-/

@[expose] public section

namespace MeissnerFlux

/-! ## Fermion operators as matrices

For a finite linearly ordered set `M` of modes the Fock space has the orthonormal basis
`Finset M` (the set of the occupied modes), and operators are complex matrices.
-/

section FockPart

open scoped Matrix

variable {M : Type*} [Fintype M] [LinearOrder M]

/-- Operators on the Fock space over the modes `M`, as matrices in the occupation basis. -/
abbrev Op (M : Type*) : Type _ := Matrix (Finset M) (Finset M) ℂ

/-- The Jordan-Wigner sign: `-1` to the number of occupied modes below `m`. -/
def jwSign (m : M) (s : Finset M) : ℂ := (-1) ^ (s.filter (· < m)).card

/-- The annihilation operator of the mode `m`: it maps the basis vector of `t` with `m ∈ t` to
plus or minus the basis vector of `t.erase m`, and all others to zero. -/
def ann (m : M) : Op M := fun s t => if m ∈ t ∧ s = t.erase m then jwSign m t else 0

/-- The creation operator of the mode `m`, the adjoint of `ann m`. -/
def cre (m : M) : Op M := (ann m)ᴴ

end FockPart

/-! ## The class of lattice models (Section 2.1 of the paper)

Cells sit at the points of the torus `(ZMod L)^d`. The direction `e_1` of the paper is the
index `0 : Fin d`.
-/

section ModelPart

open scoped Matrix

/-- The two kinds of electrons. -/
inductive Spin
  | up
  | down
  deriving DecidableEq

instance : Fintype Spin where
  elems := ⟨[Spin.up, Spin.down], List.nodup_cons.2
    ⟨fun h => of_decide_eq_false (p := Spin.up = Spin.down) rfl (List.mem_singleton.1 h),
      List.nodup_singleton _⟩⟩
  complete := fun s => Spin.casesOn s (List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))

/-- The torus `(ℤ/Lℤ)^d`. Its points are called cells. -/
abbrev Torus (d L : ℕ) : Type := Fin d → ZMod L

/-- A single-particle mode: a cell `x`, a site `i` of the cell and a spin. -/
structure Mode (d L : ℕ) (C : Type) where
  cell : Torus d L
  site : C
  spin : Spin

/-- Modes as triples. -/
def Mode.equivProd (d L : ℕ) (C : Type) : Mode d L C ≃ Torus d L × C × Spin where
  toFun m := (m.cell, m.site, m.spin)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (d L : ℕ) [NeZero L] (C : Type) [Fintype C] : Fintype (Mode d L C) :=
  Fintype.ofEquiv _ (Mode.equivProd d L C).symm

/-- Some linear order of the modes. It only fixes the signs in the matrices of the fermion
operators. -/
noncomputable instance (d L : ℕ) [NeZero L] (C : Type) [Fintype C] :
    LinearOrder (Mode d L C) :=
  LinearOrder.lift' (Fintype.equivFin (Mode d L C)) (Fintype.equivFin _).injective

/-- One letter of a polynomial in the operators of one cell: `(i, σ, false)` is the annihilation
operator and `(i, σ, true)` the creation operator of an electron at the site `i`. -/
abbrev Letter (C : Type) : Type := C × Spin × Bool

/-- A polynomial with real coefficients in the operators of one cell: a finite real
combination of words. -/
abbrev CellPoly (C : Type) : Type := List (Letter C) →₀ ℝ

/-- The value of a polynomial if each letter is replaced by an operator. -/
noncomputable def CellPoly.eval {C : Type} {R : Type*} [Ring R] [Algebra ℝ R] (p : CellPoly C)
    (g : Letter C → R) : R :=
  p.sum fun w a => a • (w.map g).prod

/-- The operators of one cell on its own Fock space. The modes are ordered in some way. -/
noncomputable def singleCell {C : Type} [Fintype C] : Letter C → Op (Mode 0 1 C) :=
  fun l => if l.2.2 then cre ⟨0, l.1, l.2.1⟩ else ann ⟨0, l.1, l.2.1⟩

/-- The data of a system of the class `𝔠` (Section 2.1): the signs `κ` of the sites, the
Hamiltonian `𝔥` of an even cell, and the coefficients `f` of the pair field. -/
structure CellData (C : Type) [Fintype C] where
  /-- the signs `κ_i` of the sites -/
  kappa : C → ℤˣ
  /-- the Hamiltonian of an even cell -/
  ham : CellPoly C
  /-- each term has as many annihilation as creation operators -/
  ham_balanced : ∀ w ∈ ham.support, w.countP (fun l => l.2.2) = w.countP (fun l => !l.2.2)
  /-- the Hamiltonian of a cell is self-adjoint -/
  ham_selfAdjoint : (ham.eval singleCell).IsHermitian
  /-- the real coefficients `f_{ij}` of the pair field, not all zero -/
  f : C → C → ℝ
  f_ne_zero : f ≠ 0
  /-- pairs sit on two sites with opposite signs -/
  f_eq_zero : ∀ i j, kappa i = kappa j → f i j = 0

section Model

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] (S : CellData C)

/-- The annihilation operator `c_{xiσ}`. -/
noncomputable abbrev c (x : Torus d L) (i : C) (σ : Spin) : Op (Mode d L C) := ann ⟨x, i, σ⟩

/-- The creation operator `c†_{xiσ}`. -/
noncomputable abbrev cd (x : Torus d L) (i : C) (σ : Spin) : Op (Mode d L C) := cre ⟨x, i, σ⟩

/-- The parity `ε_x = (-1)^(x_1 + ... + x_d)` of a cell, with `0 ≤ x_l ≤ L - 1`. -/
def eps (x : Torus d L) : ℤˣ := (-1) ^ ∑ l, (x l).val

/-- The operators of the cell `x` that replace the letters of `𝔥`: the operators themselves in
an even cell, their images under the exchange of particles and holes in an odd cell. -/
noncomputable def cellLetter (x : Torus d L) (l : Letter C) : Op (Mode d L C) :=
  if eps x = 1 then (if l.2.2 then cd x l.1 l.2.1 else c x l.1 l.2.1)
  else ((S.kappa l.1 : ℤ) : ℂ) • (if l.2.2 then c x l.1 l.2.1 else cd x l.1 l.2.1)

/-- The Hamiltonian `H_x` of the cell `x`. -/
noncomputable def cellHam (x : Torus d L) : Op (Mode d L C) := S.ham.eval (cellLetter S x)

/-- The unit vector `e_j`. -/
def unitVec (j : Fin d) : Torus d L := Pi.single j 1

/-- The sign `s_b` of the bond `b = {x, x + e_j}`, equation (signs) of the paper. -/
def bondSign (x : Torus d L) (j : Fin d) : ℤˣ :=
  (-1) ^ (∑ l ∈ Finset.univ.filter (· < j), (x l).val +
    if (x j).val = L - 1 then L / 2 - 1 else 0)

/-- The hopping operator `K_b(A)` on the bond `b = {x, x + e_j}`. -/
noncomputable def hop (x : Torus d L) (j : Fin d) (A : ℝ) : Op (Mode d L C) :=
  ((bondSign x j : ℤ) : ℂ) • ∑ i : C, ((S.kappa i : ℤ) : ℂ) • ∑ σ : Spin,
    (Complex.exp (Complex.I * A) • (cd x i σ * c (x + unitVec j) i σ) +
      Complex.exp (-(Complex.I * A)) • (cd (x + unitVec j) i σ * c x i σ))

/-- The pair field `Φ_x`. -/
noncomputable def pairField (x : Torus d L) : Op (Mode d L C) :=
  ((eps x : ℤ) : ℂ) • ∑ i : C, ∑ j : C, (S.f i j : ℂ) •
    (c x i Spin.up * c x j Spin.down + (c x i Spin.up * c x j Spin.down)ᴴ)

/-- The Hamiltonian `H(A, h)` with the vector potential `A` in the direction `e_1`. -/
noncomputable def hamiltonian (t' h : ℝ) (A : Torus d L → ℝ) : Op (Mode d L C) :=
  ∑ x, cellHam S x + (t' : ℂ) • ∑ x, hop S x 0 (A x) +
    (t' : ℂ) • ∑ j ∈ Finset.univ.filter (fun j : Fin d => j ≠ 0), ∑ x, hop S x j 0 -
    (h : ℂ) • ∑ x, pairField S x

/-- The partition function `Z(A, h) = Tr exp(-β H(A, h))`. -/
noncomputable def partition (β t' h : ℝ) (A : Torus d L → ℝ) : ℝ :=
  (NormedSpace.exp ((-β : ℂ) • hamiltonian S t' h A)).trace.re

/-- The free energy `F(A) = -β⁻¹ log Z(A, h)`. -/
noncomputable def freeEnergy (β t' h : ℝ) (A : Torus d L → ℝ) : ℝ :=
  -(1 / β) * Real.log (partition S β t' h A)

/-- The wave `v_x = cos(q · x)` for the wave vector `q = 2π k / L`. -/
noncomputable def wave (k x : Torus d L) : ℝ :=
  Real.cos (2 * Real.pi / L * ∑ l, ((k l).val : ℝ) * (x l).val)

/-- The response `K_L(q)` for `q = 2π k / L`, equation (Kdef) of the paper. -/
noncomputable def response (β t' h : ℝ) (k : Torus d L) : ℝ :=
  (∑ x, wave k x ^ 2)⁻¹ *
    iteratedDeriv 2 (fun ε : ℝ => freeEnergy S β t' h (fun x => ε * wave k x)) 0

/-- The stiffness `ρ_L = K_L(0)`. -/
noncomputable def stiffness (d L : ℕ) [NeZero d] [NeZero L] (β t' h : ℝ) : ℝ :=
  response (d := d) (L := L) S β t' h 0

end Model

end ModelPart

/-! ## Gibbs states, ground states, the order parameter and the flux
-/

section StatesPart

open scoped Matrix Matrix.Norms.L2Operator

section Gibbs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The mean value of `X` in the Gibbs state of the Hamiltonian `H` at the inverse temperature
`β`. -/
noncomputable def gibbs (β : ℝ) (H X : Matrix n n ℂ) : ℂ :=
  (X * NormedSpace.exp ((-β : ℂ) • H)).trace / (NormedSpace.exp ((-β : ℂ) • H)).trace

/-- The projection onto the ground states of `H`, the eigenvectors with the lowest eigenvalue. -/
noncomputable def groundProj (H : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun e : ℝ => if e = sInf (spectrum ℝ H) then (1 : ℝ) else 0) H

/-- The mean value of `X` at the temperature `T ≥ 0`: the Gibbs state for `T > 0`, and for
`T = 0` the mean over the ground states, which is its limit `T → 0`. -/
noncomputable def thermal (T : ℝ) (H X : Matrix n n ℂ) : ℂ :=
  if T = 0 then (X * groundProj H).trace / (groundProj H).trace else gibbs (1 / T) H X

/-- The free energy at the temperature `T ≥ 0`: `-T log Tr exp(-H/T)` for `T > 0`, and the lowest
eigenvalue for `T = 0`. -/
noncomputable def freeEnergyAt (T : ℝ) (H : Matrix n n ℂ) : ℝ :=
  if T = 0 then sInf (spectrum ℝ H)
  else -T * Real.log (NormedSpace.exp ((-(1 / T) : ℂ) • H)).trace.re

end Gibbs

section Lattice

variable {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] (S : CellData C)

/-- The number `N = L^d` of cells. -/
def cellCount (d L : ℕ) : ℝ := (L : ℝ) ^ d

/-- The mean `O = N⁻¹ ∑_x Φ_x` of the pair fields. -/
noncomputable def meanField (d L : ℕ) [NeZero d] [NeZero L] : Op (Mode d L C) :=
  ((cellCount d L : ℝ)⁻¹ : ℂ) • ∑ x : Torus d L, pairField S x

/-- The order parameter `M_{L,h}` at the inverse temperature `β`. -/
noncomputable def orderParameter (d L : ℕ) [NeZero d] [NeZero L] (β t' h : ℝ) : ℝ :=
  (gibbs β (hamiltonian S t' h (0 : Torus d L → ℝ)) (meanField S d L)).re

/-- The norm of the Hamiltonian of a cell. -/
noncomputable def cellNorm : ℝ := ‖S.ham.eval singleCell‖

/-- The part `Δ_x` of the pair field with annihilation operators. -/
noncomputable def pairOp (x : Torus d L) : Op (Mode d L C) :=
  ∑ i : C, ∑ j : C, (S.f i j : ℂ) • (c x i Spin.up * c x j Spin.down)

/-- The long-range order `Ω_L(T) = N⁻² ∑_{x,y} ε_x ε_y ⟨Δ_x† Δ_y⟩` without a field. -/
noncomputable def longRangeOrder (d L : ℕ) [NeZero d] [NeZero L] (T t' : ℝ) : ℝ :=
  (cellCount d L ^ 2)⁻¹ * ∑ x : Torus d L, ∑ y : Torus d L, (((eps x * eps y : ℤˣ) : ℤ) : ℝ) *
    (thermal T (hamiltonian S t' 0 (0 : Torus d L → ℝ)) ((pairOp S x)ᴴ * pairOp S y)).re

/-- The free energy `F(θ)` with the flux `θ` through the torus, `A_x = θ / L`, without a
field. -/
noncomputable def fluxEnergy (d L : ℕ) [NeZero d] [NeZero L] (T t' θ : ℝ) : ℝ :=
  freeEnergyAt T (hamiltonian S t' 0 fun _ : Torus d L => θ / L)

end Lattice

/-- The distance from `θ` to the nearest multiple of `π`. -/
noncomputable def distPi (θ : ℝ) : ℝ := Metric.infDist θ (Set.range fun k : ℤ => (k : ℝ) * Real.pi)

end StatesPart

/-! ## The Hubbard models of the paper (Section 2.3)

A cell consists of `m` rings of four sites. Its sites are the pairs `(r, a)` with `r ∈ ℤ/4ℤ`, and
with the number `a ∈ {1, ..., m}` of the ring, which is counted modulo `m`.
-/

section HubbardPart

open scoped Matrix

/-- The sites of a cell. -/
abbrev HSite (m : ℕ) : Type := ZMod 4 × ZMod m

/-- The signs `κ_(r,a) = (-1)^(r+a)`. -/
def hubbardSign {m : ℕ} (i : HSite m) : ℤˣ := (-1) ^ (i.1.val + i.2.val)

section Poly

variable {C : Type}

/-- The polynomial with one word `w` and the coefficient `r`. -/
noncomputable def word (r : ℝ) (w : List (Letter C)) : CellPoly C := Finsupp.single w r

/-- `c†_i c_j + c†_j c_i`, summed over both spins, with the coefficient `r`. -/
noncomputable def hopPoly (r : ℝ) (i j : C) : CellPoly C :=
  ∑ σ : Spin, (word r [(i, σ, true), (j, σ, false)] + word r [(j, σ, true), (i, σ, false)])

/-- `(n_↑ - 1/2)(n_↓ - 1/2)` at the site `i`, with the coefficient `r`. -/
noncomputable def repulsionPoly (r : ℝ) (i : C) : CellPoly C :=
  word r [(i, Spin.up, true), (i, Spin.up, false), (i, Spin.down, true), (i, Spin.down, false)] -
    word (r / 2) [(i, Spin.up, true), (i, Spin.up, false)] -
    word (r / 2) [(i, Spin.down, true), (i, Spin.down, false)] + word (r / 4) []

/-- `n - 1` at the site `i`, with the coefficient `r`. -/
noncomputable def densityPoly (r : ℝ) (i : C) : CellPoly C :=
  word r [(i, Spin.up, true), (i, Spin.up, false)] +
    word r [(i, Spin.down, true), (i, Spin.down, false)] - word r []

end Poly

/-- The Hamiltonian of an even cell, equation (Hx): the hopping `1` inside of the rings, the
hopping `t₂` between neighboring rings, the repulsion `U`, and the energies of the sites. The rings
are counted modulo `m`, so for `m ≥ 3` each pair of neighboring rings occurs once. The theorems use
even numbers `m ≥ 4`. -/
noncomputable def hubbardPoly (m : ℕ) [NeZero m] (t₂ U ν : ℝ) : CellPoly (HSite m) :=
  ∑ i : HSite m, (hopPoly (-1) i (i.1 + 1, i.2) + hopPoly (-t₂) i (i.1, i.2 + 1) +
    repulsionPoly U i + densityPoly (-ν) i)

/-- The coefficients of the pair field, which sits on the ring `a = 1` and is of the type `d`. -/
noncomputable def hubbardPair {m : ℕ} (i j : HSite m) : ℝ :=
  if i.2 = 1 ∧ j.2 = 1 then
    (1 / 2) * (-1) ^ i.1.val * ((if j.1 = i.1 + 1 then 1 else 0) - if j.1 = i.1 - 1 then 1 else 0)
  else 0

/-! ### Balanced words -/

namespace HubbardAux

section Balanced

variable {C : Type}

/-- The polynomials whose words have as many creation as annihilation operators. -/
noncomputable def balancedPoly (C : Type) : Submodule ℝ (CellPoly C) :=
  Finsupp.supported ℝ ℝ
    {w : List (Letter C) | w.countP (fun l => l.2.2) = w.countP (fun l => !l.2.2)}

lemma word_mem_balancedPoly (r : ℝ) {w : List (Letter C)}
    (hw : w.countP (fun l => l.2.2) = w.countP (fun l => !l.2.2)) :
    word r w ∈ balancedPoly C :=
  Finsupp.single_mem_supported ℝ r hw

lemma hopPoly_mem_balancedPoly (r : ℝ) (i j : C) : hopPoly r i j ∈ balancedPoly C :=
  Submodule.sum_mem _ fun _ _ => Submodule.add_mem _
    (word_mem_balancedPoly r (by simp)) (word_mem_balancedPoly r (by simp))

lemma repulsionPoly_mem_balancedPoly (r : ℝ) (i : C) :
    repulsionPoly r i ∈ balancedPoly C :=
  Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
    (word_mem_balancedPoly _ (by simp)) (word_mem_balancedPoly _ (by simp)))
    (word_mem_balancedPoly _ (by simp))) (word_mem_balancedPoly _ (by simp))

lemma densityPoly_mem_balancedPoly (r : ℝ) (i : C) :
    densityPoly r i ∈ balancedPoly C :=
  Submodule.sub_mem _ (Submodule.add_mem _
    (word_mem_balancedPoly _ (by simp)) (word_mem_balancedPoly _ (by simp)))
    (word_mem_balancedPoly _ (by simp))

end Balanced

end HubbardAux

open HubbardAux in
theorem hubbardPoly_balanced (m : ℕ) [NeZero m] (t₂ U ν : ℝ) :
    ∀ w ∈ (hubbardPoly m t₂ U ν).support,
      w.countP (fun l => l.2.2) = w.countP (fun l => !l.2.2) := by
  have hmem : hubbardPoly m t₂ U ν ∈ balancedPoly (HSite m) :=
    Submodule.sum_mem _ fun i _ => Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (hopPoly_mem_balancedPoly _ _ _) (hopPoly_mem_balancedPoly _ _ _))
      (repulsionPoly_mem_balancedPoly _ _)) (densityPoly_mem_balancedPoly _ _)
  intro w hw
  exact (Finsupp.mem_supported ℝ _).1 hmem hw

/-! ### The values of the polynomials -/

namespace HubbardAux

section Eval

variable {R : Type*} [Ring R] [Algebra ℝ R]

lemma eval_word {C : Type} (g : Letter C → R) (r : ℝ) (w : List (Letter C)) :
    (word r w).eval g = r • (w.map g).prod :=
  Finsupp.sum_single_index (zero_smul ℝ _)

lemma eval_add {C : Type} (g : Letter C → R) (p q : CellPoly C) :
    (p + q).eval g = p.eval g + q.eval g :=
  Finsupp.sum_add_index' (fun _ => zero_smul ℝ _) fun _ _ _ => add_smul _ _ _

lemma eval_sub {C : Type} (g : Letter C → R) (p q : CellPoly C) :
    (p - q).eval g = p.eval g - q.eval g :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

lemma eval_sum {C : Type} (g : Letter C → R) {ι : Type*} (s : Finset ι)
    (p : ι → CellPoly C) : (∑ i ∈ s, p i).eval g = ∑ i ∈ s, (p i).eval g :=
  map_sum (AddMonoidHom.mk' (fun q : CellPoly C => q.eval g) (eval_add g)) p s

end Eval

end HubbardAux

/-! ### The number operators are diagonal -/

namespace HubbardAux

section Number

variable {M : Type*} [Fintype M] [LinearOrder M]

lemma cre_mul_ann (m : M) :
    (cre m * ann m : Op M) = Matrix.diagonal fun s => if m ∈ s then 1 else 0 := by
  ext s t
  rw [cre, Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases ht : m ∈ t
  · rw [Finset.sum_eq_single (t.erase m)]
    · by_cases hst : s = t
      · subst hst
        simp only [Matrix.conjTranspose_apply, ann, ht, true_and, ite_true, jwSign, star_pow,
          star_neg, star_one]
        rw [← mul_pow]
        norm_num
      · have hne : ¬(m ∈ s ∧ t.erase m = s.erase m) := by
          rintro ⟨hs, herase⟩
          apply hst
          rw [← Finset.insert_erase hs, ← herase, Finset.insert_erase ht]
        simp [Matrix.conjTranspose_apply, ann, hne, hst]
    · intro x _ hx
      simp [ann, hx]
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  · have hzero : ∀ x : Finset M, ann m x t = 0 := fun x => by simp [ann, ht]
    by_cases hst : s = t
    · subst hst
      simp [hzero, ht]
    · simp [hzero, hst]

lemma isHermitian_number (m : M) : (cre m * ann m : Op M).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_self (ann m)

lemma isHermitian_number_mul (m m' : M) :
    (cre m * ann m * (cre m' * ann m') : Op M).IsHermitian := by
  refine (Matrix.IsHermitian.commute_iff (isHermitian_number m) (isHermitian_number m')).1 ?_
  rw [cre_mul_ann, cre_mul_ann]
  exact Matrix.commute_diagonal _ _

end Number

end HubbardAux

/-! ### The Hamiltonian of a cell is self-adjoint -/

namespace HubbardAux

section SelfAdjoint

variable {C : Type} [Fintype C]

lemma isHermitian_real_smul {n : Type*} {A : Matrix n n ℂ} (hA : A.IsHermitian) (r : ℝ) :
    (r • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq, star_trivial]

lemma isHermitian_sum {n ι : Type*} (s : Finset ι) {A : ι → Matrix n n ℂ}
    (hA : ∀ i ∈ s, (A i).IsHermitian) : (∑ i ∈ s, A i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => (hA i hi).eq

lemma isHermitian_eval_nil (r : ℝ) :
    ((word r ([] : List (Letter C))).eval singleCell).IsHermitian := by
  rw [eval_word]
  exact isHermitian_real_smul Matrix.isHermitian_one r

lemma isHermitian_eval_number (r : ℝ) (i : C) (σ : Spin) :
    ((word r [(i, σ, true), (i, σ, false)]).eval singleCell).IsHermitian := by
  rw [eval_word]
  refine isHermitian_real_smul ?_ r
  simpa [singleCell] using isHermitian_number (⟨0, i, σ⟩ : Mode 0 1 C)

lemma isHermitian_eval_hopPoly (r : ℝ) (i j : C) :
    ((hopPoly r i j).eval singleCell).IsHermitian := by
  rw [hopPoly, eval_sum]
  refine isHermitian_sum _ fun σ _ => ?_
  rw [eval_add, eval_word, eval_word, ← smul_add]
  refine isHermitian_real_smul ?_ r
  simp [singleCell, Matrix.IsHermitian, cre, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    add_comm]

lemma isHermitian_eval_repulsionPoly (r : ℝ) (i : C) :
    ((repulsionPoly r i).eval singleCell).IsHermitian := by
  rw [repulsionPoly, eval_add, eval_sub, eval_sub]
  refine (((?_ : Matrix.IsHermitian _).sub (isHermitian_eval_number _ i _)).sub
    (isHermitian_eval_number _ i _)).add (isHermitian_eval_nil _)
  rw [eval_word]
  refine isHermitian_real_smul ?_ r
  simpa [singleCell, Matrix.mul_assoc] using
    isHermitian_number_mul (⟨0, i, Spin.up⟩ : Mode 0 1 C) ⟨0, i, Spin.down⟩

lemma isHermitian_eval_densityPoly (r : ℝ) (i : C) :
    ((densityPoly r i).eval singleCell).IsHermitian := by
  rw [densityPoly, eval_sub, eval_add]
  exact ((isHermitian_eval_number _ i _).add (isHermitian_eval_number _ i _)).sub
    (isHermitian_eval_nil _)

end SelfAdjoint

end HubbardAux

open HubbardAux in
theorem hubbardPoly_selfAdjoint (m : ℕ) [NeZero m] (t₂ U ν : ℝ) :
    ((hubbardPoly m t₂ U ν).eval singleCell).IsHermitian := by
  rw [hubbardPoly, eval_sum]
  refine isHermitian_sum _ fun i _ => ?_
  rw [eval_add, eval_add, eval_add]
  exact (((isHermitian_eval_hopPoly _ _ _).add (isHermitian_eval_hopPoly _ _ _)).add
    (isHermitian_eval_repulsionPoly _ _)).add (isHermitian_eval_densityPoly _ _)

/-! ### The pair field -/

theorem hubbardPair_ne_zero (m : ℕ) : (hubbardPair : HSite m → HSite m → ℝ) ≠ 0 := by
  intro hzero
  have hval : hubbardPair ((0, 1) : HSite m) ((1, 1) : HSite m) = 0 := by
    rw [hzero]
    rfl
  have hplus : (1 : ZMod 4) = 0 + 1 := by decide
  have hminus : ¬(1 : ZMod 4) = 0 - 1 := by decide
  have hzval : (0 : ZMod 4).val = 0 := by decide
  unfold hubbardPair at hval
  rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left hplus, ite_eq_right hminus, hzval] at hval
  norm_num at hval

lemma HubbardAux.ring_sign_ne : ∀ a b : ZMod 4, b = a + 1 ∨ b = a - 1 →
    ((-1) ^ a.val : ℤˣ) ≠ (-1) ^ b.val := by
  decide

open HubbardAux in
theorem hubbardPair_eq_zero (m : ℕ) (i j : HSite m) (h : hubbardSign i = hubbardSign j) :
    hubbardPair i j = 0 := by
  unfold hubbardPair
  split_ifs with hring hplus hminus hminus
  · simp
  · exfalso
    rw [hubbardSign, hubbardSign, hring.1, hring.2, pow_add, pow_add] at h
    exact ring_sign_ne _ _ (Or.inl hplus) (mul_right_cancel h)
  · exfalso
    rw [hubbardSign, hubbardSign, hring.1, hring.2, pow_add, pow_add] at h
    exact ring_sign_ne _ _ (Or.inr hminus) (mul_right_cancel h)
  · simp
  · rfl

/-- The Hubbard model with `m` rings in each cell, as a system of the class `𝔠`. -/
noncomputable def hubbard (m : ℕ) [NeZero m] (t₂ U ν : ℝ) : CellData (HSite m) where
  kappa := hubbardSign
  ham := hubbardPoly m t₂ U ν
  ham_balanced := hubbardPoly_balanced m t₂ U ν
  ham_selfAdjoint := hubbardPoly_selfAdjoint m t₂ U ν
  f := hubbardPair
  f_ne_zero := hubbardPair_ne_zero m
  f_eq_zero := hubbardPair_eq_zero m

end HubbardPart

/-! ## The two ground states of a cell and the couplings between cells (Section 5, equation (uK))

A cell is good if it has exactly two ground states `o` and `p`, with `|C|` and `|C| - 2` electrons,
if the pair operator joins them, and if the effective interaction of two neighboring cells is
close to the one of the XY model. The interval of `ν` in Theorems 1.3 to 1.5 is written with the
couplings `u` and `K_1` of such a cell.
-/

section CellPart

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {C : Type} [Fintype C]

/-- The operators on the Fock space of one cell. -/
abbrev CellOp (C : Type) [Fintype C] : Type _ := Op (Mode 0 1 C)

/-- The Hamiltonian `𝔥` of an even cell as a matrix. -/
noncomputable def cellMatrix (S : CellData C) : CellOp C := S.ham.eval singleCell

/-- The number of electrons in one cell. -/
noncomputable def cellNum (C : Type) [Fintype C] : CellOp C := ∑ m : Mode 0 1 C, cre m * ann m

/-- The part `Δ` of the pair field with annihilation operators, in one cell. -/
noncomputable def cellPair (S : CellData C) : CellOp C :=
  ∑ i : C, ∑ j : C, (S.f i j : ℂ) •
    (ann (⟨0, i, Spin.up⟩ : Mode 0 1 C) * ann (⟨0, j, Spin.down⟩ : Mode 0 1 C))

/-- A real vector of the Fock space of one cell as a complex vector. -/
def cvec (v : Finset (Mode 0 1 C) → ℝ) : Finset (Mode 0 1 C) → ℂ := fun s => (v s : ℂ)

/-- The operator `|v⟩⟨w|`. -/
def ketBra (v w : Finset (Mode 0 1 C) → ℝ) : CellOp C := Matrix.vecMulVec (cvec v) (cvec w)

/-- The matrix element `⟨v, X w⟩` between real vectors. -/
noncomputable def matElt (v : Finset (Mode 0 1 C) → ℝ) (X : CellOp C)
    (w : Finset (Mode 0 1 C) → ℝ) : ℂ := cvec v ⬝ᵥ (X *ᵥ cvec w)

section Couplings

variable (h : CellOp C)

/-- `e^{-τ h}`. -/
noncomputable def heat (τ : ℝ) : CellOp C := NormedSpace.exp ((-τ : ℂ) • h)

/-- The coupling `u = ∫₀^∞ ∑ α_{a'a}(τ)² dτ` with `α_{a'a}(τ) = ⟨p, c_{a'} e^{-τh} c_a o⟩`, equation
(uK) of the paper. -/
noncomputable def coupU (o p : Finset (Mode 0 1 C) → ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), ∑ a : Mode 0 1 C, ∑ a' : Mode 0 1 C,
    (matElt p (ann a' * heat h τ * ann a) o).re ^ 2

/-- The coupling `K_{rs}` for two states `r`, `s` of the doublet, equation (uK) of the paper. -/
noncomputable def coupK (r s : Finset (Mode 0 1 C) → ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), ∑ a : Mode 0 1 C, ∑ a' : Mode 0 1 C,
    ((matElt r (cre a' * heat h τ * ann a) r).re * (matElt s (cre a' * heat h τ * ann a) s).re +
      (matElt r (ann a' * heat h τ * cre a) r).re * (matElt s (ann a' * heat h τ * cre a) s).re)

end Couplings

/-- What the later sections use about a cell, Lemma 5.3, Corollary 5.4 and Lemma 7.3. -/
structure GoodCell (S : CellData C) where
  /-- the ground state with `|C|` electrons -/
  o : Finset (Mode 0 1 C) → ℝ
  /-- the ground state with `|C| - 2` electrons -/
  p : Finset (Mode 0 1 C) → ℝ
  /-- the lowest eigenvalue -/
  E₀ : ℝ
  /-- the gap -/
  g₀ : ℝ
  g₀_pos : 0 < g₀
  even_card : Even (Fintype.card C)
  two_le_card : 2 ≤ Fintype.card C
  o_unit : ∑ s, o s ^ 2 = 1
  p_unit : ∑ s, p s ^ 2 = 1
  o_num : cellNum C *ᵥ cvec o = (Fintype.card C : ℂ) • cvec o
  p_num : cellNum C *ᵥ cvec p = ((Fintype.card C : ℂ) - 2) • cvec p
  o_eigen : cellMatrix S *ᵥ cvec o = (E₀ : ℂ) • cvec o
  p_eigen : cellMatrix S *ᵥ cvec p = (E₀ : ℂ) • cvec p
  gap : (cellMatrix S - (E₀ : ℂ) • 1 - (g₀ : ℂ) • (1 - ketBra o o - ketBra p p)).PosSemidef
  /-- the pair operator joins the two states -/
  pair_ne_zero : matElt p (cellPair S) o ≠ 0
  /-- pairs hop from cell to cell -/
  u_pos : 0 < coupU (cellMatrix S - (E₀ : ℂ) • 1) o p
  /-- the interaction of the densities of the pairs is weak, `Δ = K_z / 2u ≤ 1/25` -/
  kz_le : coupK (cellMatrix S - (E₀ : ℂ) • 1) o o + coupK (cellMatrix S - (E₀ : ℂ) • 1) p p -
    2 * coupK (cellMatrix S - (E₀ : ℂ) • 1) o p ≤
      2 * coupU (cellMatrix S - (E₀ : ℂ) • 1) o p / 25

namespace GoodCell

variable {S : CellData C} (G : GoodCell S)

/-- `𝔥` minus its lowest eigenvalue. -/
noncomputable def h₀ : CellOp C := cellMatrix S - (G.E₀ : ℂ) • 1

/-- The coupling `u`. -/
noncomputable def u : ℝ := coupU G.h₀ G.o G.p

/-- The coupling `K_z`. -/
noncomputable def Kz : ℝ := coupK G.h₀ G.o G.o + coupK G.h₀ G.p G.p - 2 * coupK G.h₀ G.o G.p

/-- The coupling `K_1`. -/
noncomputable def K1 : ℝ := coupK G.h₀ G.o G.o - coupK G.h₀ G.p G.p

/-- Half the length of the interval for `ν / t'²`. -/
noncomputable def ξ₀ (d : ℕ) : ℝ := G.u * d / 500

end GoodCell

end CellPart

/-! ## The Meissner effect and long-range order, as properties of one model
-/

section ClaimsPart

open scoped Topology

/-- The even sizes `4, 6, 8, ...` of the torus. -/
abbrev evenSize (n : ℕ) : ℕ := 2 * (n + 2)

/-- The numbers `ν` for which the theorems on the Hubbard models hold: an interval that depends on
`t'` and has the length `2 ξ₀ t'²`, equation (nuinterval). -/
def nuInterval (ν₀ ν₁ ξ₀ t' : ℝ) : Set ℝ := {ν | |ν - ν₀ - ν₁ * t' ^ 2| ≤ ξ₀ * t' ^ 2}

/-- The long-range order `σ_L = ⟨O²⟩^{1/2}` without a field, `O` the mean of the pair fields. -/
noncomputable def pairOrder {C : Type} [Fintype C] (S : CellData C) (d L : ℕ) [NeZero d] [NeZero L]
    (T t' : ℝ) : ℝ :=
  Real.sqrt (thermal T (hamiltonian S t' 0 (0 : Torus d L → ℝ))
    (meanField S d L * meanField S d L)).re

/-- **Theorem 1.3 (a), for one model:** the Meissner effect in the ground state, for all wave vectors
`q = 2π k / L` with `q_1 = 0`. The lower limits are taken in the order `β → ∞`, `L → ∞` through the
even numbers from `4` on, `h ↓ 0`. -/
def MeissnerGround (d : ℕ) [NeZero d] {C : Type} [Fintype C] (S : CellData C) (t' c : ℝ) : Prop :=
  ((c * t' ^ 2 : ℝ) : EReal) ≤ Filter.liminf (fun h : ℝ => Filter.liminf (fun n : ℕ =>
    Filter.liminf (fun β : ℝ => ⨅ k : {k : Torus d (evenSize n) // k 0 = 0},
      ((response S β t' h k.1 : ℝ) : EReal)) Filter.atTop) Filter.atTop) (𝓝[>] 0)

/-- **Theorem 1.3 (b), for one model:** the Meissner effect at low positive temperature without a
field, for `d = 3`, on every large torus of even size, for all wave vectors with `q_1 = 0`. -/
def MeissnerThermal {C : Type} [Fintype C] (S : CellData C) (t' c ϑ₀ K : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → K ≤ L → ∀ T : ℝ, K / (L : ℝ) ^ 3 ≤ T → T ≤ ϑ₀ * t' ^ 2 →
    ∀ k : Torus 3 L, k 0 = 0 → c * t' ^ 2 ≤ response S (1 / T) t' 0 k

/-- **Theorem 1.4, for one model and one temperature:** off-diagonal long-range order, as a bound for
the lower limit `L → ∞` through the even numbers from `4` on. -/
def HasPairOrder (d : ℕ) [NeZero d] {C : Type} [Fintype C] (S : CellData C) (T t' c : ℝ) : Prop :=
  (c : EReal) ≤ Filter.liminf (fun n : ℕ => ((longRangeOrder S d (evenSize n) T t' : ℝ) : EReal))
    Filter.atTop

end ClaimsPart

/-! ## The main theorems
-/

section MainTheorems

open scoped Matrix Matrix.Norms.L2Operator Topology

/-- **Theorem 1.1.** Let `d ≥ 2`. For each system of the class, all even `L ≥ 4`, `β > 0`, `t' > 0`,
`h ≥ 0` and all wave vectors `q = 2π k / L` with `q_1 = 0`: `K_L(q) ≥ ρ_L ≥ 0`. -/
theorem theorem_1_1 {d L : ℕ} [NeZero d] [NeZero L] {C : Type} [Fintype C] (S : CellData C)
    (hd : 2 ≤ d) (hL : 4 ≤ L) (hLeven : Even L) {β t' h : ℝ} (hβ : 0 < β) (ht' : 0 < t')
    (hh : 0 ≤ h) (k : Torus d L) (hk : k 0 = 0) :
    stiffness S d L β t' h ≤ response S β t' h k ∧ 0 ≤ stiffness S d L β t' h := by
  sorry

/-- **Theorem 1.2 (a).** Let `d ≥ 2`, and let the signs `κ` of the sites, the coefficients `f` of the
pair field and a number `R` be given. There is `c > 0` such that for every system of the class with
these `κ` and `f` whose Hamiltonian of a cell has at most the norm `R`, and for all even `L ≥ 4`,
`β ≥ 1`, `0 < t' ≤ 1` and `0 ≤ h ≤ 1` the stiffness is at least `c t'² |M_{L,h}|³`. -/
theorem theorem_1_2_a {d : ℕ} [NeZero d] (hd : 2 ≤ d) {C : Type} [Fintype C] (κ : C → ℤˣ)
    (f : C → C → ℝ) (R : ℝ) :
    ∃ c > 0, ∀ S : CellData C, S.kappa = κ → S.f = f → cellNorm S ≤ R →
      ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L → ∀ β t' h : ℝ, 1 ≤ β → 0 < t' → t' ≤ 1 → 0 ≤ h →
        h ≤ 1 → c * t' ^ 2 * |orderParameter S d L β t' h| ^ 3 ≤ stiffness S d L β t' h := by
  sorry

/-- **Theorem 1.2 (b).** Let `d ≥ 2`, `κ`, `f` and `R` be as in (a), and let `σ > 0`. There are `c > 0`
and `K > 0` such that the following holds without a field, for every system of the class with these
`κ` and `f` whose Hamiltonian of a cell has at most the norm `R`, for all even `L ≥ 4`,
`0 < t' ≤ 1` and `T = 1/β > 0`. If `⟨O²⟩ ≥ σ²` for the mean `O` of the pair fields, `L ≥ K`,
`K/N ≤ T ≤ 1` with `N = L^d`, and `T ≤ t'² L^(d-2)/K`, then the stiffness is at least `c t'²`. -/
theorem theorem_1_2_b {d : ℕ} [NeZero d] (hd : 2 ≤ d) {C : Type} [Fintype C] (κ : C → ℤˣ)
    (f : C → C → ℝ) (R : ℝ) (σ : ℝ) (hσ : 0 < σ) :
    ∃ c > 0, ∃ K : ℝ, 0 < K ∧ ∀ S : CellData C, S.kappa = κ → S.f = f → cellNorm S ≤ R →
      ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L → ∀ β t' : ℝ, 0 < β → 0 < t' → t' ≤ 1 →
        σ ^ 2 ≤ (gibbs β (hamiltonian S t' 0 (0 : Torus d L → ℝ))
          (meanField S d L * meanField S d L)).re →
        K ≤ L → K / cellCount d L ≤ 1 / β → 1 / β ≤ 1 → 1 / β ≤ t' ^ 2 * (L : ℝ) ^ (d - 2) / K →
          c * t' ^ 2 ≤ stiffness S d L β t' 0 := by
  sorry

/-- **Theorems 1.3, 1.4 and 1.5.** Let `d = 2` or `d = 3`, and `U = 2`. There are an even `m ≥ 4`,
`t₂ > 0` and `ν₀` for which the Hubbard cell has two ground states `o` and `p` with the properties
listed in `GoodCell`, and there are positive numbers `tmax`, `c`, `ϑ₀` and `K`. With the couplings
`u` and `K_1` of this cell the following holds for all `0 < t' ≤ tmax` and all `ν` with
`|ν - ν₀ + (d/2) K_1 t'²| ≤ (u d / 500) t'²`, equation (nuinterval).
* Theorem 1.3: the Meissner effect, that is `K_L(q) ≥ c t'²` for all wave vectors with `q_1 = 0`, in
  the ground state, and for `d = 3` without a field at all temperatures `K/L³ ≤ T ≤ ϑ₀ t'²` on every
  torus with even `L ≥ 4`, `L ≥ K`.
* Theorem 1.4: off-diagonal long-range order at `T = 0`, and for `d = 3` for `0 ≤ T ≤ ϑ₀ t'²`.
* Theorem 1.5: let `d = 3`, `L ≥ 4` even, `L ≥ K` and `0 ≤ T ≤ ϑ₀ t'²`. For all fluxes `θ` the free
  energy `F(θ)` has the period `π` up to `K t'² e^{-cL}`, and `F(θ) - F(0)` lies between
  `c t'² L dist(θ, πℤ)²` and `K t'² L dist(θ, πℤ)²`, up to the printed errors. -/
theorem theorem_1_3_1_4_1_5 (d : ℕ) [NeZero d] (hd : d = 2 ∨ d = 3) :
    ∃ (m : ℕ) (_ : NeZero m) (t₂ ν₀ : ℝ) (G : GoodCell (hubbard m t₂ 2 ν₀)) (tmax c ϑ₀ K : ℝ),
      Even m ∧ 4 ≤ m ∧ 0 < t₂ ∧ 0 < tmax ∧ 0 < c ∧ 0 < ϑ₀ ∧ 0 < K ∧
      ∀ t' : ℝ, 0 < t' → t' ≤ tmax → ∀ ν ∈ nuInterval ν₀ (-(d / 2) * G.K1) (G.u * d / 500) t',
        -- Theorem 1.3
        MeissnerGround d (hubbard m t₂ 2 ν) t' c ∧
        (d = 3 → MeissnerThermal (hubbard m t₂ 2 ν) t' c ϑ₀ K) ∧
        -- Theorem 1.4
        HasPairOrder d (hubbard m t₂ 2 ν) 0 t' c ∧
        (d = 3 → ∀ T : ℝ, 0 ≤ T → T ≤ ϑ₀ * t' ^ 2 → HasPairOrder d (hubbard m t₂ 2 ν) T t' c) ∧
        -- Theorem 1.5
        (d = 3 → ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → K ≤ L → ∀ T : ℝ, 0 ≤ T →
          T ≤ ϑ₀ * t' ^ 2 → ∀ θ : ℝ,
          |fluxEnergy (hubbard m t₂ 2 ν) 3 L T t' (θ + Real.pi) -
              fluxEnergy (hubbard m t₂ 2 ν) 3 L T t' θ| ≤ K * t' ^ 2 * Real.exp (-c * L) ∧
          c * t' ^ 2 * L * distPi θ ^ 2 -
              (if t' ^ 2 / (L : ℝ) ^ 3 ≤ T then K * t' ^ 2 * Real.exp (-c * L)
                else K * t' ^ 2 / (L : ℝ) ^ 3) ≤
            fluxEnergy (hubbard m t₂ 2 ν) 3 L T t' θ - fluxEnergy (hubbard m t₂ 2 ν) 3 L T t' 0 ∧
          fluxEnergy (hubbard m t₂ 2 ν) 3 L T t' θ - fluxEnergy (hubbard m t₂ 2 ν) 3 L T t' 0 ≤
            K * t' ^ 2 * L * distPi θ ^ 2 + K * t' ^ 2 * Real.exp (-c * L)) := by
  sorry

end MainTheorems

end MeissnerFlux
