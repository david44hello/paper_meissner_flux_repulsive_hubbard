<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proof library builds and its mapped declarations use only the standard axioms. | Passed |
| nanoda | An independent checker verified the proofs of the four compared statements. | Passed |
| Comparator | The four proved Lean declarations match their statements in RegistryChallenge.lean. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_meissner_flux_repulsive_hubbard/
<!-- LIVE-LINKS-END -->

# Electrons That Only Repel Each Other Show the Meissner Effect and Flux Quantization in Weakly Coupled Hubbard Cells

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_meissner_flux_repulsive_hubbard).

## What is proved

The models are lattice electrons on the torus (ℤ/Lℤ)^d with a cell of finitely many sites at each point. In the class 𝔠 of Section 2.1 the Hamiltonian of a cell is self-adjoint and given by a real polynomial with equally many creation and annihilation operators in each term. Neighboring cells are mirror images under the exchange of particles and holes, and electrons hop between equivalent sites of neighboring cells with the amplitude t'. The bond signs give flux π through each square of four cells and have product `(-1)^(L/2 − 1)` along each straight closed path of length L. A field h couples to a real pair field that is not zero, and whose pairs sit on two sites with opposite signs κ. The vector potential points along the lattice axis e₁ and acts on the hops between the cells. K_L(q) is the response to a static potential with the wave vector q, and ρ_L = K_L(0) is the stiffness. In the Hubbard models a cell consists of m rings of four sites, with the hopping 1 in a ring, the hopping t₂ between neighboring rings of a cell and the repulsion U = 2.

- **Theorem 1.1** (`theorem_1_1`). In each system of the class, for d ≥ 2, even L ≥ 4, every positive temperature, t' > 0, h ≥ 0 and every wave vector q perpendicular to e₁: K_L(q) ≥ ρ_L ≥ 0.
- **Theorem 1.2** (`theorem_1_2_a`, `theorem_1_2_b`), for d ≥ 2 and even L ≥ 4. (a) The stiffness is at least c t'² times the third power of the absolute value of the order parameter, for β ≥ 1, 0 < t' ≤ 1 and 0 ≤ h ≤ 1. (b) Let σ > 0. Without a field and for 0 < t' ≤ 1, if the mean square of the averaged pair field is at least σ², then ρ_L ≥ c t'² in the printed range of temperatures and sizes. The constants depend on the Hamiltonian of a cell only through an upper bound for its norm.
- **Theorems 1.3, 1.4 and 1.5** (one statement, `theorem_1_3_1_4_1_5`). For d = 2 and d = 3 there are m, t₂ > 0 and ν₀ such that the following holds for all small t' > 0 and all ν in the interval of the paper, whose center and length are given by the couplings K₁ and u of this cell.
  - *Meissner effect:* the response at all wave vectors perpendicular to e₁ is at least c t'². In the ground state this holds for the lower limits β → ∞, then L → ∞ through the even numbers, then h ↓ 0. For d = 3 it holds without a field on every torus with even L ≥ C, for C/L³ ≤ T ≤ ϑ₀ t'².
  - *Off-diagonal long-range order* of the pairs at h = 0. The lower limit through even L ≥ 4 is positive at T = 0 and, for d = 3, throughout 0 ≤ T ≤ ϑ₀ t'².
  - *Flux quantization* for d = 3, h = 0, every even L ≥ C and 0 ≤ T ≤ ϑ₀ t'²: the free energy as a function of the flux θ has the period π, which is the flux hc/2e, up to C t'² exp(-cL). Its barriers between the multiples of π are bounded above and below by multiples of t'² L dist(θ, πℤ)², up to the printed errors.

These four declarations are compared with their statements by `lake comparator`. The library also proves the following results, which are not a part of this comparison:

- **Theorem 11.1** (`theorem_11_1`), the general statement behind the period hc/2e. Consider the systems of Section 11.1 in d ≥ 1 dimensions, with number-conserving cell Hamiltonians and single-electron hopping between neighboring cells. Let an odd number of electrons in a cell cost at least the energy g > 0, let κ be a bound for the norms of all hopping operators, let D be the dimension of the Fock space of a cell, and let r = 8dκt'/g ≤ 1/2. Then for L ≥ 3, t' > 0, D ≥ 2 and 0 ≤ T ≤ g/(2 log D) the free energy has the period π in the flux up to (g/d) L^(d-1) r^L.
- **Proposition 9.1** (`proposition_9_1`). For every T ≥ 0 and h > 0, the lower limit of the order parameter `M_{L,h}` is at least the lower limit of `σ_L` at zero field, both as L tends to infinity through even sizes.
- **The symmetries of the free energy** (`fluxEnergy_symmetries`), a part of Lemma 10.1 which the abstract and the text after Theorem 1.5 use: in every system of the class, for h = 0, even L ≥ 4 and T ≥ 0, F is even, has the exact period 2π, and has its minimum at the flux zero.

No result of others is assumed. The theorems have no hypothesis that stands for a cited result or for a step of the proof. No computer calculations are taken on trust. Lean checks all ring calculations used in its proof.

## What to know when you compare Lean and the paper

- The Fock space is finite-dimensional, with one basis vector for each set of occupied modes. Operators are complex matrices. The order of the modes, which fixes signs in these matrices, is chosen arbitrarily.
- The temperature zero means the mean over the ground states, and the lowest eigenvalue for the free energy, as in the paper.
- The numbers c, ϑ₀ and C of Theorems 1.3 to 1.5 are the same for all parts in Lean.
- The proof differs from the paper in some places. Section 8 of the paper uses states of the infinite lattice. Lean proves the estimate at small wave vectors that the main theorems need on finite tori, by another argument. [WHAT_TO_READ.md](WHAT_TO_READ.md) names the other differences.

## Not formalized

- The remarks of the paper, as statements of their own: Remark 4.2, the upper bound for K_L(q) in Remark 4.3, the open interval of U around 2 in Remark 5.5, Remarks 7.2, 8.2, 8.6, the case d = 2 without a field in Remark 9.2, and Remark 11.3.
- The statement that m = 32 rings are enough. Lean proves that some even m ≥ 4 is.
- The words of the paper on London's equation: that the response K_L(q), which Lean defines by the second derivative of the free energy, is the coefficient between the potential and the mean electric current. Also the comparison with a dynamical magnetic field after Theorem 1.3.
- The discussion of earlier work.

The other theorems, propositions and lemmas of the paper, among them Theorems 3.1 and 6.1, are steps of the proof. The library proves what the main theorems need from them, sometimes in a weaker form, for example with a larger constant. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists them with their declarations. Its notes name the main differences and restrictions, and the Lean statement has all hypotheses. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The one file with open proofs is `RegistryChallenge.lean`. It states the four compared theorems with all definitions for the independent check.

## How to verify

Install Lean 4 with [elan](https://github.com/leanprover/elan) and run, in this folder:

```bash
./scripts/check.sh
```

The last line is `PASS Build, source scan and mapped declaration audit.` To print the axioms of the main theorems, run `lake env lean PrintAxioms.lean`. They are `propext`, `Classical.choice` and `Quot.sound`. The independent comparison is `lake comparator --config=comparator.json`.

Three files contain short proofs adapted from two public Lean repositories of Google DeepMind (Apache License 2.0). `NOTICE` in the main folder of the repository names them.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
