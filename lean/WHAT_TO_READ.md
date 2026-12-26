# What to read

Theorem numbers as in version 1 of [the paper](https://doi.org/10.5281/zenodo.25650133).

## Where to start

1. [RegistryChallenge.lean](RegistryChallenge.lean) has all definitions of the four compared theorems and their statements with open proofs, in one file.
2. [MeissnerFlux/Defs.lean](MeissnerFlux/Defs.lean) has the same definitions in the library, in the same order.
3. [MeissnerFlux/Paper/Statements.lean](MeissnerFlux/Paper/Statements.lean) has the same four theorems with their proofs. [Theorem111.lean](MeissnerFlux/Paper/Theorem111.lean) has Theorem 11.1, which is proved but not compared. Its definitions are in [DefsLoops.lean](MeissnerFlux/DefsLoops.lean).
4. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) has the theorems of the paper and its lemmas, with the names in Lean.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. The same holds for the notes in the claim map about the lemmas. What is proved is the Lean statement.

## The definitions

- `Op M` are the operators on the Fock space over a finite set `M` of modes, as matrices whose rows and columns are the sets of occupied modes. `ann` and `cre` are the annihilation and creation operators with the signs of Jordan and Wigner. A linear order of the modes fixes these signs. It is chosen arbitrarily and plays no role in the statements about traces and spectra.
- `CellData C` is a system of the class 𝔠 of Section 2.1, with the set `C` of the sites of a cell. The Hamiltonian of a cell is a polynomial with real coefficients in the operators of the cell. Each term has equally many annihilation and creation operators, and the polynomial is self-adjoint. In an odd cell the operators are replaced by their images under the exchange of particles and holes. The real coefficients `f` of the pair field are not all zero, and they join only sites with opposite signs.
- `hamiltonian S t' h A` is H(A, h) of the paper. The vector potential `A` acts on the bonds in the direction e₁, which has the index `0`.
- `response` is K_L(q) for q = 2πk/L, the second derivative of the free energy divided by the sum of the squares of the wave. `stiffness` is K_L(0). On every finite torus the free energy is an analytic function of the strength of a fixed potential, so the derivative exists.
- `thermal T H X` is the mean value of `X` at the temperature `T ≥ 0`. For `T = 0` it is the mean over the ground states. `freeEnergyAt 0 H` is the lowest eigenvalue. In Lean both are proved to be the limits for T → 0 (`tendsto_thermal` and `tendsto_freeEnergyAt` in [ThermalLimit.lean](MeissnerFlux/Proofs/ThermalLimit.lean)).
- `hubbard m t₂ U ν` is the Hubbard model of Section 2.3 as a system of the class. The proofs that the polynomial is balanced and self-adjoint stand between the definitions, because they are a part of this one.
- `GoodCell S` lists the properties of a cell that the proof uses: an even number |C| ≥ 2 of sites, two real and normalized ground states `o` and `p` with |C| and |C| - 2 electrons, a gap above them, a pair operator that joins them, a coupling u > 0, and K_z/2u ≤ 1/25. It is no hypothesis of the theorems on the Hubbard models. Their conclusion says that there is a Hubbard cell with these properties, and the couplings of this cell give the interval of ν. The integrals over the imaginary time that define u and K_rs converge for such a cell: one electron more or less leads from the two ground states to states above the gap, so the integrands decay exponentially.
- `LoopSystem` is the setting of Section 11. The field `gap` is the printed assumption that an odd number of electrons in a cell costs the energy g. [Examples.lean](MeissnerFlux/Paper/Examples.lean) shows this for the Hubbard models with one good cell, for all ν in a neighborhood of ν₀ and on every torus, with hops on all bonds, the gap g₀/2 and the same free energy for every flux. The construction for every good cell is in [FluxPeriod.lean](MeissnerFlux/Proofs/FluxPeriod.lean).

Lower limits are taken in the extended real numbers, so that they always exist. The sizes L of the tori in these limits are the even numbers 4, 6, 8, and so on.

## How the proof goes

The files are in [MeissnerFlux/Proofs](MeissnerFlux/Proofs).

1. **Reflection positivity.** `Engine` has the inequality of Cauchy and Schwarz for a cut through a system of fermions, with a phase for each hop through the cut. `Signs`, `MirrorMap` and `HamMirror` prove the mirror symmetry of Section 2.2. `Chess` proves the domination without sources and the chessboard estimate, and `Response` proves Theorem 1.1.
2. **Pair sources.** The files `Window...` prove a version of Theorem 3.1 with sources, with a larger constant B, and its forms for sources on a few lines. The bounds are on the upper limit of the absolute values of the partition functions with finitely many time slices. The files `Sources...` turn this into operators of one time and prove the infrared bounds and the estimates with sources that Sections 4, 6 and 12 use.
3. **Order gives stiffness.** `Stiffness` proves Theorem 1.2 (a). The files `Law...` give the number of electrons that cross a plane a law with positive weights for finitely many time steps, and prove two inequalities in the limit. After that `StiffnessSurvive` shows that long-range order survives a small flux, and `StiffnessNoField` proves Theorem 1.2 (b).
4. **One ring and one cell.** The files `Ring...` contain the ring of four sites at U = 2. The Fock space of the ring is computed with integers, and Lean's kernel evaluates the certificates for the energies, the gap and the couplings. The files `CellExists...` build a good cell from many rings with a weak hopping between them.
5. **The infrared bound.** `Excited` shows that few cells are excited, and the files `Infrared...` prove the infrared bound for the pair field, with and without a flux.
6. **The effective model.** `SpinGauss`, `SpinIntegral`, `SpinSeries` and the files `SpinOrder...` prove a lower bound for the weight at small wave vectors. It holds for d = 2 and d = 3 on large even tori, for the parameters 0 ≤ Δ ≤ 1/25 and |ζ| ≤ d/500 of the model, and for every state that has nearly minimal energy and is invariant under the staggered rotations of the spins about the third axis, which turn the spins of even and odd cells in opposite directions. The files `OneScale...` compare the electrons with this model in second order in t'.
7. **The theorems on the Hubbard models.** `LongRange` proves the long-range order, `FieldOrder` proves Proposition 9.1, and `Final` puts everything together.
8. **Flux quantization.** The files `Loops...` prove Theorem 11.1, `FluxCells` and `FluxPeriod` apply it to the Hubbard cells, and the files `Barrier...` with `TrialState` prove the lower bound for the barrier.

## Where the proof differs from the paper

- Section 8 of the paper works with minimizers in infinite volume. Lean proves the corresponding statement for states with nearly minimal energy on large finite tori, with the symmetry and the parameters named in step 6 above. No infinite system occurs in the library.
- For Theorem 1.2 (b) Lean bounds the gain of free energy in an auxiliary pair source with a trial state. The inequality for the double angle carries a lower bound for the cost of a larger flux to smaller fluxes.
- In the infrared bound of Section 6 Lean splits the pair field into its transitions with a small and with a large change of the energy. The paper estimates the change of the pair field over one window of imaginary time, and uses one weighted inequality for all energies.
- The bound for I₂ uses exact moments of even order and an estimate for the rest of the series.
- In Lemma 5.3 the effective operator of the cell is a sum of nonnegative terms, one for each pair of neighboring rings. This replaces the estimate of its eigenvalues for two and more pairs.
- In Section 12 the pair sources on the lines have as profile the autocorrelation of an interval, and the sizes of the squares of lines are chosen in another way. The sums over the shells of wave vectors are then geometric series.
- The product formula of Section 11 has finitely many time steps, and the limit is taken at the end.

These changes concern the proofs. The statements of the main theorems are the printed ones.

## Checks

`scripts/check.sh` builds everything from the sources, looks for open proofs and forbidden constructs in all files, and compares the axioms of all declarations in the claim map with [AUDIT.md](AUDIT.md). The one file with open proofs is `RegistryChallenge.lean`. `lake comparator --config=comparator.json` compares its declarations with the library, including all definitions that they reach. In a second run with the option `enable_nanoda` the independent checker nanoda verified the exported proofs of the four compared theorems.
