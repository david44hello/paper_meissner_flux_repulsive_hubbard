# Electrons That Only Repel Each Other Show the Meissner Effect and Flux Quantization in Weakly Coupled Hubbard Cells

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/MVDFT.VZSZH  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25661112  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25650132

## Abstract

Two effects define a superconductor: it expels magnetic fields, and the flux through a superconducting ring is quantized in units of hc/2e, half of the unit that single electrons would give. We prove both, as statements on equilibrium free energies, for Hubbard models whose only interaction is an on-site repulsion. The models are crystals of weakly coupled cells. The energies of the sites alternate from cell to cell, and the real hopping amplitudes between the cells have the flux π through each square of four cells. First, the static linear response to a transverse magnetic vector potential along a lattice axis, on the bonds between the cells, has a positive lower bound that is the same for all wavelengths and all large volumes. So the coefficient K in London's equation j = −KA stays positive at long wavelengths. In three dimensions this holds at low positive temperature. For the ground state, in two and three dimensions, we add a weak field that selects the phase of the pairs, and remove it after the limit of infinite volume. Second, on a three-dimensional torus that is threaded by a magnetic flux, in the ground state and at low positive temperature, the free energy has the period hc/2e and is minimal at the multiples of hc/2e, both up to an error that is exponentially small in the size of the torus, and the barriers between neighboring minima grow linearly with the size. In December 2026 Cao proved for models of this kind that electron pairs have off-diagonal long-range order and that the stiffness against an infinitesimal uniform twist is positive, and we follow his strategy for these two results. The new steps are an inequality that bounds the response at every transverse wave vector from below by the stiffness, a lower bound for the free energy at every finite flux, and a proof that single electrons that wind around the torus contribute only an exponentially small amount to the dependence on the flux.

## Lean 4 Verification

Lean 4 checked the proofs of Theorems 1.1–1.5 and 11.1 using only Lean's three standard axioms, with no outside results assumed. `lake comparator` compared four statements — Theorem 1.1, the two parts of Theorem 1.2 separately, and Theorems 1.3–1.5 together — and `nanoda 0.4.32` independently checked those four proofs. Theorem 11.1 is proved in the library outside this comparison.

Lean proves the bound on the response defined by the second derivative of the free energy. The identification of this response with the coefficient relating the mean electric current to the vector potential in London's equation remains outside Lean. See [the statements and their scope](lean/README.md).

Lean 4 source: https://github.com/david44hello/paper_meissner_flux_repulsive_hubbard/tree/main/lean

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_meissner_flux_repulsive_hubbard/

## Contents

- `paper/meissner_flux_repulsive_hubbard_v2.pdf`: the paper (v2, 50 pages).
- `paper/meissner_flux_repulsive_hubbard_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1.01`** — [`timestamps/v1.01/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_meissner_flux_repulsive_hubbard/blob/main/timestamps/v1.01/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.01/SHA256SUMS.txt`](https://github.com/david44hello/paper_meissner_flux_repulsive_hubbard/blob/main/timestamps/v1.01/SHA256SUMS.txt) (192 files: lean/) | RFC 3161 (DigiCert): `2026-12-26 14:12:31 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 14:12 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_meissner_flux_repulsive_hubbard/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_meissner_flux_repulsive_hubbard/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 07:55:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981664** (`2026-12-26 08:17:33 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_meissner_flux_repulsive_hubbard/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_meissner_flux_repulsive_hubbard/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 16:27:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981705** (`2026-12-26 16:40:57 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
