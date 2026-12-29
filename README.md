# Purely Repulsive Electrons Show the Meissner Effect and Flux Quantization in Weakly Coupled Hubbard Cells

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/MVDFT.VZSZH  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25747378  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25650132  
**Hexagon Math:** https://hexagonmath.org/2612.08798

## Abstract

Two equilibrium effects define a superconductor: magnetic-field expulsion and hc/2e flux quantization. We prove equilibrium free-energy versions of both for certain purely repulsive Hubbard crystals (U near 2) of weakly coupled multi-ring cells with tuned alternating site energies, π-flux equivalent-site hopping, and no orbital projectors. First, the static response to an axis-aligned transverse vector potential on inter-cell bonds stays uniformly positive over all perpendicular wave vectors: on large even-side cubic 3D tori at low temperature (T ≥ C/L³) with zero pair field, and at zero temperature in 2D and 3D (β → ∞, L → ∞ over even-side tori, then vanishing pair field). Second, on large even-side cubic 3D tori at zero and low temperature, the free energy has period hc/2e up to an error exponentially small in side length L, with barriers linear in L. Following Cao's December 2026 strategy, we contribute a transverse-response inequality, an exponential winding bound, and a finite-flux barrier bound.

## Lean 4 Verification

Lean 4 checked the proofs of Theorems 1.1–1.5 and Theorem 6.2 (numbered Theorem 11.1 in versions 1–2 and in `lean/README.md`) using only Lean's three standard axioms, with no outside results assumed. `lake comparator` compared four statements — Theorem 1.1, the two parts of Theorem 1.2 separately, and Theorems 1.3–1.5 together — and `nanoda 0.4.32` independently checked those four proofs. Theorem 6.2 (Theorem 11.1 in `lean/README.md`), Proposition 5.1 (Proposition 9.1 in `lean/README.md`), and the free-energy symmetries of Lemma 6.1 (Lemma 10.1 in `lean/README.md`) are proved in the library outside this comparison.

Lean proves the bound on the response defined by the second derivative of the free energy. The identification of this response with the coefficient relating the mean electric current to the vector potential in London's equation remains outside Lean. See [the statements and their scope](lean/README.md).

Lean 4 source: https://github.com/david44hello/paper_meissner_flux_repulsive_hubbard/tree/main/lean

Theorem numbers in this README follow version 3 of the paper; `lean/README.md` and `lean/CLAIM_MAP.tsv` retain version 1 numbering (`Theorems 1.1–1.5` and `Theorem 3.1` are unchanged; `Theorem 6.2` = `Theorem 11.1`, `Proposition 5.1` = `Proposition 9.1`, `Lemma 6.1` = `Lemma 10.1`, `Theorem B.4` = `Theorem 6.1`).

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_meissner_flux_repulsive_hubbard/

## Contents

- `paper/meissner_flux_repulsive_hubbard_v3.pdf`: the paper (v3, 55 pages).
- `paper/meissner_flux_repulsive_hubbard_v3.tex`: its LaTeX source.
- `paper/figures/fig1_meissner.pdf, paper/figures/fig2_flux.pdf, paper/figures/fig3_lattice_cell.pdf`: the figures.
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
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_meissner_flux_repulsive_hubbard/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_meissner_flux_repulsive_hubbard/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 09:35:49 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982144** (`2026-12-29 10:04:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
