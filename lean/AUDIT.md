# Kernel axiom audit

Lean reported dependencies for 59 distinct declarations in 37 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MeissnerFlux.Barrier.double_comm_le` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.Barrier.gain_engine` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.Barrier.mean_field_ge` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.Exc.IsShift.hamTwist_eq` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.Exc.exists_shift` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.Exc.hamTwist_conj` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.IR.cell_split` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.IR.dbl_mean_le` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.IR.energy_split` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.IR.weight_le` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.IsMirrorMap.cellHam_eq` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.IsMirrorMap.hop_eq` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.IsMirrorMap.pairField_eq` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.OneScale.IsCalm.lower` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.OneScale.IsCalm.upper` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.OneScale.beff_eq` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.OneScale.exists_spin_state` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.OneScale.weight_match` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.Src.QL.evo` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.Src.field_bound` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.Src.infrared_fourier` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.Survive.order_survives` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.Win.commute_cutC` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.Win.commute_pairSourceAt` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.Win.commute_pairSourceAt_conj` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.Win.norm_hopV_sub_le` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.Win.norm_pairSourceAt_le` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.Zlim_le_zero` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.Zlim_lines_le` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.barrier` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.chessboard` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.example_goodCell` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.example_loopSystem` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.excited_le` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.exists_goodCell` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.exists_mirror` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.exists_mirror_signs` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.exists_ringData` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.exists_sources` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.fluxEnergy_symmetries` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.fluxRatio_doubling` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.freeEnergyAt_sub_le_trial` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.gibbs_planeTwist_sub_le` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.infrared_sum` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.infrared_sum_twist` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.long_range_order` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.odd_mean_le` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.one_scale` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.partitionGen_le_zero` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.proposition_9_1` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.spin_gaussian_domination` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.spin_order` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.theorem_11_1` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.theorem_1_2_a` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.theorem_1_2_b` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.theorem_1_3_1_4_1_5` | 5, 6, 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.torusMean_xyWeight_lt` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MeissnerFlux.twist_upper` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
