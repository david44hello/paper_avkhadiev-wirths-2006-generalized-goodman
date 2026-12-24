# Kernel axiom audit

Lean reported dependencies for 28 distinct declarations in 28 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Goodman.A_closed` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.D_closed` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.Planar.milin_inequality` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.PlaneDegree.area_theorem` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.base_coefficient_bound` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.base_equality` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.bieberbachSecondRigidity` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.bieberbach_bound_from_robertson` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.lemma_eight` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.lemma_five` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.lemma_four` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.lemma_six` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.marxStrohhacker` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.planarRiemannMapping` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.proposition_seven` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.radius_poleParam_wellDefined` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.robertson` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.rogosinski_weighted` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.theorem_one_bound` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.theorem_one_first_equality` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.theorem_one_higher_equality` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.theorem_three_convex` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.theorem_three_convex_extremal` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.theorem_three_disk` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.theorem_three_disk_extremal` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.theorem_two_bound` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.theorem_two_equality` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Goodman.unweighted_goodman` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
