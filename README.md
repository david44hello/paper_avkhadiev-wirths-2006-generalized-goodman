# The Avkhadiev–Wirths (2006) generalized Goodman conjecture is true

Lean 4 formalization of the paper with this title by Dave Goel ([doi:10.5281/zenodo.24570830](https://doi.org/10.5281/zenodo.24570830)).

Let $`f`$ be meromorphic and one-to-one in the unit disk, with a simple pole at a point $`p\in(0,1)`$, $`f(0)=0`$ and $`f'(0)=1`$. Its Taylor coefficients at the origin satisfy $`|a_n|\le A_n(p)=\frac{1-p^{2n}}{(1-p^2)\,p^{n-1}}`$. This was Goodman's conjecture. In 2006 F. G. Avkhadiev and K.-J. Wirths conjectured that the coefficients of $`f\circ h`$ satisfy the same bound for every holomorphic self-map $`h`$ of the disk with $`h(0)=0`$, the *generalized Goodman conjecture*. The paper proves it for every $`n`$ and every $`p`$.

## What is compared

[`lean/RegistryChallenge.lean`](lean/RegistryChallenge.lean) has the definitions and eleven theorems. It imports Mathlib only. The library in `lean/Goodman/` proves them, and [`lean/RegistrySolution.lean`](lean/RegistrySolution.lean) collects them. $`\mathcal M(p)`$ is the class of the functions $`f`$ above, $`[z^n]`$ is the Taylor coefficient at 0, and $`f_p(z)=\frac{z}{(1-pz)(1-z/p)}`$.

| Paper | Lean | Result | Hypotheses |
| --- | --- | --- | --- |
| Conjecture 1 | `unweighted_goodman` | $`\lvert[z^n]f(h(z))\rvert\le A_n(p)`$ for all $`f\in\mathcal M(p)`$, all $`h`$ and all $`n\ge1`$ | none |
| Theorem 1 | `theorem_one_bound` | the same bound for $`e(z)f(h(z))`$ with a holomorphic factor $`\lvert e\rvert\le1`$ | none |
| | `theorem_one_higher_equality` | for $`e=1`$ and $`n\ge2`$ equality holds if and only if $`f=f_p`$ and $`h`$ is a rotation | none |
| | `theorem_one_first_equality` | for $`e=1`$ and $`n=1`$ equality holds if and only if $`h`$ is a rotation | none |
| Theorem 2 | `theorem_two_bound` | the geometric form, for holomorphic maps of the disk into a simply connected domain of the sphere that contains $`\infty`$ and leaves out at least two points | none |
| | `theorem_two_equality` | equality for $`n\ge2`$ if and only if the map is one-to-one onto the domain and the complement of the domain is a segment on a line through the value at 0 | none |
| Theorem 3 | `theorem_three_disk` | (a) the bound for the $`n`$-th derivative, $`n\ge2`$, at any point where the map is finite, for maps of the disk | none |
| | `theorem_three_convex` | (b) the same for maps of a convex domain other than the plane | none |
| | `theorem_three_disk_extremal`, `theorem_three_convex_extremal` | both bounds are sharp, and one map attains equality for all $`n\ge2`$ | none |
| definitions in Section 1 | `radius_poleParam_wellDefined` | the conformal radius and the parameter $`p`$ of a domain at a finite point do not depend on the choice of the conformal map that takes 0 to this point, and $`0<p<1`$ if the domain contains $`\infty`$ | none |

Theorem 3 proves two conjectures of Avkhadiev and Wirths from 2008.

**Nothing is assumed.** The paper uses four theorems of others. All four are proved in the library:

- **Robertson's inequality** for odd univalent functions. This is the deep one: L. de Branges proved it in 1985, and the bound $`\lvert a_n\rvert\le n`$ of the Bieberbach conjecture follows from it. The Lean proof goes through Milin's inequality. The estimate for one small step of a growing family of domains and the Lebedev–Milin inequality are from the public library [PaperLib](https://github.com/google-deepmind/formal-papers). The argument that joins the steps and the passage to Robertson's inequality were written for this proof.
- **The equality case of Bieberbach's inequality** $`\lvert a_2\rvert\le2`$, from the area theorem.
- **The theorem of Marx and Strohhäcker** on convex univalent functions.
- **The planar Riemann mapping theorem** for simply connected domains other than the whole plane.

The library also proves the other numbered results of the paper, Lemmas 4, 5, 6 and 8 and Proposition 7.

The guide in the folder [`lean`](lean/README.md) explains the definitions and how the proofs go.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`. The files in `lean/Goodman/External/` and three files in `lean/Goodman/PlaneDegree/` are from public libraries; see `NOTICE`.
