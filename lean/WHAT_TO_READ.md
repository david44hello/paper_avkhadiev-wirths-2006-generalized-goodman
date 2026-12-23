# What to read

This guide explains what the Lean files prove about *The Avkhadiev–Wirths (2006) generalized Goodman conjecture is true* and where to look.

## The short version

1. `RegistryChallenge.lean` has all definitions and the eleven theorems with open proofs. It imports Mathlib only.
2. The library has the same definitions in `Goodman/Defs.lean`, `Goodman/Geometry.lean` and `Goodman/SharpModels.lean`.
3. The folder `Goodman/Paper/` has the theorems with their proofs. The other files of the library have the steps.

To trust the result, read `RegistryChallenge.lean`. Lean checks the rest.

## The definitions

- **The sphere.** `Sphere` is $\mathbb C\cup\{\infty\}$. `finitePart` is the identity on $\mathbb C$, and `fromRecip z` is $1/z$ with $1/0=\infty$. `SphereHolomorphicOn F U` says that near each point of U the map F is a holomorphic function g or $1/g$. These are the meromorphic functions, together with the constant $\infty$.
- **The classes.** `IsM p F` is the class $\mathcal M(p)$: F is one-to-one and meromorphic in the disk, has a simple pole at p, and $F(0)=0$, $F'(0)=1$. That p is the only pole follows, because F is one-to-one. `IsSchwarz h` is a Schwarz function (holomorphic, $|h|<1$ in the disk, $h(0)=0$), and `IsWeight e` is a holomorphic function with $|e|\le1$.
- **The numbers.** `coeff n g` is $[z^n]g=g^{(n)}(0)/n!$. `A p n` is $A_n(p)$ as the sum $p^{1-n}\sum_{j<n}p^{2j}$, so $A_n(1)=n$. `D p r n` is $D_n(p,r)$. `extremal p` is $f_p$.
- **The geometry.** `IsTarget U` is a simply connected domain of the sphere with at least two points outside, and `IsSource Ω` a simply connected plane domain other than $\mathbb C$. A `CenteredChart U w` is a conformal map of the disk onto U that takes 0 to w, together with its inverse. `radius U w` is the conformal radius $R(w,U)$. `hypDistanceFrom U w v` is the hyperbolic distance (curvature −4). `poleParam U w` is the number $p=\tanh\delta_U(w,\infty)$, and 1 if $\infty\notin U$. `derivativeRatio` is $R_s^n|G^{(n)}(x)|/(n!\,R_t)$.
- **Are these numbers well defined?** `radius` and `hypDistanceFrom` take one chart, and they would be 0 if there were none. `radius_poleParam_wellDefined` says that the domains here have a chart at each of their finite points, and that every such chart gives the same radius and the same p.

## The theorems and their conditions

| Paper | Lean | Conditions to know |
| --- | --- | --- |
| Conjecture 1 | `unweighted_goodman` | $0<p<1$ and $n\ge1$ |
| Theorem 1 | `theorem_one_bound` | the same, with the factor e |
| | `theorem_one_higher_equality`, `theorem_one_first_equality` | $e=1$, for $n\ge2$ and for $n=1$. `EqOn f (extremal p) disk` is $f=f_p$ on the disk |
| Theorem 2 | `theorem_two_bound`, `theorem_two_equality` | $\infty\in U$, G is a holomorphic map of the disk into U, and $G(0)=w$ is finite. The bound is for $n\ge1$, the equality case for $n\ge2$. The segment has positive length |
| Theorem 3 (a) | `theorem_three_disk` | G is a holomorphic map of the disk into U, $n\ge2$ and $G(x)=w$ finite. The case $\infty\notin U$ is included, with $p=1$ |
| Theorem 3 (b) | `theorem_three_convex` | the same, for a convex domain other than $\mathbb C$ |
| Theorem 3, sharp | `theorem_three_disk_extremal`, `theorem_three_convex_extremal` | $0<p\le1$. The target is $f_p(\mathbb D)$, and its parameter at 0 is p. In (b) the source is the half-plane $\mathrm{Re}\,z<\frac12$ |

## How the proofs go

1. **The paper's own steps.** Lemma 4 (`Transfer.lean`) turns the composition with h into a bounded factor E. Lemma 5 (`Slit*.lean`) is Jenkins' slit map, whose coefficients of $z,z^2,\dots$ are positive. Lemma 6 (`Product.lean`) bounds the coefficients of FE by Robertson's inequality. Proposition 7 (`Deficit.lean`) and Theorem 1 (`Paper/Coefficients.lean`, `Rigidity.lean`) follow. Theorem 2 is in `GeometricTheorem.lean` and `SegmentGeometry.lean`, Theorem 3 in `DiskDerivative.lean` and `ConvexDerivative.lean`, and the extremal maps in `DiskModels.lean` and `HalfPlaneModel.lean`.
2. **Robertson's inequality (`Planar/MilinProof.lean`, `Planar/RobertsonFromMilin.lean`).** Milin's inequality says that a certain sum E(f) over the logarithmic coefficients of a function f in $\mathcal S$ is at most 0. De Branges gives the terms of this sum weights that depend on a time t.
   - **One step.** Let $g_1,g_2$ be in $\mathcal S$ and $e^{t_1}g_1(\mathbb D)\subseteq e^{t_2}g_2(\mathbb D)$ with $0\le t_1<t_2\le t_1+\frac1{10}$. Then $E(g_1,t_1)\le E(g_2,t_2)+M(t_2-t_1)^2$, with M independent of the functions. This estimate is from PaperLib (`External/PaperLib/.../SubordinationStep.lean`). It uses the inequality of Askey and Gasper.
   - **Many steps (`Planar/Chain.lean`).** A bounded f is written as $e^Tw$ with a one-to-one self-map w of the disk. If $w(\mathbb D)$ is not the disk, there is a slightly larger image $k(\mathbb D)$ in the disk (`exists_small_step`). It comes from the Riemann mapping theorem and a domain between $w(\mathbb D)$ and the disk (`Planar/Gap.lean`). A supremum over all such maps, with Montel's theorem, leads from w to the identity, where E is at most 0. So the proof needs neither Loewner chains nor Loewner's differential equation. Every f in $\mathcal S$ is a limit of bounded functions.
   - **From Milin to Robertson.** An odd function in $\mathcal S$ is the square root transform of a function in $\mathcal S$ (`Planar/SquareDescent.lean`). The Lebedev–Milin inequality, from PaperLib, gives Robertson's inequality.
3. **The equality case $|a_2|=2$ (`Planar/SecondCoefficient.lean`).** It follows from Gronwall's area theorem (`PlaneDegree/AreaTheorem.lean`), applied to the reciprocal of the odd square root. The area theorem is proved with winding numbers and the integral of the Jacobian. Three files of this proof are from the public library https://github.com/openai/math.
4. **The theorem of Marx and Strohhäcker (`Planar/ConvexTwoPoint.lean`, `Planar/MarxStrohhacker.lean`).** A direct proof from an inequality for two points of a convex domain.
5. **The planar Riemann mapping theorem (`Planar/RiemannMapping.lean`, `Planar/SimplyConnected.lean`).** The classical proof with an extremal problem, Montel's theorem and Hurwitz's theorem. On a simply connected domain a holomorphic function without zeros has a holomorphic square root, because it has a continuous logarithm. `Planar/NoHoles.lean` has the version for domains without holes, by Dixon's proof of Cauchy's theorem. Step 2 uses it.

`Planar/Inputs.lean` lists the four theorems of others in the form in which the proofs use them. Some lemmas of the library, for example `product_of_robertson`, are still written as implications from such a theorem. The theorems in `Goodman/Paper/` apply them to the proofs in `Planar/Inputs.lean`.

## What is not covered

- **The introduction:** the earlier results of other authors on special cases, and Figure 1.
- **Section 6:** it mentions further results of the expanded version of the paper (doi:10.5281/zenodo.24570827). They are not formalized.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
