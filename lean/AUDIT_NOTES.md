# Notes on scope

## Assumptions

No file declares an axiom, and no compared theorem has a hypothesis from the literature.

**Is a step of the paper hidden in a hypothesis?** No. The conditions of the theorems are those of the paper: the class of f, the Schwarz function h, the bounded factor e, the target domain, the source domain and the range of n.

**Theorems of others that are proved here:**

| Theorem | Source in the paper | Lean |
| --- | --- | --- |
| Robertson's inequality for odd univalent functions | de Branges, Acta Math. 154 (1985), 137–152 | `robertson` |
| for functions in $\mathcal S$: $\lvert a_2\rvert=2$ only for the rotations of the Koebe function | Bieberbach 1916 | `bieberbachSecondRigidity` |
| $\mathrm{Re}(s(z)/z)>\frac12$ for normalized convex maps and $0<\lvert z\rvert<1$ | Marx 1933, Strohhäcker 1933 | `marxStrohhacker` |
| the planar Riemann mapping theorem, for simply connected domains other than $\mathbb C$ | used as known | `planarRiemannMapping` |

**The first version of this registry entry** had these four theorems as hypotheses. Now they are proved, and the hypotheses are gone. Theorem 2 and `radius_poleParam_wellDefined` are new in the registry entry.

**Implications that stay.** `base_reduction_from_schlicht` derives the bound (1) from $\lvert a_n\rvert\le n$. This is Jenkins' argument, and the paper describes it as an implication. The bound (1) itself is `base_coefficient_bound`, without a hypothesis. A few lemmas, for example `product_of_robertson`, take one of the four theorems above as a hypothesis. They are steps, and the final theorems apply them to the proofs of these theorems.

## Files from other libraries

`EXTERNAL_FILES.tsv` lists the 29 files in `Goodman/External/` and the three files in `Goodman/PlaneDegree/`: the source, the commit, how many declarations of the source file are kept, and the names of the 12 changed proofs. No statement was changed. Lean checks these files like all others. The definitions in `RegistryChallenge.lean` do not use them.

## Conventions

- **Values at infinity.** `finitePart` sends ∞ to 0. The theorems use it only near points where the map is finite: `coeff` looks at a neighborhood of 0, where $f(h(z))$ is finite, and `derivativeRatio` at a neighborhood of x, where $G(x)=w$ is finite.
- **Functions on the disk.** A function on the disk is a function on $\mathbb C$ of which only the values on the open unit disk matter. The same holds for the source domains.
- **Order of the pole.** `SimplePoleAt` asks for a simple zero of the reciprocal. For a one-to-one function this is automatic. The definition states it, as the paper does.
- **The hyperbolic distance** is defined as $\operatorname{artanh}|\varphi^{-1}(v)|$ for a point v of the domain and a conformal map φ of the disk onto it with $\varphi(0)=w$. This is the distance for curvature −4, as in the paper.
- **Two forms of $A_n$ and $D_n$.** The definitions use the sums in (1) and (3). The closed forms are `A_closed` and `D_closed`.

## Default values

Lean gives a value to every expression, for example 0 to $x/0$. The statements avoid these cases:

- **Division.** $p$ is not 0 in any theorem, and for the targets this is part of `radius_poleParam_wellDefined`. `extremal` has the value ∞ where its denominator is 0.
- **The conformal radius.** `radius` would be 0 without a conformal map. `radius_poleParam_wellDefined` says that a map exists at each finite point of the domain, and that the radius is positive. In `derivativeRatio` the denominator $n!\,R_t$ is therefore not 0.
- **artanh.** The modulus of the preimage is less than 1.
- **Derivatives.** `iteratedDeriv` is used where the function is holomorphic.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
