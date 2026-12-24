<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-11-29-000143](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000143&version=2).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no cited results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_avkhadiev-wirths-2006-generalized-goodman/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: the Avkhadiev–Wirths (2006) generalized Goodman conjecture is true

This folder proves Conjecture 1 and Theorems 1, 2 and 3 of the paper, and the other numbered results: Lemmas 4, 5, 6 and 8 and Proposition 7.

- **Hypotheses:** none. The theorems of others that the paper uses are proved here, too: Robertson's inequality (de Branges 1985), the equality case of Bieberbach's inequality for the second coefficient, the theorem of Marx and Strohhäcker, and the planar Riemann mapping theorem. `Goodman/Planar/Inputs.lean` lists them.
- **Files from other libraries:** the folder `Goodman/External/` and three files in `Goodman/PlaneDegree/`. [EXTERNAL_FILES.tsv](EXTERNAL_FILES.tsv) lists each file with its source, and `../NOTICE` has the licenses.

All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the eleven compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
