# The Avkhadiev-Wirths (2006) generalized Goodman conjecture is true

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v4  
**Permanent record:** https://mathpreprints.org/CHTKA.KDNFE  
**Preprint (Zenodo, latest version):** [https://doi.org/10.5281/zenodo.24570830](https://doi.org/10.5281/zenodo.24570830)  
**Preprint (Zenodo, v4):** [https://doi.org/10.5281/zenodo.25531479](https://doi.org/10.5281/zenodo.25531479)  
**Preprint (Zenodo, v2.81):** [https://doi.org/10.5281/zenodo.25463005](https://doi.org/10.5281/zenodo.25463005)  
**Preprint (Zenodo, v2.80):** [https://doi.org/10.5281/zenodo.24574005](https://doi.org/10.5281/zenodo.24574005) · **v2.70:** [https://doi.org/10.5281/zenodo.24570831](https://doi.org/10.5281/zenodo.24570831)  
**Expanded version (with further results), v3:** [https://hexagonmath.org/2611.01146](https://hexagonmath.org/2611.01146) · [https://mathpreprints.org/WSZHC.DHFMQ](https://mathpreprints.org/WSZHC.DHFMQ) · [https://doi.org/10.5281/zenodo.25542663](https://doi.org/10.5281/zenodo.25542663)  
**Lean 4 Formalization (tag `v2.71`):** [https://github.com/david44hello/paper_avkhadiev-wirths-2006-generalized-goodman/tree/v2.71/lean](https://github.com/david44hello/paper_avkhadiev-wirths-2006-generalized-goodman/tree/v2.71/lean)  
**Palomar Registration (8 selected statements on tag `v2.71`):** [https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000143&version=1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000143&version=1)  
**Cryptographic Timestamps:** [https://github.com/david44hello/paper_avkhadiev-wirths-2006-generalized-goodman/tree/main/timestamps](https://github.com/david44hello/paper_avkhadiev-wirths-2006-generalized-goodman/tree/main/timestamps)

## Summary

Let f be meromorphic and one-to-one in the unit disk, with a simple pole at a point p in (0, 1), f(0) = 0, and f'(0) = 1. Its Taylor coefficients a_n at the origin satisfy the sharp bound |a_n| <= A_n(p) = (1 - p^(2n)) / ((1 - p^2) p^(n-1)). Let h be a holomorphic self-map of the disk with h(0) = 0. In 2006 Avkhadiev and Wirths conjectured that the Taylor coefficients of f o h satisfy the same bound for every n and every p (the generalized Goodman conjecture). We prove this bound for every n and every p, with equality for n >= 2 only when f(z) = z / ((1 - p z)(1 - z / p)) and h is a rotation. As a consequence, we prove two conjectures of Avkhadiev and Wirths (2008) giving sharp bounds for the derivatives of a meromorphic map from the disk, or from a convex domain, into a simply connected domain of the sphere.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_avkhadiev-wirths-2006-generalized-goodman/tree/v2.71/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-11-29-000143` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000143&version=1 registers 8 selected statements, for Theorems 1 and 3 only, on tag https://github.com/david44hello/paper_avkhadiev-wirths-2006-generalized-goodman/tree/v2.71/lean ). 187 of 214 checked statements are proved unconditionally (including Lemmas 4 and 5 and the sharpness in Theorem 3), and 27 (including Theorem 1, Theorem 2, the bounds in Theorem 3, Lemma 6, Proposition 7, and Lemma 8) are proved from five cited results (Robertson's inequality from de Branges (1985), the equality case of Bieberbach's second-coefficient bound from Bieberbach (1916) and Beliaev (2019, Theorem 3.3), the Marx–Strohhäcker theorem from Marx (1933) and Strohhäcker (1933), the planar Riemann mapping theorem from Rudin (1987, Theorem 14.8), and, for one statement in the outline of the proof, the coefficient bound of de Branges (1985)) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Of these 27 statements, one takes the coefficient bounds in Lemma 8 as its input.

## Contents

- `paper/Goel_Avkhadiev_Wirths_2006_generalized_Goodman_conjecture_is_true_v4.pdf` — Focused preprint (v4, 11 pages).
- `paper/Goel_Avkhadiev_Wirths_2006_generalized_Goodman_conjecture_is_true_v4.tex` and `paper/fig/` — Complete LaTeX source and figures.
- `paper/expanded/` — Expanded version (v3, 19 pages): `Goel_Avkhadiev_Wirths_2006_generalized_Goodman_conjecture_is_true_and_other_miscellanea_v3.pdf` and its LaTeX source `Goel_Avkhadiev_Wirths_2006_generalized_Goodman_conjecture_is_true_and_other_miscellanea_v3.tex`. The Lean statements cover its Sections 1–5, not Sections 6–9.
- `lean/` — Lean 4 formalization (unchanged from tag `v2.71`). See `lean/README.md` for details and verification instructions.
- `comparator/` — Independent Lean challenge statements and comparator configuration checking `lean/` (unchanged from tag `v2.71`).
- `SHA256SUMS` — SHA-256 checksums of all release files on this commit.

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Lean 4 formalization and comparator code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2.81`** — [`timestamps/v2.81/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_avkhadiev-wirths-2006-generalized-goodman/blob/main/timestamps/v2.81/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2.81/SHA256SUMS.txt`](https://github.com/david44hello/paper_avkhadiev-wirths-2006-generalized-goodman/blob/main/timestamps/v2.81/SHA256SUMS.txt) (92 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 21:07:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980983** (`2026-12-20 21:32:39 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_avkhadiev-wirths-2006-generalized-goodman/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_avkhadiev-wirths-2006-generalized-goodman/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 16:15:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981196** (`2026-12-22 17:27:13 UTC`)
- **`expanded-v3`** — [`timestamps/expanded-v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_avkhadiev-wirths-2006-generalized-goodman/blob/main/timestamps/expanded-v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_avkhadiev-wirths-2006-generalized-goodman/blob/main/timestamps/expanded-v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:49:50 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
