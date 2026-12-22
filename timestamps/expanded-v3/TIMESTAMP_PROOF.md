# Cryptographic Timestamp Proof — paper_avkhadiev-wirths-2006-generalized-goodman (expanded-v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_avkhadiev-wirths-2006-generalized-goodman (expanded-v3)`
- **Proof Package Generated:** `2026-12-22 20:49:51 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `049559e0538be2e0accfa1812cea207f188f798b6fe1d130bcd730b65257bbfc`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 20:49:50 UTC** (signed by DigiCert, serial `0x47CB4132892B48BCF989109B99DCC2CE`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Avkhadiev_Wirths_2006_generalized_Goodman_conjecture_is_true_and_other_miscellanea_v3.pdf` | 595,572 | `da68f1da9cc3e031c1489f2afdba8df521af76538a29e48a06b5d7bf3f656925` |
| `Goel_Avkhadiev_Wirths_2006_generalized_Goodman_conjecture_is_true_and_other_miscellanea_v3.tex` | 69,513 | `9ea94e7c9459b456000aacb7860c99d21e77266f4e8a3b305fd062d8dc94bf93` |
| `Goel_Avkhadiev_Wirths_2006_generalized_Goodman_conjecture_is_true_and_other_miscellanea_v3_source.zip` | 69,150 | `73de57e16df45ac2b0426fe7c3ad1e0e4b3c1b2e20c6b6d15bab3c8692e4f774` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `049559e0538be2e0accfa1812cea207f188f798b6fe1d130bcd730b65257bbfc`) at **`2026-12-22 20:49:50 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Avkhadiev_Wirths_2006_generalized_Goodman_conjecture_is_true_and_other_miscellanea_v3.pdf.tsr` certifies `Goel_Avkhadiev_Wirths_2006_generalized_Goodman_conjecture_is_true_and_other_miscellanea_v3.pdf` (SHA-256 `da68f1da9cc3e031c1489f2afdba8df521af76538a29e48a06b5d7bf3f656925`) at **`2026-12-22 20:49:50 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `049559e0538be2e0accfa1812cea207f188f798b6fe1d130bcd730b65257bbfc`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Avkhadiev_Wirths_2006_generalized_Goodman_conjecture_is_true_and_other_miscellanea_v3.pdf.ots` certifies `Goel_Avkhadiev_Wirths_2006_generalized_Goodman_conjecture_is_true_and_other_miscellanea_v3.pdf` (SHA-256 `da68f1da9cc3e031c1489f2afdba8df521af76538a29e48a06b5d7bf3f656925`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25542663
- **GitHub:** https://github.com/david44hello/paper_avkhadiev-wirths-2006-generalized-goodman/tree/expanded-v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25542663`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_avkhadiev-wirths-2006-generalized-goodman/tree/expanded-v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_avkhadiev-wirths-2006-generalized-goodman`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_avkhadiev-wirths-2006-generalized-goodman (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Avkhadiev_Wirths_2006_generalized_Goodman_conjecture_is_true_and_other_miscellanea_v3.pdf` and `Goel_Avkhadiev_Wirths_2006_generalized_Goodman_conjecture_is_true_and_other_miscellanea_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
