# Cryptographic Timestamp Proof — paper_aldous-fill-cover-time-conjecture (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_aldous-fill-cover-time-conjecture (v3)`
- **Proof Package Generated:** `2026-12-23 04:13:01 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `568b6a11db33d036df24b18787ceaa95fe535876cfdcbfec6a9dcee12b757664`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:12:59 UTC** (signed by DigiCert, serial `0x5AB550D9CB507E954E7FC369496F988F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:13 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Aldous_Fill_Cover_Time_Conjecture_v3_frozen.pdf` | 891,733 | `13683faac41f33345533b2c13701b21bed289cf7e31c44a88d423b90fc6a7cc1` |
| `Goel_Aldous_Fill_Cover_Time_Conjecture_v3.tex` | 154,775 | `a2c7010905ca3ca11d5ff9e00d54aae16d6f1e12b95645ab33184ed25e91de50` |
| `Goel_Aldous_Fill_Cover_Time_Conjecture_v3_source.zip` | 47,548 | `c24f9f199e21d6e6ad94a845733aef9076762e3556cfe07cfec95b273a4cdf80` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `568b6a11db33d036df24b18787ceaa95fe535876cfdcbfec6a9dcee12b757664`) at **`2026-12-23 04:12:59 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Aldous_Fill_Cover_Time_Conjecture_v3_frozen.pdf.tsr` certifies `Goel_Aldous_Fill_Cover_Time_Conjecture_v3_frozen.pdf` (SHA-256 `13683faac41f33345533b2c13701b21bed289cf7e31c44a88d423b90fc6a7cc1`) at **`2026-12-23 04:12:59 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `568b6a11db33d036df24b18787ceaa95fe535876cfdcbfec6a9dcee12b757664`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:13 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Aldous_Fill_Cover_Time_Conjecture_v3_frozen.pdf.ots` certifies `Goel_Aldous_Fill_Cover_Time_Conjecture_v3_frozen.pdf` (SHA-256 `13683faac41f33345533b2c13701b21bed289cf7e31c44a88d423b90fc6a7cc1`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:13 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551208
- **GitHub:** https://github.com/david44hello/paper_aldous-fill-cover-time-conjecture/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551208`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_aldous-fill-cover-time-conjecture/tree/v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_aldous-fill-cover-time-conjecture`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Aldous_Fill_Cover_Time_Conjecture_v3_frozen.pdf` and `Goel_Aldous_Fill_Cover_Time_Conjecture_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
