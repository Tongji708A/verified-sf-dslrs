# [Preliminary Work] `verified-sf-dslrs`: A Preliminary Analysis of `DSLRS` — Decryption-Share Verification, Specification Gaps, and a Candidate Repair

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, threat-model interpretations, and benchmark figures remain preliminary; the C11 measurements run on our own local reimplementation rather than the authors' Python script, and the Lean 4.31.0 modules check simplified algebraic and finite-list lemmas rather than the full cryptographic protocol. Corrections and feedback from the original authors and the community are welcome via GitHub issues.

> [!NOTE]
> **`"AS IS"` Disclaimer & Original Authors' Rights Notice**
> 1. **Preliminary Academic Research (`"AS IS"`)**: This repository provides an unrefereed preliminary working draft ([`paper/main.pdf`](paper/main.pdf)), a standalone 256-bit `secp256k1` C11 evaluation harness ([`experiments/sf_dslrs_eval.c`](experiments/sf_dslrs_eval.c)), a direct spot-check script for the unmodified official Python prototype ([`experiments/official_code_spotcheck.py`](experiments/official_code_spotcheck.py)), and 28 zero-`sorry` Lean 4.31.0 algebraic and list lemmas ([`VerifiedSFDSLRS/`](VerifiedSFDSLRS/)). Everything in this repository is released strictly **"AS IS"**, without warranty of any kind, solely for non-commercial academic discussion.
> 2. **Original Authors' Rights**: All intellectual property, authorship, and academic credit for **DSLRS** (*Deanonymizable Scoped Linkable Ring Signatures*, `arXiv:2605.11715v2`, and official Python repository `montassar-isbored/DSLRS-simple`) belong exclusively to its original authors (**Montassar Naghmouchi** and **Maryline Laurent**, SAMOVAR, Télécom SudParis, Institut Polytechnique de Paris).

---

## Overview

Naghmouchi and Laurent (`arXiv:2605.11715v2`) introduced **DSLRS**, combining scoped linkable ring signatures with embedded $k$-of-$N$ threshold ElGamal deanonymization for clinical-trial consent management, accompanied by an open-source Python benchmark prototype (`DSLRS-simple`). As the authors note in Section 3.4 and their data-availability section, DSLRS trades linear $\mathcal{O}(n)$ signature size for embedded $\mathcal{O}(k)$ opening, and `DSLRS-simple` is a lightweight benchmark implementation.

Following a skeptical second review of our initial December 2026 draft against `arXiv:2605.11715v2` and `DSLRS.py`, this repository separates **one confirmed protocol-level vulnerability** (decomposed into targeted framing `ATK-1a` and blind output corruption `ATK-1b` under Section 3.1's $c < k - 1$ corrupt-opener model) from **narrower prototype, workflow-sketch, and proof-reduction gaps**, withdraws an erroneous single-record consent self-revocation claim (`ATK-3a`), and evaluates a candidate hardened variant (**`SF-DSLRS`**).

---

## Summary of Claims After Second Review

| Claim | Status after second review | True scope |
| :--- | :---: | :--- |
| **`ATK-1a`** (Single-opener targeted framing) | **`CONFIRMED`** *(preconditions clarified)* | Section 3.1 (`arXiv:2605.11715v2`, line 126) allows $c < k - 1$ corrupt opener nodes, and Theorem 1 invokes this threat model for accountability. However, `Setup` (Section 3.3) omits per-node public verification keys $P_{\mathrm{net}\text{-}j}$ from $PP$, and `Deanonymize` (Algorithm 4; `DSLRS.py` lines 204–233) runs unverified Lagrange interpolation. One corrupt respondent ($c = 1$) can output any chosen registered key $P_v^\star \in \mathbb{L}$ **provided that respondent knows $P_s$** — either non-adaptively (when the corrupt opener itself signed or colluded with the signer) or adaptively in Section 5.2's sequential on-chain share submission (line 525, after reading $k - 1$ honest shares posted on the ledger). Under simultaneous blind share submission on an unknown third-party signature, $c = 1$ cannot target a specific $P_v^\star$. Note also that Corollary 3's formal game in Section 4 modeled only a dishonest signer under honest decryption shares. |
| **`ATK-1b`** (Single-opener blind output corruption) | **`CONFIRMED`** *(game scope clarified)* | Under the same missing share-verification gap in `Setup` and `Deanonymize`, a single corrupt respondent ($c = 1 < k - 1$) without knowledge of $P_s$ or prior shares can shift $D'_{j^\star} = D_{j^\star} + \delta G$ ($\delta \in \mathbb{Z}_q^\ast$), causing Algorithm 4 to output $P_s - (\lambda_{j^\star}\delta) G \neq P_s$ (outside $\mathbb{L}$ with probability $\ge 1 - (K - 1)/(q - 1)$) without identifying the faulty node. As above, Lemma 6's formal game in Section 4 modeled only a dishonest signer under honest $\{D_j\}$. |
| **`ATK-2a` / `Obs-2a`** (Sub-ring rejection in `DSLRS.py`) | **`OVERSTATED`** *(narrowed to Python prototype bug)* | **Does not affect the paper's specification or Lemma 1.** Algorithms 1–2 in the paper specify subset inclusion $L \subseteq \mathbb{L}$ ($n_{\min} \le n \le K$), under which proper sub-rings verify. Only `DSLRS.py` (lines 16, 88, 145, 277) and `benchmark.py` check list membership `L not in PP.L_registry` against `[P_keys]`, where the authors explicitly noted on `DSLRS.py` line 275 that their demo fixed `n = K`. |
| **`ATK-2b` / `Obs-2b`** (Duplicate list entries & appended signer position) | **`OVERSTATED`** *(narrowed to list-encoding & ordering detail)* | Table 2 defines $L = \{P_1, \dots, P_n\}$ as a set, whereas Algorithm 2 checks `length(L) >= n_min` and $L \subseteq \mathbb{L}$ on an indexed sequence without explicit pairwise deduplication (while `DSLRS.py`'s default `L_registry` rejects `[P_s]*n`). Because the *signer* chooses $L$, duplicate keys do not expose an honest signer, though a non-conforming client could satisfy `n_min` with one key. Separately, Section 5.2 (line 520) and `DSLRS.py` (line 275) suggest appending $P_s$ to $n - 1$ sampled keys; because Algorithm 1 preserves list order, omitting sorting or shuffling places the signer at index $n$. |
| **`ATK-2c` / `Obs-2c`** (Unreduced scalars & unframed hashing in `DSLRS.py`) | **`OVERSTATED`** *(narrowed to prototype input validation)* | **Does not break Lemma 3**, which claims standard EUF-CMA on fresh `(m*, SID*, L*)` rather than strong unforgeability. In `DSLRS.py`, `verify` omits curve checks on `(I_scope, C_1, C_2)` (which *are* present in Paper Algorithm 2 line 229), uses unframed string concatenation in SHA-256, and accepts unbounded Python integers `x_i + q` and `z_i + q` (whereas `ch_0 + q` is rejected at line 179 against the reduced hash). |
| **`ATK-3a`** (Single-record zero-key consent self-revocation) | **`REFUTED`** *(withdrawn)* | **Withdrawn.** In Section 5.2 (`arXiv:2605.11715v2`, line 523), pure revocation verifies the literal string `'REV'` (which a signature on $m_1 \neq \text{'REV'}$ fails), whereas the consent-update path marks the old record `REVOKED` and immediately writes the submitted $(m', \sigma')$ as `VALID` (leaving consent $m_1$ active even if re-submitted). |
| **`ATK-3b` / `Obs-3b`** (Historical consent update replay) | **`OVERSTATED`** *(narrowed to Section 5.2 workflow sketch omission)* | Section 5.2 (line 523) is a high-level 12-line workflow sketch (no smart-contract code exists in `DSLRS-simple`) that authorizes consent replacement via symmetric `Link == 1` without specifying consumed-record deduplication or sequence numbers. Without such state tracking, an archived $(m_1, \sigma_1)$ links against a newer $(m_2, \sigma_2)$ in the same `SID`. |
| **`ATK-3c` / `Obs-3c`** (Historical `'REV'` replay after re-consent) | **`OVERSTATED`** *(narrowed to Section 5.2 workflow sketch omission)* | Same Section 5.2 `Link`-only replay omission as `Obs-3b`, and additionally presupposes that post-revocation re-consent within the same project scope `SID` is permitted (a transition not specified in Section 5.2). |
| **`ATK-4a` / `Obs-4a`** (Appendix A.5 key-image identity & late $H_p$ programming) | **`OVERSTATED`** *(narrowed to proof-sketch flaw; unlinkability intact)* | In Appendix A.5 (lines 680–696), programming $H_p(P_u \parallel \mathsf{SID}_1^\ast) = B$ and $H_p(P_v \parallel \mathsf{SID}_1^\ast) = x^{-1} Z$ after learning-phase queries fails if $\mathcal{A}$ already queried $H_p$, and causes $I_{\mathrm{scope}}(P_u, \mathsf{SID}_1^\ast) = I_{\mathrm{scope}}(P_v, \mathsf{SID}_1^\ast) = abG$ on real DDH tuples (Appendix A.3 line 631 similarly omits $H_p$ programming for $O_s$). **This is a proof flaw, not an attack**: DSLRS cross-scope unlinkability holds under a two-hybrid DDH reduction without altering key-image algebra. |
| **`ATK-4b` / `Obs-4b`** (Appendix A.5 missing second DDH hybrid for `C_2`) | **`OVERSTATED`** *(narrowed to proof-sketch flaw; unlinkability intact)* | Because a challenge signature $\sigma_2$ binds both $I_{\mathrm{scope}}^{\sigma_2}$ and $C_2^{\sigma_2} = P_{j_b}^\ast + r_{\mathrm{dean}} P_{\mathrm{net}}$ to $P_{j_b}^\ast$, embedding a single DDH challenge only in $I_{\mathrm{scope}}^{\sigma_2}$ leaves $C_2^{\sigma_2}$ unblinded on random tuples $Z = cG$. Bridging to the real $b = 1$ game requires a second DDH hybrid on $(G, P_{\mathrm{net}}, C_1^{\sigma_2})$, leaving the underlying scheme's cross-scope unlinkability intact. |

---

## Candidate Variant (`SF-DSLRS`) and True Scope of Artifacts

### 1. Candidate Design (`SF-DSLRS`)

`SF-DSLRS` explores a candidate set of modifications addressing the items above:
- **Per-node verification keys & DLEQ share proofs**: Publishes Feldman share keys $P_{\mathrm{net}\text{-}j} = S_{\mathrm{net}\text{-}j} G$ in $PP$ and attaches a Chaum–Pedersen DLEQ proof $\pi_j = (c_j, s_j)$ (`101 B` per share, $+68\text{ B}$ per respondent during on-demand opening) so `Deanonymize` attributes `BLAME(\omega_j)` to malformed shares before interpolation.
- **Sorted duplicate-free sub-rings & canonical input checks**: Sorts ring keys in strict compressed-point lexicographic order $P_1 \prec \dots \prec P_n$, checks $I_{\mathrm{scope}}, C_1, C_2 \in \mathbb{G}^\ast$ and $0 \le ch_1, x_i, z_i < q$, uses length-prefixed domain-separated SHA-256 hashing, and omits redundant static $P_{\mathrm{net}} \in PP$ from $\sigma$ (`97n + 163 B` vs `97n + 196 B`, `-33 B` per signature).
- **Sequence-numbered consent payloads**: Includes monotonic `(seq, prev_digest)` fields inside signed consent payloads when modeling multi-step consent updates and re-enrollment.
- **Two-hybrid DDH reduction**: Separates ElGamal ciphertext blinding (Hybrid 1) from single-target key-image blinding (Hybrid 2) in the ROM paper proof sketch.

### 2. What the C11 Harness and Official Python Spot-Check Actually Measure

- **`experiments/sf_dslrs_eval.c` (Local C11 Reimplementation)**:
  - Implements standalone 256-bit `secp256k1` ($\mathbb{F}_p$, $\mathbb{Z}_q$, Jacobian coordinates) and SHA-256 in C11. It transcribes Algorithms 1–4 of DSLRS (plus a `mode_py` toggle emulating `DSLRS.py`'s single-list `L_registry` check and an auxiliary `q_multiple` tag emulating unbounded Python integers for `Obs-2c`) alongside candidate `SF-DSLRS`.
  - **Does not run the authors' Python code**, so C11 wall-clock timings are not comparable with the Python `ecdsa` timings in Table 3 of `arXiv:2605.11715v2`.
  - The 1,000-trial counters check deterministic algebraic consequences (e.g., Lagrange linearity once $P_s$ is recovered from $k - 1$ prior shares in `ATK-1a`, or `Link` symmetry in `Obs-3b/c`) and serve as implementation sanity checks rather than statistical experiments.
- **`experiments/official_code_spotcheck.py` (Direct Spot-Check on Unmodified `DSLRS.py`)**:
  - Imports the unmodified official `DSLRS.py` (given a local clone of `montassar-isbored/DSLRS-simple` and `python-ecdsa`) across 10 trials (`K = 8, N = 12, k = 8, n_sub = 4`), confirming `10/10` full-ring verification, `10/10` sub-ring rejection under default `L_registry`, `10/10` acceptance of `x_0 + q` and `z_0 + q` (`0/10` for `ch_0 + q`), `10/10` `Link` symmetry between older and newer records, and `10/10` single-share victim framing / random-shift corruption in `deanonymize`.

#### Local C11 Microbenchmarks (AMD Ryzen Threadripper 7960X, Clang 22.1.0 `-O3`)

Measured over 100 iterations per ring size ($n \in \{8, 16, 32\}$, $K = 32, N = 12, k = 8$) in our standalone C11 reimplementation (`experiments/benchmark_results.json`):

| Ring Size $n$ | Implementation | Sig Size (excl. shares) | `Sign` Mean / Med (ms) | `Verify` Mean / Med (ms) | `Link` Mean / Med (ms) | `ShareGen` (ms) | `Deanonymize` Mean / Med (ms) |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **$n = 8$** | `DSLRS` (local C11 transcription) | `972 B` | `3.94 / 3.93` | `3.90 / 3.89` | `7.80 / 7.79` | — (no DLEQ) | `0.38 / 0.38` *(unverified, 264 B shares)* |
| **$n = 8$** | `SF-DSLRS` (candidate, C11) | `939 B` (`-33 B`) | `3.96 / 3.96` | `3.92 / 3.91` | `7.86 / 7.85` | `0.19 / 0.19` | `2.25 / 2.24` *(8x DLEQ, 808 B shares)* |
| **$n = 16$** | `DSLRS` (local C11 transcription) | `1748 B` | `7.83 / 7.81` | `7.79 / 7.78` | `15.59 / 15.57` | — (no DLEQ) | `0.38 / 0.38` *(unverified, 264 B shares)* |
| **$n = 16$** | `SF-DSLRS` (candidate, C11) | `1715 B` (`-33 B`) | `7.89 / 7.88` | `7.85 / 7.84` | `15.70 / 15.68` | `0.19 / 0.19` | `2.24 / 2.24` *(8x DLEQ, 808 B shares)* |
| **$n = 32$** | `DSLRS` (local C11 transcription) | `3300 B` | `15.71 / 15.65` | `15.69 / 15.62` | `31.36 / 31.25` | — (no DLEQ) | `0.38 / 0.38` *(unverified, 264 B shares)* |
| **$n = 32$** | `SF-DSLRS` (candidate, C11) | `3267 B` (`-33 B`) | `15.88 / 15.79` | `15.83 / 15.74` | `31.61 / 31.50` | `0.19 / 0.19` | `2.25 / 2.24` *(8x DLEQ, 808 B shares)* |

### 3. What the Lean 4.31.0 Modules Actually Check (`VerifiedSFDSLRS/`, 28 Lemmas)

All 28 exported theorems in `VerifiedSFDSLRS/` compile with zero `sorry` and standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`). **They do not verify the full cryptographic protocol, `secp256k1` curve arithmetic, SHA-256, or Random Oracle Model reductions.** Instead, they check simplified 1-dimensional scalar equations over `ZMod q`, `List` predicates, and finite boolean transition rules. Existing Lean identifiers are kept unchanged to preserve build compatibility:

| IDs | Module | Actual Algebraic / Finite-Model Scope (and Historical Naming Notes) |
| :---: | :--- | :--- |
| `T1`–`T6` | `ATK1ThresholdFramingFalsification.lean` | Linear equations over `ZMod q`: Shamir sum cancellation (`T1`), single-term shift `lam_{j0} * (lam_{j0}^{-1} * (P_s - P_v))` (`T2`, modeling `ATK-1a` once `P_s` is known) and nonzero shift (`T3`, `ATK-1b`), plus linear two-transcript special-soundness extraction (`T4`–`T6`). |
| `T7`–`T12` | `ATK2SubringDuplicateMalleability.lean` | Finite `List` and modular-cast lemmas: `L ∈ [reg]` rejects shorter lists (`T7`, corresponding to narrowed `Obs-2a` in `DSLRS.py`), `List.replicate n P_s` satisfies element-wise membership (`T8`, narrowed `Obs-2b`), `(x + m*q : ZMod q) = x` vs injective cast on `[0, q)` (`T9`, `T11`, narrowed `Obs-2c`), `List.Pairwise (· < ·)` implies `Nodup` (`T10`), and `List.append_inj` (`T12`). |
| `T13`–`T17` | `ATK3ConsentRevocationRollback.lean` | Boolean struct predicates on `ScopedSigRecord`: **Note that `T13` (`atk3a_dslrs_link_reflexive_self_revocation`) only proves boolean reflexivity of `dslrsLink` on abstract records sharing `(sid, I_scope)` and does NOT establish single-record consent self-revocation (`ATK-3a`, which was refuted and withdrawn).** `T14`–`T15` check `dslrsLink` symmetry across distinct `msgId` values (`Obs-3b/c`), and `T16`–`T17` check `tx_old.seq ≤ st.seq` rejection in a monotonic counter struct. |
| `T18`–`T23` | `ATK4ReductionCollapseAndDualDDH.lean` | Scalar identities in `ZMod q` and `ℝ`: `a * b = x * (x^{-1} * (a * b))` (`T18`) and `(a + r_dean * s_net) - s_net * r_dean ≠ x` (`T19`) check the Appendix A.5 simulator expressions (`Obs-4a/b`, proof-level only); `T20` is multiplication commutativity, `T21` is a real-valued triangle inequality `|p0 - 1/2| ≤ ...`, `T22` checks `a * b ≠ x * alpha` when `alpha ≠ x^{-1}*(a*b)`, and `T23` solves two linear equations in `ZMod q`. |
| `T24`–`T28` | `SFDSLRSProtocolComplete.lean` | Linear ring-closure identities in `ZMod q` (`T24`), `dslrsLink` equality and scalar ratio (`T25`–`T26`), natural-number formula `(n+4)*33 + (2*n+2)*32 - ((n+3)*33 + (2*n+2)*32) = 33` (`T27`), and a conjunction wrapper (`T28`). |

---

## Revision Note (Changes from Initial December 2026 Draft)

1. **Withdrew `ATK-3a` (single-record zero-key self-revocation)**: Section 5.2 (`arXiv:2605.11715v2`, line 523) verifies `'REV'` for pure revocation and writes replacement agreements as `VALID` on updates, so a single published consent record cannot be self-revoked by a key-free observer.
2. **Corrected section numbering**: Fixed citations from non-existent "Section 6.2" to **Section 5.2** (*Dynamic Consent Management*) of `arXiv:2605.11715v2`.
3. **Narrowed `ATK-2a/b/c`, `ATK-3b/c`, and `ATK-4a/b`**: Reclassified `Obs-2a/b/c` as `DSLRS.py` prototype and list-encoding gaps (crediting the authors' `n = K` comment on `DSLRS.py` line 275 and restricting Python `int` non-canonicality to `x_i, z_i` rather than `ch_0`), reclassified `Obs-3b/c` as replay underspecification in Section 5.2's unimplemented contract sketch, and reclassified `Obs-4a/b` as Appendix A.5 reduction gaps that do not break DSLRS cross-scope unlinkability.
4. **Clarified `ATK-1a/b` preconditions and formal-game scope**: Explicitly stated the $P_s$-knowledge requirement for targeted framing (`ATK-1a`), updated the C11 `ATK-1a` check so node 0 recovers $P_s$ from $k - 1$ prior shares rather than reading a test variable, and noted that Section 4's Lemma 6 / Corollary 3 games modeled only a dishonest signer under honest decryption shares.
5. **Cleaned measurements and artifact scope labels**: Removed an uninformative SHA-256 parity `Adv^CSU` metric, added the $k \times 101\text{ B}$ opening-share size alongside the $-33\text{ B}$ signature size, added `official_code_spotcheck.py`, and labeled all C11 and Lean 4.31.0 checks at their exact reimplementation and scalar-model scope.

---

## Repository Structure & Reproducibility

```text
verified-sf-dslrs/
├── VerifiedSFDSLRS.lean                                    # Root Lean 4.31.0 library import
├── VerifiedSFDSLRS/
│   ├── ATK1ThresholdFramingFalsification.lean              # T1-T6: Scalar Lagrange shift & DLEQ extraction lemmas
│   ├── ATK2SubringDuplicateMalleability.lean               # T7-T12: Finite List membership, Pairwise Nodup & ZMod cast lemmas
│   ├── ATK3ConsentRevocationRollback.lean                  # T13-T17: Boolean Link symmetry & monotonic sequence counter lemmas
│   ├── ATK4ReductionCollapseAndDualDDH.lean                # T18-T23: Scalar Appendix A.5 identities & triangle inequality
│   ├── SFDSLRSProtocolComplete.lean                        # T24-T28: Scalar ring-closure equations & 33 B size arithmetic
│   └── Audit/Axioms.lean                                   # #print axioms check across all 28 declarations
├── paper/
│   ├── main.pdf                                            # Preliminary working paper PDF
│   ├── main.tex                                            # IEEEtran LaTeX manuscript source
│   ├── refs.bib                                            # Bibliography
│   └── figures/fig_dslrs_evaluation.pdf                    # 3-panel local C11 evaluation figure
└── experiments/
    ├── sf_dslrs_eval.c                                     # Standalone C11 256-bit secp256k1 evaluation & benchmark suite
    ├── build_c11.bat                                       # Clang C11 build & run script
    ├── benchmark_results.json                              # Local C11 check counts & 100-iteration latency results
    ├── plot_dslrs_figures.py                               # Figure generator
    ├── official_code_spotcheck.py                          # Direct spot-check script importing unmodified official DSLRS.py
    └── official_code_spotcheck.json                        # Output from 10-trial spot-check on unmodified DSLRS.py
```

- **Verify Lean 4.31.0 Lemmas**:
  ```bash
  lake build
  lake env lean VerifiedSFDSLRS/Audit/Axioms.lean
  ```
- **Reproduce Local C11 Checks & Microbenchmarks**:
  ```bat
  experiments\build_c11.bat
  ```

---

## Author & Contact

- **Hao Xu** — College of Electronic and Information Engineering, Tongji University (`hxu@tongji.edu.cn`)
