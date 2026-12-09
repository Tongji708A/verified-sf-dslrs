# [Preliminary Work] `verified-sf-dslrs`: Formal Falsification and Verifiable Dual-DDH Repair of Deanonymizable Scoped Linkable Ring Signatures (`DSLRS`)

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.


> [!NOTE]
> **Preliminary Work, `"AS IS"` Disclaimer & Original Authors' Rights Notice**
> 1. **Preliminary Academic Research (`"AS IS"`)**: This repository contains an **unrefereed preliminary working draft** ([`paper/main.pdf`](paper/main.pdf)), standalone 256-bit `secp256k1` C11 evaluation code ([`experiments/sf_dslrs_eval.c`](experiments/sf_dslrs_eval.c)), and **28 zero-`sorry` Lean 4.31.0 theorems** ([`VerifiedSFDSLRS/`](VerifiedSFDSLRS/)). Everything in this repository is provided strictly **"AS IS"**, without warranty of any kind, solely for non-commercial academic verification and peer discussion.
> 2. **Original Authors' Rights**: All intellectual property, authorship, and academic credit for the external **DSLRS** scheme (*Deanonymizable Scoped Linkable Ring Signatures*, `arXiv:2605.11715v2`, and official Python reference `montassar-isbored/DSLRS-simple`) belong exclusively to its original authors (**Montassar Naghmouchi** and **Maryline Laurent**, SAMOVAR, Télécom SudParis, Institut Polytechnique de Paris). This repository establishes an independent reference formal verification, empirical security audit, and preliminary repaired construction (**`SF-DSLRS`**).

---

## Problems Uncovered in `DSLRS` (`arXiv:2605.11715v2` & `DSLRS.py`) & How `SF-DSLRS` Repairs Them

We audited every algorithm, smart-contract rule, Appendix A security reduction, and official Python function in `DSLRS` over the 256-bit `secp256k1` curve ($p = 2^{256} - 2^{32} - 977$, prime subgroup order $q$). Across **1,000 Monte Carlo trials** in standalone C11 (`Clang 22.1.0 -O3 -std=c11 -Wall -Wextra -Werror` on AMD Ryzen TR 7960X), we uncovered four multi-layer protocol, smart-contract, and proof breaks (`ATK-1` through `ATK-4`) and constructed **`SF-DSLRS`** to eliminate all four while reducing every signature by **33 bytes**:

| ID | Vulnerability in `DSLRS` (`arXiv:2605.11715v2` & `DSLRS.py`) | Empirical Break Rate (`DSLRS`) | How `SF-DSLRS` Repairs It | Empirical Rate (`SF-DSLRS`) |
| :--- | :--- | :---: | :--- | :---: |
| **`ATK-1a`** | **Single-Corrupt-Opener Universal Victim Framing** (Refutes §3.1 `c < k - 1` threat model & Corollary 3 Non-Frameability): `Setup` (§3.3) omits per-node keys $P_{\mathrm{net}\text{-}j}$ and `Deanonymize` (`Alg. 4`, lines 277–284; `DSLRS.py:204–233`) runs unverified Lagrange interpolation. Just **`1` corrupt node ($c = 1 \ll k - 1 = 7$)** shifts $D'_{j^\star} = D_{j^\star} + \lambda_{j^\star}^{-1}(P_s - P_v^\star)$ to deterministically frame any innocent registered user $P_v^\star \in \mathbb{L}$. | **`1000 / 1000` (`100%` victim framed)** | Publishes Feldman DKG share keys $P_{\mathrm{net}\text{-}j} = S_{\mathrm{net}\text{-}j} G \in PP$ and attaches a non-interactive **Chaum–Pedersen DLEQ proof** $\pi_j = (c_j, s_j)$ (`101 B`) to every decryption share $D_j$, attributing `BLAME(\omega_j)` before interpolation. | **`0 / 1000` framed** (`1000 / 1000` blamed & true $P_s$ recovered) |
| **`ATK-1b`** | **Zero-Collusion Accountability Suppression** (Refutes Lemma 6 Accountability): Without knowing $P_s$, `1` corrupt node ($c = 1$) shifts $D'_{j^\star} = D_{j^\star} + \delta G$, forcing `Alg. 4` to output $P_{\mathrm{out}} \notin \mathbb{L}$ with zero blame attribution. | **`1000 / 1000` (`100%` suppressed)** | `SF-DSLRS.VerifyShare` rejects malformed $(D_j, \pi_j)$, attributes `BLAME(\omega_j)`, and reconstructs $P_s$ from any $k$ verified shares ($c \le N - k$). | **`0 / 1000` suppressed** (`1000 / 1000` blamed & opened) |
| **`ATK-2a`** | **`0%` Ad-Hoc Sub-Ring Completeness in Official `DSLRS.py`** (Refutes Lemma 1): `DSLRS.py` stores `PP.L_registry = [P_keys]` (line 277) and checks `L not in PP.L_registry` (lines 88, 145), rejecting every proper ad-hoc sub-ring $n_{\min} \le n < K$ and every ring permutation. | **`0 / 1000` (`0%` sub-ring valid)** | Validates $\{P_1,\dots,P_n\} \subseteq \mathbb{L}$ ($n_{\min} \le n \le K$) under **strict lexicographic compressed-point order** $P_1 \prec P_2 \prec \dots \prec P_n$. | **`1000 / 1000` (`100%` sub-ring valid)** |
| **`ATK-2b/c`** | **Duplicate `1`-User Ring Collapse & Unreduced-Scalar Malleability**: Paper `Alg. 1–2` omit pairwise distinctness, accepting $L_{\mathrm{dup}} = (P_s,\dots,P_s)$ (`1`-user zero-anonymity ring); neither `Alg. 2` nor `DSLRS.py` checks $0 \le ch_1, x_i, z_i < q$ (`x_0 + q` malleability) or frames hash inputs. | **`1000 / 1000` dup-ring & `1000 / 1000` malleable** | Strict ordering $P_1 \prec \dots \prec P_n$ enforces `Nodup` and hides signer slot position; `Verify` enforces $I_{\mathrm{scope}}, C_1, C_2 \in \mathbb{G}^\ast$, $0 \le ch_1, x_i, z_i < q$, and length-prefixed domain-separated hashing. | **`0 / 1000` dup-ring & `0 / 1000` malleable** |
| **`ATK-3a/b/c`** | **Zero-Key Clinical-Trial Consent Self-Revocation, Historical Rollback & Permanent `'REV'` Lockout** (§6.2, line 523): `Revoke` authenticates transitions solely via `Link == 1`. Any zero-key observer replays an older consent $(m_1, \sigma_1)$, malleates $(m_1, \sigma_1)$, or replays a past `('REV', \sigma_{\mathrm{rev}})` to revoke active consents forever. | **`1000 / 1000` on all 3 zero-key exploits** | Binds every state transition `("UPD" | "REV" | "RECONSENT")` to a **strictly monotonic per-`(SID, I_scope)` sequence counter** `seq' = seq + 1` and **predecessor transaction digest** `prev_digest = tx_digest` signed inside `SF-DSLRS`. | **`0 / 1000` unauthorized** (`1000 / 1000` owner lifecycle) |
| **`ATK-4`** | **Double Collapse of Lemma 5 (`Cross-Scope Unlinkability`) DDH Proof** (Appendix A.5, lines 672–699): Programming $H_p(P_u \parallel \mathsf{SID}_1^\ast) = B$ and $H_p(P_v \parallel \mathsf{SID}_1^\ast) = x^{-1} Z$ forces a **`100%` cross-user key-image collision** $I_{\mathrm{scope}}(P_u) = I_{\mathrm{scope}}(P_v) = abG$ on real DDH tuples (violating Lemma 4) and produces witness-mismatched $(I_{\mathrm{scope}}^{\sigma_2}, C_2^{\sigma_2})$ hybrids under known $S_{\mathrm{net}}$. | **`1000 / 1000` collision & `1000 / 1000` mismatch** | **Two-stage Dual-DDH hybrid reduction**: Game 1 replaces $C_2^{\sigma_2}$ with uniform $U \leftarrow \mathbb{G}^\ast$ under DDH on $(G, P_{\mathrm{net}}, C_1^{\sigma_2})$; Game 2 embeds DDH at the single target $(u^\star, t^\star)$ prior to learning queries while programming independent $\alpha_{i,t} G$ elsewhere. | **`0 / 1000` collision** ($\mathsf{Adv}^{\mathrm{CSU}} = 0.0170$) |

---

## What We Accomplished & 28-Theorem Lean 4.31.0 Verification Map

All **28 exported theorems** across five modular Lean 4.31.0 files compile from scratch with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` and pass `#print axioms` audit (`VerifiedSFDSLRS/Audit/Axioms.lean`) with **zero `sorry`**, **zero custom `axiom`**, and only standard Lean 4 foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

| ID | Lean 4.31.0 Declaration | Module | Formalized Mathematical Result |
| :---: | :--- | :--- | :--- |
| `T1` | `dslrs_honest_deanonymize_correct` | `ATK1ThresholdFramingFalsification.lean` | Honest $k$-of-$N$ Shamir Lagrange opening recovers $P_s$ |
| `T2` | `atk1a_single_corrupt_opener_frames_any_victim` | `ATK1ThresholdFramingFalsification.lean` | `ATK-1a`: `1` corrupt node ($c=1$) deterministically outputs arbitrary innocent $P_v$ |
| `T3` | `atk1b_single_corrupt_opener_suppresses_accountability` | `ATK1ThresholdFramingFalsification.lean` | `ATK-1b`: `1` corrupt node blindly shifts output away from $P_s$ without knowing $P_s$ |
| `T4` | `sf_dleq_completeness` | `ATK1ThresholdFramingFalsification.lean` | Completeness of `SF-DSLRS` Chaum–Pedersen DLEQ share proofs |
| `T5` | `sf_dleq_special_soundness_extraction` | `ATK1ThresholdFramingFalsification.lean` | 2-transcript DLEQ special soundness extracts $\mathrm{sk}_j$ and uniquely pins $D_j = \mathrm{sk}_j r_{\mathrm{dean}}$ |
| `T6` | `sf_verifiable_deanonymize_unframeable` | `ATK1ThresholdFramingFalsification.lean` | DLEQ-verified `SF-DSLRS.Deanonymize` uniquely outputs $P_s$ and never frames $P_v \neq P_s$ |
| `T7` | `atk2a_dslrs_py_rejects_every_proper_subring` | `ATK2SubringDuplicateMalleability.lean` | `ATK-2a`: `DSLRS.py` (`L ∈ [reg]`) rejects 100% of proper sub-rings $|L| < |\mathrm{reg}|$ |
| `T8` | `atk2b_dslrs_paper_accepts_singleton_duplicate_ring` | `ATK2SubringDuplicateMalleability.lean` | `ATK-2b`: Paper `Alg. 1–2` accept $n$-fold duplicate `1`-user ring `List.replicate n P_s` |
| `T9` | `atk2c_unbounded_scalar_malleability_collision` | `ATK2SubringDuplicateMalleability.lean` | `ATK-2c`: Unreduced integer $x + m q \neq x$ projects identically into `ZMod q` |
| `T10` | `sf_canonical_sorted_ring_nodup_and_blocks_duplicates` | `ATK2SubringDuplicateMalleability.lean` | Strict ordering `List.Pairwise (· < ·) L` forces `L.Nodup` and rejects `replicate n P_s` |
| `T11` | `sf_canonical_scalar_uniqueness` | `ATK2SubringDuplicateMalleability.lean` | Canonical range $0 \le x, y < q$ makes `ZMod q` projection strictly injective |
| `T12` | `sf_length_framed_encoding_injective` | `ATK2SubringDuplicateMalleability.lean` | Length-prefixed domain framing `(m.length, m ++ sid)` is injective |
| `T13` | `atk3a_dslrs_link_reflexive_self_revocation` | `ATK3ConsentRevocationRollback.lean` | `ATK-3a`: Single-record reflexive/malleated `Link` passes §6.2 `Revoke` without $S_s$ |
| `T14` | `atk3b_dslrs_historical_consent_rollback` | `ATK3ConsentRevocationRollback.lean` | `ATK-3b`: Historical consent $(m_1, \sigma_1)$ links against and rolls back newer $(m_2, \sigma_2)$ |
| `T15` | `atk3c_dslrs_permanent_rev_lockout` | `ATK3ConsentRevocationRollback.lean` | `ATK-3c`: Any published `('REV', \sigma_{\mathrm{rev}})` links against every future re-consent forever |
| `T16` | `sf_consent_strict_monotonic_no_replay` | `ATK3ConsentRevocationRollback.lean` | `SF-DSLRS` contract rejects every historical transaction with `tx_old.seq ≤ st.seq` |
| `T17` | `sf_consent_honest_lifecycle_completeness` | `ATK3ConsentRevocationRollback.lean` | Full `PUB (0) → UPD (1) → REV (2) → RECONSENT (3)` completeness & replay rejection |
| `T18` | `atk4a_lemma5_real_ddh_cross_user_keyimage_collision` | `ATK4ReductionCollapseAndDualDDH.lean` | `ATK-4a`: Appendix A.5 real-DDH programming forces $I_{\mathrm{scope}}(P_u) = I_{\mathrm{scope}}(P_v) = abG$ |
| `T19` | `atk4b_lemma5_always_matches_pv_and_mismatches_elgamal` | `ATK4ReductionCollapseAndDualDDH.lean` | `ATK-4b`: Random-tuple $Z = cG$ matches $P_v$ in $I_{\mathrm{scope}}$ while decrypting to $P_u$ in $C_2$ |
| `T20` | `sf_programmed_hp_signing_oracle_exact` | `ATK4ReductionCollapseAndDualDDH.lean` | Programmed $H_p(P_i \parallel \mathsf{SID}) = \alpha G$ simulates exact $I_{\mathrm{scope}} = \alpha P_i$ without $S_i$ |
| `T21` | `sf_dual_ddh_csu_hybrid_bound` | `ATK4ReductionCollapseAndDualDDH.lean` | Tight Dual-DDH hybrid triangle bound for `SF-DSLRS` Cross-Scope Unlinkability |
| `T22` | `sf_dual_ddh_single_target_no_collision` | `ATK4ReductionCollapseAndDualDDH.lean` | Single-target $(u^\star, t^\star)$ DDH embedding eliminates cross-user key-image collisions |
| `T23` | `sf_ring_forking_witness_extraction` | `ATK4ReductionCollapseAndDualDDH.lean` | Ring-loop forking extracts $(S_s, r_{\mathrm{dean}})$ and enforces key-image + ElGamal integrity |
| `T24` | `sf_dslrs_ring_loop_completeness` | `SFDSLRSProtocolComplete.lean` | Honest `SF-DSLRS` responses reconstruct $(L_s, R_s, A_s, B_s)$ identically |
| `T25` | `sf_dslrs_scoped_linkability_completeness` | `SFDSLRSProtocolComplete.lean` | Ring-independent same-scope linkability across distinct sorted sub-rings |
| `T26` | `sf_dslrs_scoped_linkability_soundness` | `SFDSLRSProtocolComplete.lean` | Cross-signer link collision extracts explicit discrete-log relation between ROM points |
| `T27` | `sf_dslrs_wire_size_saving` | `SFDSLRSProtocolComplete.lean` | Exact `33 B` wire-size saving (`97n + 163 B` vs `97n + 196 B`; `939 / 1715 / 3267 B`) |
| `T28` | `sf_dslrs_end_to_end_security_capstone` | `SFDSLRSProtocolComplete.lean` | Unified end-to-end correctness, unframeability, `Nodup`, consent & Dual-DDH capstone |

---

## Same-Machine 256-Bit `secp256k1` C11 Microbenchmarks (AMD Ryzen TR 7960X)

Measured over 100 iterations per ring size ($n \in \{8, 16, 32\}$, $K = 32, N = 12, k = 8$) using standalone four-limb 256-bit `secp256k1` Jacobian arithmetic and SHA-256 compiled with `Clang 22.1.0 -O3 -std=c11 -Wall -Wextra -Werror` on an x86-64 workstation (AMD Ryzen Threadripper 7960X):

| Ring Size $n$ | Scheme | Sig Size (B) | `Sign` Mean / Med (ms) | `Verify` Mean / Med (ms) | `Link` Mean / Med (ms) | `ShareGen` (ms) | `Deanonymize` Mean / Med (ms) |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **$n = 8$** | `DSLRS` (unhardened C11) | `972 B` | `4.18 / 4.12` | `4.13 / 4.07` | `8.26 / 8.13` | — (no DLEQ) | `0.42 / 0.41` *(unverified)* |
| **$n = 8$** | **`SF-DSLRS` (Ours, C11)** | **`939 B` (`-33 B`)** | **`4.23 / 4.15`** | **`4.16 / 4.10`** | **`8.36 / 8.23`** | **`0.20 / 0.19`** | **`2.37 / 2.31` *(8x DLEQ verified)*** |
| **$n = 16$** | `DSLRS` (unhardened C11) | `1748 B` | `8.45 / 8.24` | `8.39 / 8.15` | `16.79 / 16.48` | — (no DLEQ) | `0.42 / 0.41` *(unverified)* |
| **$n = 16$** | **`SF-DSLRS` (Ours, C11)** | **`1715 B` (`-33 B`)** | **`8.52 / 8.25`** | **`8.40 / 8.23`** | **`16.79 / 16.44`** | **`0.20 / 0.20`** | **`2.42 / 2.38` *(8x DLEQ verified)*** |
| **$n = 32$** | `DSLRS` (unhardened C11) | `3300 B` | `16.87 / 16.46` | `16.77 / 16.46` | `33.70 / 32.98` | — (no DLEQ) | `0.42 / 0.41` *(unverified)* |
| **$n = 32$** | **`SF-DSLRS` (Ours, C11)** | **`3267 B` (`-33 B`)** | **`16.96 / 16.57`** | **`16.95 / 16.48`** | **`33.96 / 33.37`** | **`0.20 / 0.20`** | **`2.41 / 2.36` *(8x DLEQ verified)*** |

---

## Open Problems Encountered During Verification & Our Solutions

1. **Decoupling Dual Signer-Identity Leakage Channels (`C_2` vs. `I_scope`) in Cross-Scope Unlinkability**:
   - *Open Problem*: A single DDH tuple $(G, aG, bG, Z)$ cannot simultaneously blind both the threshold ElGamal ciphertext $(C_1, C_2) = (r_{\mathrm{dean}} G, P_{j_b}^\ast + r_{\mathrm{dean}} P_{\mathrm{net}})$ and the dynamic key image $I_{\mathrm{scope}} = S_{j_b} H_p(P_{j_b}^\ast \parallel \mathsf{SID}_1^\ast)$. Attempting a one-shot embedding (as in `DSLRS` Appendix A.5) forces either cross-user key-image collisions ($I_{\mathrm{scope}}(P_u) = I_{\mathrm{scope}}(P_v) = abG$) or witness-inconsistent $(I_{\mathrm{scope}}, C_2)$ hybrids under known $S_{\mathrm{net}}$.
   - *Our Solution*: We formulated a **two-stage Dual-DDH hybrid game sequence** (`T20–T22`): Game 1 first embeds DDH into $(G, P_{\mathrm{net}}, C_1^{\sigma_2})$ while holding all user secret keys $\{S_i\}_{i=1}^K$ to compute $I_{\mathrm{scope}}^{\sigma_2}$ honestly, replacing $C_2^{\sigma_2}$ with an independent uniform group element $U \leftarrow \mathbb{G}^\ast$; Game 2 then guesses the single target pair $(u^\star, t^\star)$ prior to learning-phase $H_p$ queries, embeds a second DDH challenge into $(G, P_{u^\star}, H_p(P_{u^\star} \parallel \mathsf{SID}_{t^\star}))$, and answers all other $O_s$ queries via programmed $H_p(P_i \parallel \mathsf{SID}_t) = \alpha_{i,t} G$.
2. **Preventing Point-at-Infinity Degeneracy in Chaum–Pedersen Opener Proofs**:
   - *Open Problem*: If a malicious signer could craft $C_1 = \mathcal{O}$ ($r_{\mathrm{dean}} = 0$), $k_j \cdot C_1 = \mathcal{O}$ would degenerate in DLEQ verification while leaking $C_2 = P_s$ in the clear.
   - *Our Solution*: `SF-DSLRS.Sign` draws $r_{\mathrm{dean}} \leftarrow \mathbb{Z}_q^\ast$ (resampling if $C_2 = \mathcal{O}$) and `SF-DSLRS.Verify` + `SF-DSLRS.VerifyShare` enforce $I_{\mathrm{scope}}, C_1, C_2, D_j \in \mathbb{G}^\ast = \mathbb{G} \setminus \{\mathcal{O}\}$.
3. **Allowing Post-Revocation Re-Consent Without Re-Enabling `'REV'` Replay**:
   - *Open Problem*: Clinical-trial participants who revoke consent (`REV`) may later re-enroll under amended terms (`RECONSENT`); resetting or omitting per-scope sequence numbers lets observers replay old `'REV'` signatures (`ATK-3c`).
   - *Our Solution*: Our per-`(\mathsf{SID}, I_{\mathrm{scope}})` contract slot maintains a single **never-resetting monotonic sequence counter `seq`** across `PUB (0) → UPD (1) → REV (2) → RECONSENT (3)` coupled with predecessor digest `prev_digest` (`T16–T17`), ensuring historical `'REV'` records carry `seq_old < seq` forever.

---

## Repository Structure & Reproducibility

```text
verified-sf-dslrs/
├── VerifiedSFDSLRS.lean                                    # Root Lean 4.31.0 library import
├── VerifiedSFDSLRS/
│   ├── ATK1ThresholdFramingFalsification.lean              # T1-T6: 1-opener framing/suppression & Chaum-Pedersen DLEQ repair
│   ├── ATK2SubringDuplicateMalleability.lean               # T7-T12: Sub-ring failure, 1-user dup-ring, scalar/framing fixes
│   ├── ATK3ConsentRevocationRollback.lean                  # T13-T17: 0-key consent rollback/lockout & monotonic sequence fix
│   ├── ATK4ReductionCollapseAndDualDDH.lean                # T18-T23: Lemma 5 DDH collision/mismatch & Dual-DDH + Forking proof
│   ├── SFDSLRSProtocolComplete.lean                        # T24-T28: Loop completeness, linkability, -33B size & capstone
│   └── Audit/Axioms.lean                                   # #print axioms zero-sorry audit across all 28 theorems
├── paper/
│   ├── main.pdf                                            # 4-page IEEEtran preliminary working paper
│   ├── main.tex                                            # IEEEtran LaTeX manuscript source
│   ├── refs.bib                                            # Bibliography
│   └── figures/fig_dslrs_evaluation.pdf                    # 3-panel C11 secp256k1 evaluation figure
└── experiments/
    ├── sf_dslrs_eval.c                                     # Standalone C11 256-bit secp256k1 falsification & benchmark suite
    ├── build_c11.bat                                       # Deterministic Clang 22 -O3 -Wall -Wextra -Werror build script
    ├── benchmark_results.json                      # 1,000-trial & 100-iter raw JSON results (AMD Ryzen TR 7960X)
    └── plot_dslrs_figures.py                               # Figure generator
```

- **Verify Lean 4.31.0 Proofs**:
  ```bash
  lake build
  lake env lean VerifiedSFDSLRS/Audit/Axioms.lean
  ```
- **Reproduce 256-Bit `secp256k1` C11 Attacks & Benchmarks**:
  ```bat
  experiments\build_c11.bat
  ```

---

## Author & Contact

- **Hao Xu** — College of Electronic and Information Engineering, Tongji University (`hxu@tongji.edu.cn`)
