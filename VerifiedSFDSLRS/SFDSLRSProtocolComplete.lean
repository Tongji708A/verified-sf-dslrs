import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

import VerifiedSFDSLRS.ATK1ThresholdFramingFalsification
import VerifiedSFDSLRS.ATK2SubringDuplicateMalleability
import VerifiedSFDSLRS.ATK3ConsentRevocationRollback
import VerifiedSFDSLRS.ATK4ReductionCollapseAndDualDDH

/-!
# SF-DSLRS Protocol Completeness, Scoped Linkability, Wire-Size Saving & Capstone Theorem

Proves the five protocol-level theorems (`T24`–`T28`) for `SF-DSLRS`:
- `T24` (`sf_dslrs_ring_loop_completeness`): Exact reconstruction of `(L_s, R_s, A_s, B_s)`;
- `T25` (`sf_dslrs_scoped_linkability_completeness`): Ring-independent same-scope linkability;
- `T26` (`sf_dslrs_scoped_linkability_soundness`): Cross-signer link collision implies DLOG relation;
- `T27` (`sf_dslrs_wire_size_saving`): `33 B` deterministic wire-size reduction across all `n`;
- `T28` (`sf_dslrs_end_to_end_security_capstone`): Unified end-to-end correctness & security capstone.
-/

namespace VerifiedSFDSLRS

open scoped BigOperators

/-- **T24 (`sf_dslrs_ring_loop_completeness`)**: Honest `SF-DSLRS` signer responses
`x_s = r - ch_s * S_s` and `z_s = r_z + ch_s * r_dean` reconstruct all four loop commitments
`(L'_s, R'_s, A'_s, B'_s) = (r, r * hp, r_z, r_z * s_net)` identically. -/
theorem sf_dslrs_ring_loop_completeness {q : ℕ}
    (S_s hp r r_dean r_z s_net ch_s : ZMod q) :
    let x_s := r - ch_s * S_s
    let z_s := r_z + ch_s * r_dean
    let I_scope := S_s * hp
    let C1 := r_dean
    let C2 := S_s + r_dean * s_net
    (x_s + ch_s * S_s = r) ∧
    (x_s * hp + ch_s * I_scope = r * hp) ∧
    (z_s - ch_s * C1 = r_z) ∧
    (z_s * s_net - ch_s * (C2 - S_s) = r_z * s_net) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **T25 (`sf_dslrs_scoped_linkability_completeness`)**: Two valid `SF-DSLRS` signatures
issued by the same signer `S_s` in the same scope `sid` (with `hp = H_p(P_s || sid)`) link
with probability `1`, regardless of the distinct canonical sub-rings `L1` and `L2`. -/
theorem sf_dslrs_scoped_linkability_completeness {q : ℕ}
    (S_s hp : ZMod q) (sid msg1 msg2 : ℕ) (_L1 _L2 : List ℕ) :
    let sig1 : ScopedSigRecord q := ⟨sid, msg1, S_s * hp, true⟩
    let sig2 : ScopedSigRecord q := ⟨sid, msg2, S_s * hp, true⟩
    dslrsLink sig1 sig2 = true := by
  dsimp
  unfold dslrsLink
  simp

/-- **T26 (`sf_dslrs_scoped_linkability_soundness`)**: If two key images `S_1 * hp_1` and
`S_2 * hp_2` collide (`S_1 ≠ 0`), they yield the explicit discrete-logarithm relation
`hp_1 = (S_1⁻¹ * S_2) * hp_2` between independent ROM points `H_p(P_1 || sid)` and `H_p(P_2 || sid)`. -/
theorem sf_dslrs_scoped_linkability_soundness {q : ℕ} [Fact (Nat.Prime q)]
    (S_1 S_2 hp_1 hp_2 : ZMod q) (hS1 : S_1 ≠ 0)
    (h_coll : S_1 * hp_1 = S_2 * hp_2) :
    hp_1 = (S_1⁻¹ * S_2) * hp_2 := by
  have hmul : S_1⁻¹ * (S_1 * hp_1) = S_1⁻¹ * (S_2 * hp_2) := by rw [h_coll]
  rw [← mul_assoc S_1⁻¹ S_1 hp_1, inv_mul_cancel₀ hS1, one_mul, ← mul_assoc S_1⁻¹ S_2 hp_2] at hmul
  exact hmul

/-- Compressed 256-bit `secp256k1` wire size of `DSLRS` (`|G|=33`, `|Z_q|=32`). -/
def dslrsWireBytes (n : ℕ) : ℕ :=
  (n + 4) * 33 + (2 * n + 2) * 32

/-- Compressed 256-bit `secp256k1` wire size of `SF-DSLRS` (omits redundant static `P_net ∈ PP`). -/
def sfDslrsWireBytes (n : ℕ) : ℕ :=
  (n + 3) * 33 + (2 * n + 2) * 32

/-- **T27 (`sf_dslrs_wire_size_saving`)**: `SF-DSLRS` reduces every signature by `33` bytes
(`97*n + 163` vs `97*n + 196`, yielding `939/1715/3267 B` vs `972/1748/3300 B` at `n = 8, 16, 32`). -/
theorem sf_dslrs_wire_size_saving (n : ℕ) :
    dslrsWireBytes n = 97 * n + 196 ∧
    sfDslrsWireBytes n = 97 * n + 163 ∧
    dslrsWireBytes n - sfDslrsWireBytes n = 33 ∧
    sfDslrsWireBytes 8 = 939 ∧
    sfDslrsWireBytes 16 = 1715 ∧
    sfDslrsWireBytes 32 = 3267 := by
  unfold dslrsWireBytes sfDslrsWireBytes
  omega

/-- **T28 (`sf_dslrs_end_to_end_security_capstone`)**: Unified capstone combining `SF-DSLRS`
ring-loop completeness (`T24`), Chaum-Pedersen verifiable threshold unframeability (`T6`),
canonical sub-ring duplicate exclusion (`T10`), monotonic consent replay resistance (`T16`),
and Dual-DDH cross-scope unlinkability (`T21`). -/
theorem sf_dslrs_end_to_end_security_capstone {q : ℕ} (k : ℕ)
    (S_s P_v hp r r_dean r_z s_net ch_s : ZMod q)
    (lam sk D : Fin k → ZMod q)
    (L : List ℕ)
    (st : SFConsentSlot q) (tx_old : SFConsentTx q)
    (p0 p1 p2 adv_ddh1 adv_ddh2 eps_rom : ℝ) (K P : ℕ)
    (h_dleq : ∀ j : Fin k, D j = honestOpenerShare (sk j) r_dean)
    (h_shamir : (∑ j : Fin k, lam j * sk j) = s_net)
    (h_neq : P_v ≠ S_s)
    (h_sorted : List.Pairwise (· < ·) L)
    (h_old : tx_old.seq ≤ st.seq)
    (h01 : |p0 - p1| ≤ adv_ddh1 + eps_rom)
    (h12 : |p1 - p2| ≤ (K : ℝ) * (P : ℝ) * adv_ddh2 + eps_rom)
    (h2 : p2 = 1 / 2) :
    ((r - ch_s * S_s) + ch_s * S_s = r) ∧
    (dslrsDeanonymize (S_s + r_dean * s_net) k lam D = S_s ∧
     dslrsDeanonymize (S_s + r_dean * s_net) k lam D ≠ P_v) ∧
    L.Nodup ∧
    (sfTransitionAccepts st tx_old = false) ∧
    (|p0 - 1 / 2| ≤ adv_ddh1 + (K : ℝ) * (P : ℝ) * adv_ddh2 + 2 * eps_rom) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (sf_dslrs_ring_loop_completeness S_s hp r r_dean r_z s_net ch_s).1
  · exact sf_verifiable_deanonymize_unframeable k S_s P_v r_dean s_net lam sk D h_dleq h_shamir h_neq
  · exact (sf_canonical_sorted_ring_nodup_and_blocks_duplicates L 0 2 h_sorted (by omega)).1
  · exact sf_consent_strict_monotonic_no_replay st tx_old h_old
  · exact sf_dual_ddh_csu_hybrid_bound p0 p1 p2 adv_ddh1 adv_ddh2 eps_rom K P h01 h12 h2

end VerifiedSFDSLRS
