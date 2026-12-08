import Mathlib.Data.ZMod.Basic

/-!
# ATK-3: Zero-Key Clinical-Trial Consent Revocation & State-Rollback vs Sequence-Bound Repair

Formalizes §6.2 (*Dynamic Consent Management*, line 523) of `DSLRS` (`arXiv:2605.11715v2`),
where `Revoke` authenticates revocation/replacement of an active `VALID` consent `(m_cur, σ_cur)`
solely via `Link(σ_cur, m_cur, σ_new, m_new) = true`, and proves:
1. `ATK-3a` (`T13`): Reflexive/malleated single-signature self-revocation without `S_s`;
2. `ATK-3b` (`T14`): Zero-key historical consent rollback (`(m_1, σ_1)` revokes active `(m_2, σ_2)`);
3. `ATK-3c` (`T15`): Permanent revocation lockout (`('REV', σ_rev)` revokes every future re-consent);
4. `SF-DSLRS` sequence-bound, target-digest-committed contract (`T16`, `T17`): zero historical
   replay/rollback (`seq_old ≤ state.seq` always rejected) + full owner lifecycle completeness.
-/

namespace VerifiedSFDSLRS

/-- Abstract verified signature record in a scope `sid` carrying key image `I_scope`. -/
structure ScopedSigRecord (q : ℕ) where
  sid : ℕ
  msgId : ℕ
  I_scope : ZMod q
  verified : Bool
  deriving DecidableEq

/-- `DSLRS` Algorithm 3 (`Link`, lines 257-268) & §6.2 `Revoke` guard (line 523). -/
def dslrsLink {q : ℕ} (s_cur s_new : ScopedSigRecord q) : Bool :=
  (s_cur.sid == s_new.sid) && s_cur.verified && s_new.verified && (s_cur.I_scope == s_new.I_scope)

/-- **T13 (`atk3a_dslrs_link_reflexive_self_revocation`)**: Any valid on-chain signature `s_cur`
(or byte-distinct malleated variant `s_mal` sharing `sid` and `I_scope`) passes `dslrsLink`,
allowing a zero-key observer to trigger §6.2 `Revoke` from a single public consent record. -/
theorem atk3a_dslrs_link_reflexive_self_revocation {q : ℕ}
    (s_cur s_mal : ScopedSigRecord q)
    (hv1 : s_cur.verified = true) (hv2 : s_mal.verified = true)
    (hsid : s_cur.sid = s_mal.sid) (himg : s_cur.I_scope = s_mal.I_scope) :
    dslrsLink s_cur s_mal = true := by
  unfold dslrsLink
  simp [hv1, hv2, hsid, himg]

/-- **T14 (`atk3b_dslrs_historical_consent_rollback`)**: Because honest key images
`I_scope = S_s * H_p(P_s, sid)` depend only on `(S_s, sid)` and NOT on `msgId` or ring `L`,
every historical consent `s_v1` in scope `sid` passes `dslrsLink s_v2 s_v1 = true` against
any newer active consent `s_v2`, enabling zero-key state rollback in §6.2. -/
theorem atk3b_dslrs_historical_consent_rollback {q : ℕ}
    (S_s hp_pt : ZMod q) (sid msg_v1 msg_v2 : ℕ) :
    let s_v1 : ScopedSigRecord q := ⟨sid, msg_v1, S_s * hp_pt, true⟩
    let s_v2 : ScopedSigRecord q := ⟨sid, msg_v2, S_s * hp_pt, true⟩
    dslrsLink s_v2 s_v1 = true := by
  dsimp
  unfold dslrsLink
  simp

/-- **T15 (`atk3c_dslrs_permanent_rev_lockout`)**: Once a participant publishes one revocation
record `s_rev` (`msgId = 0`, representing `'REV'`) in scope `sid`, `dslrsLink s_future s_rev = true`
holds for EVERY future re-consent `s_future` in scope `sid`. -/
theorem atk3c_dslrs_permanent_rev_lockout {q : ℕ}
    (S_s hp_pt : ZMod q) (sid : ℕ) :
    let s_rev : ScopedSigRecord q := ⟨sid, 0, S_s * hp_pt, true⟩
    ∀ msg_future : ℕ,
      dslrsLink ⟨sid, msg_future, S_s * hp_pt, true⟩ s_rev = true := by
  intro s_rev msg_future
  unfold dslrsLink
  simp [s_rev]

/-- `SF-DSLRS` consent lifecycle operation tags. -/
inductive SFConsentOp
  | pub
  | upd
  | rev
  | reconsent
  deriving DecidableEq

/-- `SF-DSLRS` on-chain per-`(sid, I_scope)` consent state slot. -/
structure SFConsentSlot (q : ℕ) where
  active : Bool       -- `true` = VALID, `false` = REVOKED
  seq : ℕ
  sid : ℕ
  I_scope : ZMod q
  txDigest : ℕ
  deriving DecidableEq

/-- `SF-DSLRS` authenticated state-transition transaction. -/
structure SFConsentTx (q : ℕ) where
  op : SFConsentOp
  seq : ℕ
  sid : ℕ
  I_scope : ZMod q
  prevDigest : ℕ
  newDigest : ℕ
  sigVerified : Bool
  deriving DecidableEq

/-- `SF-DSLRS` sequence-bound, target-committed consent transition predicate. -/
def sfTransitionAccepts {q : ℕ} (st : SFConsentSlot q) (tx : SFConsentTx q) : Bool :=
  tx.sigVerified &&
  (tx.sid == st.sid) &&
  (tx.I_scope == st.I_scope) &&
  (tx.seq == st.seq + 1) &&
  (tx.prevDigest == st.txDigest) &&
  match tx.op with
  | SFConsentOp.pub       => false
  | SFConsentOp.upd       => st.active
  | SFConsentOp.rev       => st.active
  | SFConsentOp.reconsent => !st.active

/-- State update after an accepted `SF-DSLRS` consent transition. -/
def sfApplyTransition {q : ℕ} (st : SFConsentSlot q) (tx : SFConsentTx q) : SFConsentSlot q :=
  if sfTransitionAccepts st tx then
    { st with
      active := !(tx.op == SFConsentOp.rev)
      seq := tx.seq
      txDigest := tx.newDigest }
  else
    st

/-- **T16 (`sf_consent_strict_monotonic_no_replay`)**: No historical transaction `tx_old`
with `tx_old.seq ≤ st.seq` (covering self-replay `seq = st.seq`, v1 rollback `seq < st.seq`,
and old `'REV'` replay after re-consent) can EVER be accepted by `sfTransitionAccepts`. -/
theorem sf_consent_strict_monotonic_no_replay {q : ℕ}
    (st : SFConsentSlot q) (tx_old : SFConsentTx q)
    (h_old : tx_old.seq ≤ st.seq) :
    sfTransitionAccepts st tx_old = false := by
  unfold sfTransitionAccepts
  have hneq : (tx_old.seq == st.seq + 1) = false := by
    apply beq_false_of_ne
    omega
  simp [hneq]

/-- **T17 (`sf_consent_honest_lifecycle_completeness`)**: An honest participant executing
initial publish (`seq = 0`), consent update (`seq = 1`), revocation (`seq = 2`), and
re-consent (`seq = 3`) transitions cleanly to `active = true` at `seq = 3`, while replaying
the `seq = 2` revocation against `seq = 3` is rejected. -/
theorem sf_consent_honest_lifecycle_completeness {q : ℕ}
    (sid : ℕ) (img : ZMod q) (d0 d1 d2 d3 : ℕ) :
    let st0 : SFConsentSlot q := ⟨true, 0, sid, img, d0⟩
    let tx1 : SFConsentTx q := ⟨SFConsentOp.upd, 1, sid, img, d0, d1, true⟩
    let tx2 : SFConsentTx q := ⟨SFConsentOp.rev, 2, sid, img, d1, d2, true⟩
    let tx3 : SFConsentTx q := ⟨SFConsentOp.reconsent, 3, sid, img, d2, d3, true⟩
    let st3 := sfApplyTransition (sfApplyTransition (sfApplyTransition st0 tx1) tx2) tx3
    st3.active = true ∧ st3.seq = 3 ∧ sfTransitionAccepts st3 tx2 = false := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · unfold sfApplyTransition sfTransitionAccepts
    simp
  · unfold sfApplyTransition sfTransitionAccepts
    simp
  · apply sf_consent_strict_monotonic_no_replay
    unfold sfApplyTransition sfTransitionAccepts
    simp

end VerifiedSFDSLRS
