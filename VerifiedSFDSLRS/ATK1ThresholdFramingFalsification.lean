import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# ATK-1: Single-Corrupt-Opener Universal Victim Framing & Verifiable DLEQ Repair

Formalizes Algorithm 4 (`Deanonymize`) of Naghmouchi and Laurent,
*Deanonymizable Scoped Linkable Ring Signatures (DSLRS)* (`arXiv:2605.11715v2`),
and proves:
1. Honest threshold correctness (`T1`);
2. `ATK-1a`: A single corrupt opener node (`c = 1 << k - 1`) with nonzero Lagrange
   coefficient deterministically frames any arbitrary innocent victim `P_v` (`T2`),
   refuting Corollary 3 (Non-Frameability) under the paper's §3.1 threat model;
3. `ATK-1b`: A single corrupt opener node without knowledge of `P_s` suppresses
   accountability by shifting its transient share (`T3`), refuting Lemma 6;
4. Chaum-Pedersen DLEQ completeness (`T4`), 2-transcript special-soundness share
   uniqueness (`T5`), and unconditional unframeability of `SF-DSLRS.Deanonymize` (`T6`).
-/

namespace VerifiedSFDSLRS

open scoped BigOperators

/-- Honest transient decryption share exponent `D_j = S_{net-j} * r_dean` in `ZMod q`. -/
def honestOpenerShare {q : ℕ} (sk_j r_dean : ZMod q) : ZMod q :=
  sk_j * r_dean

/-- Lagrange combination `V = ∑_{j=0}^{k-1} λ_j * D_j` in `DSLRS` Algorithm 4. -/
def dslrsLagrangeCombine {q : ℕ} (k : ℕ) (lam D : Fin k → ZMod q) : ZMod q :=
  ∑ j : Fin k, lam j * D j

/-- `DSLRS` Algorithm 4 (`Deanonymize`): `P_out = C_2 - ∑_{j=0}^{k-1} λ_j * D_j`. -/
def dslrsDeanonymize {q : ℕ} (C2 : ZMod q) (k : ℕ) (lam D : Fin k → ZMod q) : ZMod q :=
  C2 - dslrsLagrangeCombine k lam D

/-- **T1 (`dslrs_honest_deanonymize_correct`)**: When all `k` opener shares are honest
and `∑ λ_j * sk_j = s_net`, `dslrsDeanonymize` recovers `P_s` from `C2 = P_s + r_dean * s_net`. -/
theorem dslrs_honest_deanonymize_correct {q : ℕ} (k : ℕ)
    (P_s r_dean s_net : ZMod q) (lam sk : Fin k → ZMod q)
    (h_shamir : (∑ j : Fin k, lam j * sk j) = s_net) :
    dslrsDeanonymize (P_s + r_dean * s_net) k lam (fun j => honestOpenerShare (sk j) r_dean) = P_s := by
  unfold dslrsDeanonymize dslrsLagrangeCombine honestOpenerShare
  have hsum : (∑ j : Fin k, lam j * (sk j * r_dean)) = (∑ j : Fin k, lam j * sk j) * r_dean := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum, h_shamir]
  ring

/-- Single-corrupt-opener shifted share vector: node `j0` adds `Δ` while all `j ≠ j0` act honestly. -/
def singleCorruptShares {q : ℕ} {k : ℕ} [DecidableEq (Fin k)]
    (sk : Fin k → ZMod q) (r_dean : ZMod q) (j0 : Fin k) (delta : ZMod q) : Fin k → ZMod q :=
  fun j => if j = j0 then honestOpenerShare (sk j0) r_dean + delta else honestOpenerShare (sk j) r_dean

lemma dslrs_lagrange_single_shift {q : ℕ} {k : ℕ} [DecidableEq (Fin k)]
    (lam sk : Fin k → ZMod q) (r_dean : ZMod q) (j0 : Fin k) (delta : ZMod q) :
    dslrsLagrangeCombine k lam (singleCorruptShares sk r_dean j0 delta) =
      dslrsLagrangeCombine k lam (fun j => honestOpenerShare (sk j) r_dean) + lam j0 * delta := by
  unfold dslrsLagrangeCombine singleCorruptShares
  have hsplit :
      (∑ j : Fin k, lam j * (if j = j0 then honestOpenerShare (sk j0) r_dean + delta else honestOpenerShare (sk j) r_dean)) =
      (∑ j : Fin k, (lam j * honestOpenerShare (sk j) r_dean + if j = j0 then lam j0 * delta else 0)) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = j0
    · subst hj
      simp [mul_add]
    · simp [hj]
  rw [hsplit, Finset.sum_add_distrib]
  simp

/-- **T2 (`atk1a_single_corrupt_opener_frames_any_victim`)**: Just ONE corrupt opener node
(`c = 1 < k - 1`) with nonzero Lagrange weight `lam j0 ≠ 0` deterministically forces
`DSLRS` Algorithm 4 to output ANY arbitrary innocent victim `P_v`, directly refuting
Corollary 3 (Non-Frameability) under §3.1's `c < k - 1` corruption threshold. -/
theorem atk1a_single_corrupt_opener_frames_any_victim {q : ℕ} [Fact (Nat.Prime q)]
    {k : ℕ} [DecidableEq (Fin k)]
    (P_s P_v r_dean s_net : ZMod q) (lam sk : Fin k → ZMod q)
    (j0 : Fin k) (h_lam : lam j0 ≠ 0)
    (h_shamir : (∑ j : Fin k, lam j * sk j) = s_net) :
    dslrsDeanonymize (P_s + r_dean * s_net) k lam
      (singleCorruptShares sk r_dean j0 ((lam j0)⁻¹ * (P_s - P_v))) = P_v := by
  unfold dslrsDeanonymize
  rw [dslrs_lagrange_single_shift]
  have hhon : dslrsLagrangeCombine k lam (fun j => honestOpenerShare (sk j) r_dean) = r_dean * s_net := by
    have h1 := dslrs_honest_deanonymize_correct k P_s r_dean s_net lam sk h_shamir
    unfold dslrsDeanonymize at h1
    linear_combination -h1
  rw [hhon]
  have hcancel : lam j0 * ((lam j0)⁻¹ * (P_s - P_v)) = P_s - P_v := by
    rw [← mul_assoc, mul_inv_cancel₀ h_lam, one_mul]
  rw [hcancel]
  ring

/-- **T3 (`atk1b_single_corrupt_opener_suppresses_accountability`)**: Without knowing `P_s`,
a single corrupt opener node `j0` (`lam j0 ≠ 0`) adding any nonzero blind `delta ≠ 0`
guarantees `dslrsDeanonymize ≠ P_s`, suppressing accountability with zero attribution. -/
theorem atk1b_single_corrupt_opener_suppresses_accountability {q : ℕ} [Fact (Nat.Prime q)]
    {k : ℕ} [DecidableEq (Fin k)]
    (P_s r_dean s_net : ZMod q) (lam sk : Fin k → ZMod q)
    (j0 : Fin k) (delta : ZMod q) (h_lam : lam j0 ≠ 0) (h_delta : delta ≠ 0)
    (h_shamir : (∑ j : Fin k, lam j * sk j) = s_net) :
    dslrsDeanonymize (P_s + r_dean * s_net) k lam
      (singleCorruptShares sk r_dean j0 delta) ≠ P_s := by
  unfold dslrsDeanonymize
  rw [dslrs_lagrange_single_shift]
  have hhon : dslrsLagrangeCombine k lam (fun j => honestOpenerShare (sk j) r_dean) = r_dean * s_net := by
    have h1 := dslrs_honest_deanonymize_correct k P_s r_dean s_net lam sk h_shamir
    unfold dslrsDeanonymize at h1
    linear_combination -h1
  rw [hhon]
  intro hEq
  have hzero : lam j0 * delta = 0 := by linear_combination -hEq
  exact (mul_ne_zero h_lam h_delta) hzero

/-- Chaum-Pedersen DLEQ verification predicate in `SF-DSLRS.VerifyShare`:
checks `s_dl + c_dl * pk_j = U1` and `s_dl * r_dean + c_dl * D_j = U2`. -/
def sfDLEQAccepts {q : ℕ} (pk_j r_dean D_j U1 U2 c_dl s_dl : ZMod q) : Prop :=
  s_dl + c_dl * pk_j = U1 ∧ s_dl * r_dean + c_dl * D_j = U2

/-- **T4 (`sf_dleq_completeness`)**: Every honestly generated `SF-DSLRS` opener share
with Chaum-Pedersen DLEQ response `s_dl = k_nonce - c_dl * sk_j` is accepted. -/
theorem sf_dleq_completeness {q : ℕ} (sk_j r_dean k_nonce c_dl : ZMod q) :
    sfDLEQAccepts sk_j r_dean (honestOpenerShare sk_j r_dean)
      k_nonce (k_nonce * r_dean) c_dl (k_nonce - c_dl * sk_j) := by
  unfold sfDLEQAccepts honestOpenerShare
  constructor <;> ring

/-- **T5 (`sf_dleq_special_soundness_extraction`)**: 2-transcript special soundness of
`SF-DSLRS.VerifyShare`: two accepting DLEQ proofs `(c1, s1)` and `(c2, s2)` with `c1 ≠ c2`
on the same `(U1, U2)` extract `sk_j = (s1 - s2)*(c2 - c1)⁻¹` and force `D_j = sk_j * r_dean`. -/
theorem sf_dleq_special_soundness_extraction {q : ℕ} [Fact (Nat.Prime q)]
    (pk_j r_dean D_j U1 U2 c1 s1 c2 s2 : ZMod q)
    (hc : c1 ≠ c2)
    (h1 : sfDLEQAccepts pk_j r_dean D_j U1 U2 c1 s1)
    (h2 : sfDLEQAccepts pk_j r_dean D_j U1 U2 c2 s2) :
    (s1 - s2) * (c2 - c1)⁻¹ = pk_j ∧ D_j = honestOpenerShare pk_j r_dean := by
  rcases h1 with ⟨h1a, h1b⟩
  rcases h2 with ⟨h2a, h2b⟩
  have hcdiff : c2 - c1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  have hpk_eq : (s1 - s2) = (c2 - c1) * pk_j := by linear_combination h1a - h2a
  have hD_eq : (s1 - s2) * r_dean = (c2 - c1) * D_j := by linear_combination h1b - h2b
  constructor
  · rw [hpk_eq, mul_comm (c2 - c1) pk_j, mul_assoc, mul_inv_cancel₀ hcdiff, mul_one]
  · unfold honestOpenerShare
    have hsub : (c2 - c1) * (D_j - pk_j * r_dean) = 0 := by
      calc
        (c2 - c1) * (D_j - pk_j * r_dean)
            = (c2 - c1) * D_j - ((c2 - c1) * pk_j) * r_dean := by ring
        _ = (s1 - s2) * r_dean - (s1 - s2) * r_dean := by rw [← hD_eq, ← hpk_eq]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hsub with hbad | hok
    · exact False.elim (hcdiff hbad)
    · exact sub_eq_zero.mp hok

/-- **T6 (`sf_verifiable_deanonymize_unframeable`)**: Whenever `k` shares satisfy DLEQ
soundness (`∀ j, D j = honestOpenerShare (sk j) r_dean`), `SF-DSLRS.Deanonymize`
uniquely outputs `P_s` and can NEVER output a distinct victim `P_v ≠ P_s`. -/
theorem sf_verifiable_deanonymize_unframeable {q : ℕ} (k : ℕ)
    (P_s P_v r_dean s_net : ZMod q) (lam sk D : Fin k → ZMod q)
    (h_dleq : ∀ j : Fin k, D j = honestOpenerShare (sk j) r_dean)
    (h_shamir : (∑ j : Fin k, lam j * sk j) = s_net)
    (h_neq : P_v ≠ P_s) :
    dslrsDeanonymize (P_s + r_dean * s_net) k lam D = P_s ∧
    dslrsDeanonymize (P_s + r_dean * s_net) k lam D ≠ P_v := by
  have hD : D = (fun j => honestOpenerShare (sk j) r_dean) := funext h_dleq
  rw [hD, dslrs_honest_deanonymize_correct k P_s r_dean s_net lam sk h_shamir]
  exact ⟨rfl, Ne.symm h_neq⟩

end VerifiedSFDSLRS
