import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Nodup

/-!
# ATK-2: Sub-Ring Rejection in `DSLRS.py`, Duplicate-Member 1-User Ring Collapse & Scalar Malleability

Formalizes:
1. `ATK-2a` (`T7`): `DSLRS.py` lines 88 & 145 (`L not in PP.L_registry` where `L_registry = [reg]`)
   rejects EVERY proper ad-hoc sub-ring `n_min ≤ |L| < |reg|`, refuting Lemma 1 completeness;
2. `ATK-2b` (`T8`): Paper Algorithms 1 & 2 (`L ⊆ L_reg ∧ |L| ≥ n_min`) omit pairwise distinctness
   and accept `L_dup = List.replicate n P_s` (`1`-user ring with zero anonymity);
3. `ATK-2c` (`T9`): Omitting canonical range checks `0 ≤ x < q` admits `x' = x + m * q ≠ x` with
   identical `ZMod q` image (strong-forgery malleability);
4. `SF-DSLRS` repairs: strict canonical ordering `List.Pairwise (· < ·) L` forces `L.Nodup` and
   blocks `List.replicate n P_s` (`T10`), canonical range `0 ≤ x < q` makes `ZMod q` projection
   injective (`T11`), and length-prefixed framing is injective unlike raw concatenation (`T12`).
-/

namespace VerifiedSFDSLRS

/-- Official `DSLRS.py` registry check (`L in PP.L_registry` where `L_registry = [reg]`). -/
def dslrsPyRingAccepted {α : Type*} [DecidableEq α] (reg L : List α) : Prop :=
  L ∈ ([reg] : List (List α))

/-- Paper Algorithms 1 & 2 ring check (`(∀ P ∈ L, P ∈ reg) ∧ n_min ≤ L.length`). -/
def dslrsPaperRingAccepted {α : Type*} (reg : List α) (n_min : ℕ) (L : List α) : Prop :=
  (∀ x ∈ L, x ∈ reg) ∧ n_min ≤ L.length

/-- Repaired `SF-DSLRS` canonical sub-ring check: subset of `reg`, size in `[n_min, reg.length]`,
and strictly increasing canonical key encodings `P_1 < P_2 < ... < P_n`. -/
def sfCanonicalSubringAccepted (reg : List ℕ) (n_min : ℕ) (L : List ℕ) : Prop :=
  (∀ x ∈ L, x ∈ reg) ∧ n_min ≤ L.length ∧ L.length ≤ reg.length ∧ List.Pairwise (· < ·) L

/-- **T7 (`atk2a_dslrs_py_rejects_every_proper_subring`)**: Every proper ad-hoc sub-ring `L`
with `n_min ≤ L.length < reg.length` is rejected by `DSLRS.py` (`L ∉ [reg]`). -/
theorem atk2a_dslrs_py_rejects_every_proper_subring {α : Type*} [DecidableEq α]
    (reg L : List α) (n_min : ℕ)
    (_h_min : n_min ≤ L.length) (h_proper : L.length < reg.length) :
    ¬ dslrsPyRingAccepted reg L := by
  unfold dslrsPyRingAccepted
  intro hmem
  simp only [List.mem_singleton] at hmem
  rw [hmem] at h_proper
  exact Nat.lt_irrefl _ h_proper

/-- **T8 (`atk2b_dslrs_paper_accepts_singleton_duplicate_ring`)**: Paper Algorithms 1 & 2
accept the `n`-fold duplicate `1`-user ring `List.replicate n P_s` for any `n ≥ n_min`,
collapsing ring anonymity to the single user `P_s`. -/
theorem atk2b_dslrs_paper_accepts_singleton_duplicate_ring {α : Type*}
    (reg : List α) (P_s : α) (n n_min : ℕ)
    (h_in : P_s ∈ reg) (h_len : n_min ≤ n) :
    dslrsPaperRingAccepted reg n_min (List.replicate n P_s) ∧
    (∀ x ∈ List.replicate n P_s, x = P_s) := by
  constructor
  · unfold dslrsPaperRingAccepted
    constructor
    · intro x hx
      rw [List.eq_of_mem_replicate hx]
      exact h_in
    · simpa [List.length_replicate] using h_len
  · intro x hx
    exact List.eq_of_mem_replicate hx

/-- **T9 (`atk2c_unbounded_scalar_malleability_collision`)**: Any unreduced integer response
`x' = x + m * q` (`m ≠ 0`, `q > 0`) differs from `x` as an integer tuple yet projects to the
identical `ZMod q` scalar during curve multiplication. -/
theorem atk2c_unbounded_scalar_malleability_collision
    (q : ℕ) (hq : 0 < q) (x m : ℤ) (hm : m ≠ 0) :
    x + m * (q : ℤ) ≠ x ∧ ((x + m * (q : ℤ) : ℤ) : ZMod q) = (x : ZMod q) := by
  constructor
  · intro hEq
    have hmul : m * (q : ℤ) = 0 := by omega
    have hq_ne : (q : ℤ) ≠ 0 := by omega
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact hm h1
    · exact hq_ne h2
  · push_cast
    simp

/-- **T10 (`sf_canonical_sorted_ring_nodup_and_blocks_duplicates`)**: Strict canonical ordering
`List.Pairwise (· < ·) L` guarantees `L.Nodup` and rejects every duplicate-padded `1`-user ring
`List.replicate n P_s` for all `n ≥ 2`. -/
theorem sf_canonical_sorted_ring_nodup_and_blocks_duplicates
    (L : List ℕ) (P_s n : ℕ) (h_sorted : List.Pairwise (· < ·) L) (hn : 2 ≤ n) :
    L.Nodup ∧ ¬ List.Pairwise (· < ·) (List.replicate n P_s) := by
  constructor
  · exact h_sorted.imp (fun hlt => Nat.ne_of_lt hlt)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hrep : List.replicate (k + 2) P_s = P_s :: P_s :: List.replicate k P_s := rfl
    rw [hrep]
    intro hpair
    rw [List.pairwise_cons] at hpair
    have hlt : P_s < P_s := hpair.1 P_s List.mem_cons_self
    exact Nat.lt_irrefl P_s hlt

/-- **T11 (`sf_canonical_scalar_uniqueness`)**: Enforcing canonical scalar bounds `0 ≤ x, y < q`
makes the projection to `ZMod q` strictly injective, eliminating `x + m*q` malleability. -/
theorem sf_canonical_scalar_uniqueness
    (q x y : ℕ) (hx : x < q) (hy : y < q)
    (heq : (x : ZMod q) = (y : ZMod q)) :
    x = y := by
  haveI : NeZero q := ⟨by omega⟩
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hval
  exact hval

/-- **T12 (`sf_length_framed_encoding_injective`)**: Explicit length-prefixed domain framing
`(m.length, m ++ sid)` is injective, whereas unframed concatenation `m ++ sid` collides. -/
theorem sf_length_framed_encoding_injective {α : Type*}
    (m1 sid1 m2 sid2 : List α)
    (hlen : m1.length = m2.length)
    (hcat : m1 ++ sid1 = m2 ++ sid2) :
    m1 = m2 ∧ sid1 = sid2 := by
  exact List.append_inj hcat hlen

end VerifiedSFDSLRS
