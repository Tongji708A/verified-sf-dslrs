import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# ATK-4: Collapse of `DSLRS` Lemma 5 Cross-Scope Unlinkability Reduction & Dual-DDH Repair

Formalizes Appendix A.5 (`Proof of Lemma 5`, lines 669-699) of `DSLRS` (`arXiv:2605.11715v2`),
proving:
1. `ATK-4a` (`T18`): Programming `H_p(P_u || SID_1*) = B = bG` and `H_p(P_v || SID_1*) = x⁻¹ Z`
   causes a `100%` cross-user key-image collision `I_scope(P_u) = I_scope(P_v) = abG` on every
   real DDH tuple `Z = abG`, directly violating Lemma 4 (Scoped-Linkability);
2. `ATK-4b` (`T19`): `I_scope^σ2 = Z` always equals `S_v * H_p(P_v || SID_1*)` even on random
   tuples `Z = cG` (`c ≠ ab`), while encrypting `P_u` under known `S_net` produces an impossible
   witness-mismatched hybrid outside the support of `Sign`;
3. `SF-DSLRS` repairs: programmed-`H_p` signing-oracle simulation without `S_i` (`T20`),
   Dual-DDH hybrid triangle bound for Cross-Scope Unlinkability (`T21`), single-target
   key-image collision avoidance (`T22`), and simultaneous dual-equation Forking extraction (`T23`).
-/

namespace VerifiedSFDSLRS

/-- **T18 (`atk4a_lemma5_real_ddh_cross_user_keyimage_collision`)**: In `DSLRS` Appendix A.5
(lines 683-685), when `S_u = a`, `S_v = x ≠ 0`, `hp_u = b`, and `hp_v = x⁻¹ * (a * b)` (real DDH
tuple `z = a * b`), distinct users `P_u ≠ P_v` suffer an exact key-image collision `S_u * hp_u = S_v * hp_v`. -/
theorem atk4a_lemma5_real_ddh_cross_user_keyimage_collision {q : ℕ} [Fact (Nat.Prime q)]
    (a b x : ZMod q) (hx : x ≠ 0) :
    let hp_u := b
    let hp_v := x⁻¹ * (a * b)
    a * hp_u = x * hp_v := by
  dsimp
  rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]

/-- **T19 (`atk4b_lemma5_always_matches_pv_and_mismatches_elgamal`)**: For every random challenge
`z = c` (`c ≠ a * b`) with `a ≠ x` and `x ≠ 0`, `DSLRS`'s simulated key image `z` equals `P_v`'s
key image `x * (x⁻¹ * z) = z` (never `P_u`'s key image `a * b`), whereas encrypting `P_u` in
`C_2 = a + r_dean * s_net` decrypts under `s_net` to `a ≠ x`, producing an impossible hybrid. -/
theorem atk4b_lemma5_always_matches_pv_and_mismatches_elgamal {q : ℕ} [Fact (Nat.Prime q)]
    (a b c x r_dean s_net : ZMod q)
    (hx : x ≠ 0) (hc : c ≠ a * b) (hax : a ≠ x) :
    x * (x⁻¹ * c) = c ∧
    c ≠ a * b ∧
    (a + r_dean * s_net) - s_net * r_dean ≠ x := by
  refine ⟨?_, hc, ?_⟩
  · rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  · have hdec : (a + r_dean * s_net) - s_net * r_dean = a := by ring
    rw [hdec]
    exact hax

/-- **T20 (`sf_programmed_hp_signing_oracle_exact`)**: Programming `H_p(P_i || SID) = α * G`
allows the ROM simulator to compute `I_scope = α * P_i = α * (S_i * G) = S_i * (α * G)` without
knowing `S_i`. -/
theorem sf_programmed_hp_signing_oracle_exact {q : ℕ}
    (S_i alpha : ZMod q) :
    alpha * S_i = S_i * alpha := by
  ring

/-- **T21 (`sf_dual_ddh_csu_hybrid_bound`)**: Tight Dual-DDH Cross-Scope Unlinkability bound:
Game 0 → Game 1 replaces ElGamal `C_2` by uniform `U` (`|p0 - p1| ≤ adv_ddh1 + eps_rom`),
Game 1 → Game 2 replaces single-target `I_scope` by uniform `R` (`|p1 - p2| ≤ K*P*adv_ddh2 + eps_rom`),
and in Game 2 `p2 = 1/2` unconditionally. -/
theorem sf_dual_ddh_csu_hybrid_bound
    (p0 p1 p2 adv_ddh1 adv_ddh2 eps_rom : ℝ) (K P : ℕ)
    (h01 : |p0 - p1| ≤ adv_ddh1 + eps_rom)
    (h12 : |p1 - p2| ≤ (K : ℝ) * (P : ℝ) * adv_ddh2 + eps_rom)
    (h2 : p2 = 1 / 2) :
    |p0 - 1 / 2| ≤ adv_ddh1 + (K : ℝ) * (P : ℝ) * adv_ddh2 + 2 * eps_rom := by
  rw [← h2]
  have htri : |p0 - p2| ≤ |p0 - p1| + |p1 - p2| := by
    have heq : p0 - p2 = (p0 - p1) + (p1 - p2) := by ring
    rw [heq]
    exact abs_add_le (p0 - p1) (p1 - p2)
  linarith

/-- **T22 (`sf_dual_ddh_single_target_no_collision`)**: In `SF-DSLRS` Game 2, embedding `b` only at
`H_p(P_{u*} || SID_{t*})` while sampling independent `α` for `P_v` (`x ≠ 0`) avoids cross-user
key-image collision for every `α ≠ x⁻¹ * (a * b)`. -/
theorem sf_dual_ddh_single_target_no_collision {q : ℕ} [Fact (Nat.Prime q)]
    (a b x alpha : ZMod q) (hx : x ≠ 0) (h_indep : alpha ≠ x⁻¹ * (a * b)) :
    a * b ≠ x * alpha := by
  intro hEq
  apply h_indep
  have h1 : x⁻¹ * (a * b) = x⁻¹ * (x * alpha) := by rw [hEq]
  rw [← mul_assoc x⁻¹ x alpha, inv_mul_cancel₀ hx, one_mul] at h1
  exact h1.symm

/-- **T23 (`sf_ring_forking_witness_extraction`)**: From two forked `SF-DSLRS` ring transcripts
at slot `s` sharing commitments `(L_s, R_s, A_s, B_s)` with `ch1 ≠ ch2` and `hp ≠ 0`, the forking
extractor recovers BOTH `S_s = (x1 - x2)*(ch2 - ch1)⁻¹` and `r_dean = (z2 - z1)*(ch2 - ch1)⁻¹`,
simultaneously proving `I_scope = S_s * hp` and `C2 - P_s = r_dean * s_net`. -/
theorem sf_ring_forking_witness_extraction {q : ℕ} [Fact (Nat.Prime q)]
    (P_s hp I_scope C1 C2 s_net ch1 ch2 x1 x2 z1 z2 : ZMod q)
    (hch : ch1 ≠ ch2)
    (hL : x1 + ch1 * P_s = x2 + ch2 * P_s)
    (hR : x1 * hp + ch1 * I_scope = x2 * hp + ch2 * I_scope)
    (hA : z1 - ch1 * C1 = z2 - ch2 * C1)
    (hB : z1 * s_net - ch1 * (C2 - P_s) = z2 * s_net - ch2 * (C2 - P_s)) :
    let S_hat := (x1 - x2) * (ch2 - ch1)⁻¹
    let r_hat := (z2 - z1) * (ch2 - ch1)⁻¹
    S_hat = P_s ∧ I_scope = S_hat * hp ∧ C1 = r_hat ∧ C2 - P_s = r_hat * s_net := by
  dsimp
  have hcdiff : ch2 - ch1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hch)
  have hx_eq : x1 - x2 = (ch2 - ch1) * P_s := by linear_combination hL
  have hR_eq : (x1 - x2) * hp = (ch2 - ch1) * I_scope := by linear_combination hR
  have hz_eq : z2 - z1 = (ch2 - ch1) * C1 := by linear_combination -hA
  have hB_eq : (z2 - z1) * s_net = (ch2 - ch1) * (C2 - P_s) := by linear_combination -hB
  have hS : (x1 - x2) * (ch2 - ch1)⁻¹ = P_s := by
    rw [hx_eq, mul_comm (ch2 - ch1) P_s, mul_assoc, mul_inv_cancel₀ hcdiff, mul_one]
  have hr : (z2 - z1) * (ch2 - ch1)⁻¹ = C1 := by
    rw [hz_eq, mul_comm (ch2 - ch1) C1, mul_assoc, mul_inv_cancel₀ hcdiff, mul_one]
  refine ⟨hS, ?_, hr.symm, ?_⟩
  · rw [hS]
    have hsub : (ch2 - ch1) * (I_scope - P_s * hp) = 0 := by
      calc
        (ch2 - ch1) * (I_scope - P_s * hp)
            = (ch2 - ch1) * I_scope - ((ch2 - ch1) * P_s) * hp := by ring
        _ = (x1 - x2) * hp - (x1 - x2) * hp := by rw [← hR_eq, ← hx_eq]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hsub with hbad | hok
    · exact False.elim (hcdiff hbad)
    · exact sub_eq_zero.mp hok
  · rw [hr]
    have hsub : (ch2 - ch1) * ((C2 - P_s) - C1 * s_net) = 0 := by
      calc
        (ch2 - ch1) * ((C2 - P_s) - C1 * s_net)
            = (ch2 - ch1) * (C2 - P_s) - ((ch2 - ch1) * C1) * s_net := by ring
        _ = (z2 - z1) * s_net - (z2 - z1) * s_net := by rw [← hB_eq, ← hz_eq]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hsub with hbad | hok
    · exact False.elim (hcdiff hbad)
    · exact sub_eq_zero.mp hok

end VerifiedSFDSLRS
