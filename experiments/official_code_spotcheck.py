"""Spot check of selected observations against the official DSLRS Python script.

This script imports the unmodified DSLRS.py from a local read-only clone of
https://github.com/montassar-isbored/DSLRS-simple and calls its sign, verify,
link and deanonymize functions directly. Nothing in the official file is
edited. It requires the `ecdsa` package (the official script's only
dependency).

Usage:
    python official_code_spotcheck.py <path-to-DSLRS-simple-clone> [trials]

Output: official_code_spotcheck.json in the current directory.

Each check is deterministic given the algorithm, so a small number of trials
is enough; the trial count only guards against implementation accidents.
"""
import json
import random
import sys

if len(sys.argv) < 2:
    sys.exit("usage: official_code_spotcheck.py <DSLRS-simple clone> [trials]")
sys.path.insert(0, sys.argv[1])
TRIALS = int(sys.argv[2]) if len(sys.argv) > 2 else 10

import DSLRS as D  # noqa: E402  (official, unmodified)

K, N, k, n_sub = 8, 12, 8, 4
res = {
    "official_commit_note": "DSLRS.py from montassar-isbored/DSLRS-simple, unmodified",
    "params": {"K": K, "N": N, "k": k, "n_subring": n_sub, "trials": TRIALS},
    "full_ring_demo_config_sign_verify_ok": 0,
    "subring_rejected_under_demo_registry": 0,
    "subring_accepted_after_registering_it": 0,
    "duplicate_ring_rejected_under_demo_registry": 0,
    "duplicate_ring_accepted_if_registered": 0,
    "x0_plus_q_accepted_by_verify": 0,
    "z0_plus_q_accepted_by_verify": 0,
    "ch0_plus_q_accepted_by_verify": 0,
    "older_record_links_to_newer_record": 0,
    "one_shifted_share_outputs_chosen_victim": 0,
    "one_random_shift_output_outside_registry": 0,
}

for t in range(TRIALS):
    PP = D.SystemParameters()
    shares = D.generate_shares(PP.S_net, N, k, PP.q)
    S = [random.randint(1, PP.q - 1) for _ in range(K)]
    P = [s * PP.G for s in S]
    PP.L_registry.append(P)          # demo configuration (DSLRS.py line 277)
    s_idx = 1
    v_idx = 2 + (t % (K - 2))
    SID = PP.SIDs[0]

    # Honest signature on the full registry ring, as in the demo.
    sig1 = D.sign("m1", S[s_idx], P, SID, PP)
    if sig1 is not None and D.verify("m1", sig1, PP) == 1:
        res["full_ring_demo_config_sign_verify_ok"] += 1

    # Ad-hoc sub-ring containing the signer.
    sub = [P[s_idx]] + random.sample([p for i, p in enumerate(P) if i != s_idx], n_sub - 1)
    if D.sign("m1", S[s_idx], sub, SID, PP) is None:
        res["subring_rejected_under_demo_registry"] += 1
    PP.L_registry.append(sub)        # registry semantics: list of admitted rings
    sig_sub = D.sign("m1", S[s_idx], sub, SID, PP)
    if sig_sub is not None and D.verify("m1", sig_sub, PP) == 1:
        res["subring_accepted_after_registering_it"] += 1

    # Duplicate-member ring (P_s, ..., P_s).
    dup = [P[s_idx]] * n_sub
    if D.sign("m1", S[s_idx], dup, SID, PP) is None:
        res["duplicate_ring_rejected_under_demo_registry"] += 1
    PP.L_registry.append(dup)
    sig_dup = D.sign("m1", S[s_idx], dup, SID, PP)
    if sig_dup is not None and D.verify("m1", sig_dup, PP) == 1:
        res["duplicate_ring_accepted_if_registered"] += 1

    # Non-canonical scalars (Python integers are unbounded).
    I, L, sid, Pn, C1, C2, ch0, x, z = sig1
    x2 = list(x); x2[0] += PP.q
    if D.verify("m1", (I, L, sid, Pn, C1, C2, ch0, x2, z), PP) == 1:
        res["x0_plus_q_accepted_by_verify"] += 1
    z2 = list(z); z2[0] += PP.q
    if D.verify("m1", (I, L, sid, Pn, C1, C2, ch0, x, z2), PP) == 1:
        res["z0_plus_q_accepted_by_verify"] += 1
    if D.verify("m1", (I, L, sid, Pn, C1, C2, ch0 + PP.q, x, z), PP) == 1:
        res["ch0_plus_q_accepted_by_verify"] += 1

    # Link between an older and a newer record of the same signer and scope.
    sig2 = D.sign("m2", S[s_idx], P, SID, PP)
    if D.link(sig2, "m2", sig1, "m1", PP) == 1:
        res["older_record_links_to_newer_record"] += 1

    # One modified decryption share among k (official deanonymize function).
    nodes = random.sample(shares, k)
    om = [nd["omega"] for nd in nodes]
    Dl = [nd["S_net_j"] * C1 for nd in nodes]
    # Lagrange coefficient of the first respondent, same formula as DSLRS.py.
    num, den = 1, 1
    for i in range(1, k):
        num = num * om[i] % PP.q
        den = den * ((om[i] - om[0]) % PP.q) % PP.q
    lam0 = num * pow(den, -1, PP.q) % PP.q
    shift = D.sub_points(P[s_idx], P[v_idx], PP.q)
    Df = list(Dl); Df[0] = Dl[0] + pow(lam0, -1, PP.q) * shift
    if D.deanonymize(sig1, Df, om, PP.q) == P[v_idx]:
        res["one_shifted_share_outputs_chosen_victim"] += 1
    Dr = list(Dl); Dr[0] = Dl[0] + random.randint(1, PP.q - 1) * PP.G
    if D.deanonymize(sig1, Dr, om, PP.q) not in P:
        res["one_random_shift_output_outside_registry"] += 1

with open("official_code_spotcheck.json", "w", encoding="utf-8") as f:
    json.dump(res, f, indent=2)
print(json.dumps(res, indent=2))
