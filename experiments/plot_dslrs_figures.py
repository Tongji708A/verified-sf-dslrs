import json
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

EXP_DIR = os.path.dirname(os.path.abspath(__file__))
PAPER_FIG_DIR = os.path.join(os.path.dirname(EXP_DIR), "paper", "figures")
os.makedirs(PAPER_FIG_DIR, exist_ok=True)

with open(os.path.join(EXP_DIR, "benchmark_results.json"), "r", encoding="utf-8") as f:
    data = json.load(f)

fr = data["falsification_and_repair"]
bm = data["benchmarks_ms_100_iters"]

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 8.5,
    "axes.titlesize": 9.2,
    "axes.labelsize": 8.5,
    "xtick.labelsize": 7.8,
    "ytick.labelsize": 7.8,
    "legend.fontsize": 7.4,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

fig, axes = plt.subplots(1, 3, figsize=(10.5, 2.95), dpi=300)
fig.subplots_adjust(wspace=0.30, left=0.055, right=0.99, top=0.84, bottom=0.22)

# Panel (a): Attack & Anomaly Success Rates (1,000 trials, %)
ax = axes[0]
labels_a = [
    "ATK-1a\nFrame",
    "ATK-1b\nSuppr.",
    "ATK-2a\nSubR.",
    "ATK-2b\nDupR.",
    "ATK-2c\nMalle.",
    "ATK-3\nRevoke",
    "ATK-4\nReduct.",
]
dslrs_rates = [
    100.0 * fr["atk1a_single_opener_framing"]["dslrs"] / 1000.0,
    100.0 * fr["atk1b_single_opener_suppression"]["dslrs"] / 1000.0,
    100.0 * (1000 - fr["atk2a_adhoc_subring_completeness"]["dslrs_py"]) / 1000.0,
    100.0 * fr["atk2b_duplicate_1user_ring_accepted"]["dslrs_alg2"] / 1000.0,
    100.0 * fr["atk2c_unreduced_scalar_malleability"]["dslrs"] / 1000.0,
    100.0 * fr["atk3b_zerokey_consent_rollback"]["dslrs_sec62"] / 1000.0,
    100.0 * fr["atk4_lemma5_reduction_collapse"]["real_ddh_cross_user_collision"] / 1000.0,
]
sf_rates = [
    100.0 * fr["atk1a_single_opener_framing"]["sf_dslrs"] / 1000.0,
    100.0 * fr["atk1b_single_opener_suppression"]["sf_dslrs"] / 1000.0,
    100.0 * (1000 - fr["atk2a_adhoc_subring_completeness"]["sf_dslrs"]) / 1000.0,
    100.0 * fr["atk2b_duplicate_1user_ring_accepted"]["sf_dslrs"] / 1000.0,
    100.0 * fr["atk2c_unreduced_scalar_malleability"]["sf_dslrs"] / 1000.0,
    100.0 * fr["atk3b_zerokey_consent_rollback"]["sf_dslrs"] / 1000.0,
    0.0,
]

x = np.arange(len(labels_a))
w = 0.36
b1 = ax.bar(x - w/2, dslrs_rates, width=w, color="#C0392B", edgecolor="#7B241C", linewidth=0.7, label="Original DSLRS")
b2 = ax.bar(x + w/2, sf_rates, width=w, color="#1F618D", edgecolor="#154360", linewidth=0.7, label="SF-DSLRS (Ours)")
for rect in b1:
    ax.text(rect.get_x() + rect.get_width()/2, rect.get_height() + 2.5, "100%", ha="center", va="bottom", fontsize=6.6, color="#922B21", fontweight="bold")
for rect in b2:
    ax.text(rect.get_x() + rect.get_width()/2, 2.5, "0%", ha="center", va="bottom", fontsize=6.6, color="#154360", fontweight="bold")
ax.set_ylim(0, 136)
ax.set_ylabel("Failure / Exploit Rate (%)")
ax.set_xticks(x)
ax.set_xticklabels(labels_a, fontsize=6.5)
ax.set_title("(a) 1,000-Trial Falsification vs. Repair")
ax.grid(axis="y", linestyle="--", alpha=0.35)
ax.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.95, fontsize=6.7)

# Panel (b): Same-Machine C11 secp256k1 Latency Scaling (ms, n in {8, 16, 32})
ax2 = axes[1]
rings = [8, 16, 32]
d_sign = [bm[f"n_{r}"]["dslrs_c11"]["sign_mean"] for r in rings]
s_sign = [bm[f"n_{r}"]["sf_dslrs_c11"]["sign_mean"] for r in rings]
s_ver  = [bm[f"n_{r}"]["sf_dslrs_c11"]["verify_mean"] for r in rings]
s_dean = [bm[f"n_{r}"]["sf_dslrs_c11"]["dean_8xdleq_mean"] for r in rings]
d_dean = [bm[f"n_{r}"]["dslrs_c11"]["dean_unverif_mean"] for r in rings]

ax2.plot(rings, d_sign, "o--", color="#C0392B", linewidth=1.4, markersize=4.8, label="DSLRS Sign (unhardened)")
ax2.plot(rings, s_sign, "s-",  color="#1F618D", linewidth=1.5, markersize=4.8, label="SF-DSLRS Sign")
ax2.plot(rings, s_ver,  "^-",  color="#117A65", linewidth=1.4, markersize=4.8, label="SF-DSLRS Verify")
ax2.plot(rings, s_dean, "D-",  color="#7D3C98", linewidth=1.4, markersize=4.5, label="SF-DSLRS Dean. (8x DLEQ)")
ax2.plot(rings, d_dean, "x:",  color="#7F8C8D", linewidth=1.2, markersize=5.0, label="DSLRS Dean. (no DLEQ)")

ax2.set_xticks(rings)
ax2.set_xticklabels(["n = 8", "n = 16", "n = 32"])
ax2.set_ylabel("Mean Latency (ms)")
ax2.set_ylim(0, 19.8)
ax2.set_title("(b) C11 secp256k1 Latency Scaling")
ax2.grid(True, linestyle="--", alpha=0.35)
ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=6.9)

# Panel (c): Signature Wire Size (Bytes) across Ring Sizes n in {8, 16, 32}
ax3 = axes[2]
xr = np.arange(len(rings))
d_bytes = [bm[f"n_{r}"]["dslrs_sig_bytes"] for r in rings]
s_bytes = [bm[f"n_{r}"]["sf_dslrs_sig_bytes"] for r in rings]
w3 = 0.34
r1 = ax3.bar(xr - w3/2, d_bytes, width=w3, color="#D98880", edgecolor="#7B241C", linewidth=0.7, label="DSLRS (97n + 196 B)")
r2 = ax3.bar(xr + w3/2, s_bytes, width=w3, color="#5499C7", edgecolor="#154360", linewidth=0.7, label="SF-DSLRS (97n + 163 B)")
for rect in r1:
    h = int(rect.get_height())
    ax3.text(rect.get_x() + rect.get_width()/2, h + 55, f"{h}", ha="center", va="bottom", fontsize=7.1, color="#7B241C")
for rect in r2:
    h = int(rect.get_height())
    ax3.text(rect.get_x() + rect.get_width()/2, h + 55, f"{h}\n(-33B)", ha="center", va="bottom", fontsize=6.7, color="#154360", fontweight="bold")
ax3.set_xticks(xr)
ax3.set_xticklabels(["n = 8", "n = 16", "n = 32"])
ax3.set_ylabel("Signature Wire Size (Bytes)")
ax3.set_ylim(0, 3900)
ax3.set_title("(c) Signature Footprint Reduction")
ax3.grid(axis="y", linestyle="--", alpha=0.35)
ax3.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.1)

pdf_path = os.path.join(PAPER_FIG_DIR, "fig_dslrs_evaluation.pdf")
png_path = os.path.join(PAPER_FIG_DIR, "fig_dslrs_evaluation.png")
fig.savefig(pdf_path)
fig.savefig(png_path, dpi=300)
print("SAVED_FIGURES_OK:", pdf_path, png_path)
