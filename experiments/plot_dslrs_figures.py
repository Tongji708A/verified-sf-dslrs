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

fr = data["checks_and_candidate_tests"]
bm = data["benchmarks_ms_100_iters"]

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 8.5,
    "axes.titlesize": 9.0,
    "axes.labelsize": 8.3,
    "xtick.labelsize": 7.6,
    "ytick.labelsize": 7.6,
    "legend.fontsize": 7.1,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

fig, axes = plt.subplots(1, 3, figsize=(10.5, 2.95), dpi=300)
fig.subplots_adjust(wspace=0.30, left=0.055, right=0.99, top=0.84, bottom=0.22)

# Panel (a): Local C11 Protocol & Prototype Checks (1,000 trials, %)
ax = axes[0]
labels_a = [
    "ATK-1a\nFrame",
    "ATK-1b\nShift",
    "Obs-2a\nSubR",
    "Obs-2b\nDupR",
    "Obs-2c\nx+q",
    "Obs-3b\nReplay",
]
dslrs_rates = [
    100.0 * fr["atk1a_single_opener_framing"]["dslrs"] / 1000.0,
    100.0 * fr["atk1b_single_opener_suppression"]["dslrs"] / 1000.0,
    100.0 * (1000 - fr["obs2a_dslrs_py_subring_accepted"]["dslrs_py_demo"]) / 1000.0,
    100.0 * fr["obs2b_duplicate_list_ring_accepted"]["dslrs_alg2"] / 1000.0,
    100.0 * fr["obs2c_noncanonical_scalar_tag_accepted"]["dslrs_tag"] / 1000.0,
    100.0 * fr["obs3b_sec52_link_historical_replay"]["dslrs_sec52_sketch"] / 1000.0,
]
sf_rates = [
    100.0 * fr["atk1a_single_opener_framing"]["sf_dslrs"] / 1000.0,
    100.0 * fr["atk1b_single_opener_suppression"]["sf_dslrs"] / 1000.0,
    100.0 * (1000 - fr["obs2a_dslrs_py_subring_accepted"]["sf_dslrs"]) / 1000.0,
    100.0 * fr["obs2b_duplicate_list_ring_accepted"]["sf_dslrs"] / 1000.0,
    100.0 * fr["obs2c_noncanonical_scalar_tag_accepted"]["sf_dslrs"] / 1000.0,
    100.0 * fr["obs3b_sec52_link_historical_replay"]["sf_dslrs"] / 1000.0,
]

x = np.arange(len(labels_a))
w = 0.36
b1 = ax.bar(x - w/2, dslrs_rates, width=w, color="#C0392B", edgecolor="#7B241C", linewidth=0.7, label="DSLRS / Prototype (C11)")
b2 = ax.bar(x + w/2, sf_rates, width=w, color="#1F618D", edgecolor="#154360", linewidth=0.7, label="SF-DSLRS (Candidate)")
for rect in b1:
    ax.text(rect.get_x() + rect.get_width()/2, rect.get_height() + 2.5, "100%", ha="center", va="bottom", fontsize=6.6, color="#922B21", fontweight="bold")
for rect in b2:
    ax.text(rect.get_x() + rect.get_width()/2, 2.5, "0%", ha="center", va="bottom", fontsize=6.6, color="#154360", fontweight="bold")
ax.set_ylim(0, 136)
ax.set_ylabel("Observed Rate (%)")
ax.set_xticks(x)
ax.set_xticklabels(labels_a, fontsize=6.6)
ax.set_title("(a) Local C11 Deterministic & Workflow Checks")
ax.grid(axis="y", linestyle="--", alpha=0.35)
ax.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.95, fontsize=6.4)

# Panel (b): Local C11 secp256k1 Latency Scaling (ms, n in {8, 16, 32})
ax2 = axes[1]
rings = [8, 16, 32]
d_sign = [bm[f"n_{r}"]["dslrs_c11"]["sign_mean"] for r in rings]
s_sign = [bm[f"n_{r}"]["sf_dslrs_c11"]["sign_mean"] for r in rings]
s_ver  = [bm[f"n_{r}"]["sf_dslrs_c11"]["verify_mean"] for r in rings]
s_dean = [bm[f"n_{r}"]["sf_dslrs_c11"]["dean_8xdleq_mean"] for r in rings]
d_dean = [bm[f"n_{r}"]["dslrs_c11"]["dean_unverif_mean"] for r in rings]

ax2.plot(rings, d_sign, "o--", color="#C0392B", linewidth=1.4, markersize=4.8, label="DSLRS Sign (C11)")
ax2.plot(rings, s_sign, "s-",  color="#1F618D", linewidth=1.5, markersize=4.8, label="SF-DSLRS Sign")
ax2.plot(rings, s_ver,  "^-",  color="#117A65", linewidth=1.4, markersize=4.8, label="SF-DSLRS Verify")
ax2.plot(rings, s_dean, "D-",  color="#7D3C98", linewidth=1.4, markersize=4.5, label="SF-DSLRS Dean. (8x DLEQ)")
ax2.plot(rings, d_dean, "x:",  color="#7F8C8D", linewidth=1.2, markersize=5.0, label="DSLRS Dean. (no DLEQ)")

ax2.set_xticks(rings)
ax2.set_xticklabels(["n = 8", "n = 16", "n = 32"])
ax2.set_ylabel("Mean Latency (ms)")
ax2.set_ylim(0, 19.8)
ax2.set_title("(b) Local C11 secp256k1 Latency Scaling")
ax2.grid(True, linestyle="--", alpha=0.35)
ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=6.7)

# Panel (c): Signature Wire Size (Bytes, excluding on-demand opening shares)
ax3 = axes[2]
xr = np.arange(len(rings))
d_bytes = [bm[f"n_{r}"]["dslrs_sig_bytes"] for r in rings]
s_bytes = [bm[f"n_{r}"]["sf_dslrs_sig_bytes"] for r in rings]
w3 = 0.34
r1 = ax3.bar(xr - w3/2, d_bytes, width=w3, color="#D98880", edgecolor="#7B241C", linewidth=0.7, label="DSLRS (97n + 196 B)")
r2 = ax3.bar(xr + w3/2, s_bytes, width=w3, color="#5499C7", edgecolor="#154360", linewidth=0.7, label="SF-DSLRS (97n + 163 B)")
for rect in r1:
    h = int(rect.get_height())
    ax3.text(rect.get_x() + rect.get_width()/2, h + 55, f"{h}", ha="center", va="bottom", fontsize=7.0, color="#7B241C")
for rect in r2:
    h = int(rect.get_height())
    ax3.text(rect.get_x() + rect.get_width()/2, h + 55, f"{h}\n(-33B)", ha="center", va="bottom", fontsize=6.6, color="#154360", fontweight="bold")
ax3.set_xticks(xr)
ax3.set_xticklabels(["n = 8", "n = 16", "n = 32"])
ax3.set_ylabel("Signature Wire Size (Bytes)")
ax3.set_ylim(0, 3900)
ax3.set_title("(c) Signature Size (Excl. Opening Shares)")
ax3.grid(axis="y", linestyle="--", alpha=0.35)
ax3.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=6.9)

pdf_path = os.path.join(PAPER_FIG_DIR, "fig_dslrs_evaluation.pdf")
png_path = os.path.join(PAPER_FIG_DIR, "fig_dslrs_evaluation.png")
fig.savefig(pdf_path)
fig.savefig(png_path, dpi=300)
print("SAVED_FIGURES_OK:", pdf_path, png_path)
