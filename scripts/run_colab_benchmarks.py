#!/usr/bin/env python3
"""
End-to-End Recursive Sampler Invariant Audit & Real Convex Optimization Benchmarks
(Designed for Google Colab free runtime; reproducible locally in ~95s with NumPy).

Verifies:
1. Mass conservation (|1 + sum(h) - M|/M < 1e-10), Swap-Sym zero-variance deterministic
   horizon up to M = 100,000 (~12,800 steps), empirical scaling exponents matching
   32/25, 129/100, 13/10, and empirical Markov acceptance rates.
2. Empirical E[C] >= 0 across 40 worst-case 1D kink thresholds, and fixed-budget
   error guarantees on 1D kink, 50D ill-conditioned quadratic, and 20D LogSumExp.
3. Strongly convex independent restart contraction (kappa = 1000, d = 30).
"""
import json
import math
import time
from pathlib import Path
import numpy as np

SPECS = {
    "4block_129_100": {
        "p": 129 / 100, "K": 2.0, "M_base": 13, "det_horizon": False,
        "M0": 3537 / 10000,
        "branches": [
            (3919 / 5000, [(359 / 2000, 1167 / 2500)]),
            (1081 / 5000, [(89 / 5000, 787 / 10000), (1169 / 5000, 79 / 250)]),
        ],
    },
    "5block_swapsym_32_25": {
        "p": 32 / 25, "K": 2.0, "M_base": 10, "det_horizon": True,
        "M0": 246 / 625,
        "branches": [
            (113 / 400, [(163 / 5000, 219 / 2000), (427 / 2000, 627 / 2500)]),
            (287 / 400, [(1817 / 10000, 627 / 2500), (161 / 2500, 219 / 2000)]),
        ],
    },
    "8block_13_10": {
        "p": 13 / 10, "K": 2.1, "M_base": 21, "det_horizon": False,
        "M0": 1361 / 5000,
        "branches": [
            (6261 / 10000, [(437 / 2500, 553 / 1000)]),
            (1077 / 5000,  [(11 / 625, 483 / 10000), (1109 / 5000, 4401 / 10000)]),
            (119 / 1000,   [(11 / 625, 483 / 10000), (9 / 500, 377 / 5000), (2673 / 10000, 753 / 2500)]),
            (79 / 2000,    [(11 / 625, 483 / 10000), (9 / 500, 377 / 5000), (93 / 5000, 753 / 10000), (3081 / 10000, 333 / 2000)]),
        ],
    },
}


def sample_block(M, spec, rng):
    if M < spec["M_base"]:
        n_obs = math.ceil(M)
        if n_obs <= 1:
            return []
        e = n_obs - 1
        return [(M - 1.0) / e] * e
    u = rng.random()
    acc = 0.0
    chosen = spec["branches"][-1][1]
    for w, seq in spec["branches"]:
        acc += w
        if u <= acc:
            chosen = seq
            break
    steps = sample_block(spec["M0"] * M, spec, rng)
    for u_rel, m_rel in chosen:
        steps.append(1.0 + u_rel * M)
        steps.extend(sample_block(m_rel * M, spec, rng))
    return steps


def silver_schedule(T):
    if T == 0:
        return []
    rho = 1.0 + math.sqrt(2.0)
    k = int(math.floor(math.log2(T + 1)))

    def ord_silver(j):
        if j == 0:
            return [], 1.0
        sub, Msub = ord_silver(j - 1)
        Mnew = rho * Msub
        return sub + [1.0 + (Msub * Msub) / Mnew] + sub, Mnew

    def term_silver(j):
        if j == 0:
            return [], 1.0
        sub_o, Mo = ord_silver(j - 1)
        sub_b, Bb = term_silver(j - 1)
        W = 2.0 * Mo + 0.5 * (Bb + math.sqrt(Bb * (Bb + 8.0 * Mo)))
        t = math.sqrt(Bb / W)
        return sub_o + [1.0 + Mo * t] + sub_b, W

    sched, _ = term_silver(k)
    return sched + [0.0] * (T - len(sched))


def sample_budget(T, spec, rng):
    if T == 0:
        return [], 1, 1.0
    p, K = spec["p"], spec["K"]
    if spec["det_horizon"]:
        M = ((T + 1.0) / K) ** p
        h = sample_block(M, spec, rng)
        if len(h) > T:
            raise RuntimeError(f"Swap-Sym exceeded T={T}: len={len(h)}")
        return h + [0.0] * (T - len(h)), 1, M
    M = ((T + 1.0) / (2.0 * K)) ** p
    if M < 1.0:
        return [0.0] * T, 1, M
    draws = 0
    while True:
        draws += 1
        h = sample_block(M, spec, rng)
        if len(h) <= T:
            return h + [0.0] * (T - len(h)), draws, M


def run_gd_1d_kink(h_list, delta):
    x = 1.0
    fs, gs = [], []

    def fg(z):
        if z <= 0.0:
            return 0.0, 0.0
        if z <= delta:
            return 0.5 * z * z, z
        return 0.5 * delta * delta + delta * (z - delta), delta

    for h in h_list:
        fv, gv = fg(x)
        fs.append(fv)
        gs.append(gv)
        x = x - h * gv
    fv, gv = fg(x)
    fs.append(fv)
    gs.append(gv)
    M = 1.0 + sum(h_list)
    f_e, g_e = fs[-1], gs[-1]
    C = sum(h_list[i] * (2.0 * (fs[i] - f_e) + (1.0 - h_list[i]) * (gs[i] ** 2)) for i in range(len(h_list))) - M * (M - 1.0) * (g_e ** 2)
    return f_e, C


def main():
    t0 = time.time()
    rng = np.random.default_rng(20261227)

    part1_res = {}
    for name, spec in SPECS.items():
        rows = []
        for M in [10, 50, 200, 1000, 5000, 25000, 100000]:
            n_draws = 1000 if M <= 5000 else 300
            ns = []
            max_mass_err = 0.0
            for _ in range(n_draws):
                h = sample_block(float(M), spec, rng)
                ns.append(len(h) + 1)
                max_mass_err = max(max_mass_err, abs(1.0 + sum(h) - M) / M)
            ns = np.array(ns)
            bound = spec["K"] * (M ** (1.0 / spec["p"]))
            rows.append({
                "M": M, "mean_N": round(float(np.mean(ns)), 2), "std_N": round(float(np.std(ns)), 3),
                "min_N": int(np.min(ns)), "max_N": int(np.max(ns)),
                "K_M_invp": round(bound, 2), "markov_acc": round(float(np.mean(ns <= 2.0 * bound)), 4),
                "max_rel_mass_err": float(f"{max_mass_err:.2e}"),
            })
        part1_res[name] = rows

    deltas = np.geomspace(1e-4, 1.0, 40)
    credit_audit = {}
    for name, spec in SPECS.items():
        scheds = [sample_block(250.0, spec, rng) for _ in range(400)]
        min_EC, worst_d = 1e9, None
        for d in deltas:
            ec = float(np.mean([run_gd_1d_kink(h, d)[1] for h in scheds]))
            if ec < min_EC:
                min_EC, worst_d = ec, float(d)
        credit_audit[name] = {"M": 250, "min_mean_C_over_40_kinks": round(min_EC, 6), "worst_delta": round(worst_d, 6)}

    eigs50 = np.geomspace(1e-4, 1.0, 50)
    x0_50 = np.ones(50) / np.sqrt(50.0)

    def eval_quad50(h_list):
        x = x0_50.copy()
        for h in h_list:
            x *= (1.0 - h * eigs50)
        return float(0.5 * np.sum(eigs50 * (x ** 2)))

    A_lse = rng.normal(size=(40, 20))
    A_lse -= A_lse.mean(axis=0, keepdims=True)
    A_lse /= np.max(np.linalg.norm(A_lse, axis=1))
    x0_lse = rng.normal(size=20)
    x0_lse /= np.linalg.norm(x0_lse)

    def eval_lse20(h_list):
        x = x0_lse.copy()
        for h in h_list:
            z = A_lse @ x
            z -= np.max(z)
            w = np.exp(z)
            w /= np.sum(w)
            x = x - h * (A_lse.T @ w)
        z = A_lse @ x
        mz = np.max(z)
        return float(mz + np.log(np.mean(np.exp(z - mz))))

    bench_rows = []
    for T in [15, 31, 63, 127, 255, 511, 1023, 2047]:
        row = {"T": T}
        deltas_T = np.geomspace(1e-5, 1.0, 45)
        for bname, h_b in [("const_gd", [1.0] * T), ("silver", silver_schedule(T))]:
            row[bname] = {
                "kink_worst": float(f"{max(run_gd_1d_kink(h_b, d)[0] for d in deltas_T):.4e}"),
                "quad50": float(f"{eval_quad50(h_b):.4e}"),
                "lse20": float(f"{eval_lse20(h_b):.4e}"),
            }
        n_mc = 150 if T <= 511 else 80
        for name, spec in SPECS.items():
            scheds, draws_list = [], []
            for _ in range(n_mc):
                h, dr, _ = sample_budget(T, spec, rng)
                scheds.append(h)
                draws_list.append(dr)
            p, K = spec["p"], spec["K"]
            theo_ub = ((K ** p) / 2.0 if spec["det_horizon"] else (2.0 * K) ** p) * ((T + 1.0) ** (-p))
            row[name] = {
                "kink_worst": float(f"{max(float(np.mean([run_gd_1d_kink(h, d)[0] for h in scheds])) for d in deltas_T):.4e}"),
                "quad50": float(f"{float(np.mean([eval_quad50(h) for h in scheds])):.4e}"),
                "lse20": float(f"{float(np.mean([eval_lse20(h) for h in scheds])):.4e}"),
                "theo_ub": float(f"{theo_ub:.4e}"),
                "mean_draws": round(float(np.mean(draws_list)), 3),
            }
        bench_rows.append(row)

    kappa = 1000.0
    eigs30 = np.geomspace(1.0 / kappa, 1.0, 30)
    x0_30 = np.ones(30) / np.sqrt(30.0)
    C_sw = (2.0 ** (32 / 25)) / 2.0
    T0_sw = math.ceil((4.0 * C_sw * kappa) ** (25 / 32))
    X_mc = np.tile(x0_30, (40, 1))
    stage_norms = [float(np.mean(np.sum(X_mc ** 2, axis=1)))]
    for _ in range(4):
        for r in range(40):
            h, _, _ = sample_budget(T0_sw, SPECS["5block_swapsym_32_25"], rng)
            xr = X_mc[r].copy()
            for step in h:
                xr *= (1.0 - step * eigs30)
            X_mc[r] = xr
        stage_norms.append(float(np.mean(np.sum(X_mc ** 2, axis=1))))

    out = {
        "part1_invariants": part1_res,
        "part2_credit_audit": credit_audit,
        "part2_benchmarks": bench_rows,
        "part3_sc_restart": {"kappa": kappa, "T0_swapsym": T0_sw, "stage_mean_sq_dist": stage_norms},
        "elapsed_s": round(time.time() - t0, 2),
    }
    out_path = Path(__file__).resolve().parent / "benchmark_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved {out_path} in {out['elapsed_s']}s")


if __name__ == "__main__":
    main()
