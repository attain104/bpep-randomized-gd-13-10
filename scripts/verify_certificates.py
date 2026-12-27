#!/usr/bin/env python3
"""
100% Pure-Python Exact Rational Verifier (ZERO floating-point calls anywhere).
Uses ONLY Python stdlib: json, fractions.Fraction, pathlib.
Hardened against `python -O` (uses explicit RuntimeError checks instead of assert).

Independently verifies all three certified B-PEP randomized GD certificates:
  1. 4-BLOCK COMB       (p = 129/100,  4 positively rational-weighted squares)
  2. 5-BLOCK SWAP-SYM   (p =  32/25,   6 positively rational-weighted squares, deterministic N(M))
  3. 8-BLOCK COMB       (p =  13/10,  10 positively rational-weighted squares)
"""
import json
from fractions import Fraction as Q
from pathlib import Path


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def zmat(d):
    return [[Q(0)] * d for _ in range(d)]


def add_outer(M, v1, v2, coeff):
    d = len(M)
    for r in range(d):
        a = v1[r]
        if a == 0:
            continue
        ca = coeff * a
        row = M[r]
        for c in range(d):
            b = v2[c]
            if b != 0:
                row[c] += ca * b


def reject_float(s):
    raise RuntimeError(f"Floating-point literal disallowed in certificate JSON: {s}")


def fmt_dec_ceil(q, digits=8):
    """Exact upward-rounded decimal upper bound of nonnegative Fraction q using integer arithmetic only."""
    check(q >= 0, f"fmt_dec_ceil expects nonnegative q, got {q}")
    scale = 10 ** digits
    scaled = (q.numerator * scale + q.denominator - 1) // q.denominator
    whole = scaled // scale
    frac = scaled % scale
    return f"{whole}.{frac:0{digits}d}"


def verify_cert(cert, expected):
    name = cert["name"]
    p_num = int(cert["p_num"])
    p_den = int(cert["p_den"])
    check(p_den > 0 and p_num > p_den, f"{name}: invalid exponent {p_num}/{p_den}")
    check((p_num, p_den) == expected["p"], f"{name}: unexpected exponent {(p_num, p_den)}")
    M0 = Q(cert["M0"])
    edges = [(int(p), int(c), Q(u), Q(mc)) for p, c, u, mc in cert["edges"]]
    leaf_probs = {int(k): Q(v) for k, v in cert["leaf_probs"].items()}
    q_bounds = {int(k): Q(v) for k, v in cert["q_bounds"].items()}
    mu = [Q(x) for x in cert["mu"]]

    N_sub = len(edges)
    N_nodes = 1 + N_sub
    m = 2 * N_sub + 1
    leaves = set(leaf_probs.keys())

    # 1. Tree structure & strict positivity of all masses, connectors, probabilities
    edge_of = {c: (p, u, mc) for p, c, u, mc in edges}
    parent_of = {c: p for p, c, u, mc in edges}
    check(N_sub > 0 and set(edge_of.keys()) == set(range(1, N_nodes)), "Node IDs must be 1..N_sub")
    check(all(0 <= p < c for p, c, _, _ in edges), "Edges must satisfy topological order 0 <= parent < child")
    Ms = [M0] + [edge_of[c][2] for c in range(1, N_nodes)]
    check(all(Q(0) < mc < Q(1) for mc in Ms), "All relative masses must lie in (0, 1)")
    check(all(u > Q(0) for _, _, u, _ in edges), "All connectors u_c must be strictly positive")
    check(all(0 < lf < N_nodes for lf in leaves), "Leaf IDs must lie in 1..N_sub")
    check(all(w > Q(0) for w in leaf_probs.values()) and sum(leaf_probs.values()) == Q(1), "Invalid leaf_probs")
    parents_set = set(parent_of.values())
    check(leaves.isdisjoint(parents_set), "Leaves must have no outgoing edges")

    # Root-to-leaf paths, exact total mass == 1, node_prob, t_rel
    node_prob = {0: Q(1)}
    paths = {}
    t_rel = [Q(0)] * N_nodes
    for lf, wk in leaf_probs.items():
        path = []
        visited = set()
        cur = lf
        while cur != 0:
            check(cur not in visited and cur in parent_of, f"Malformed or cyclic path from leaf {lf}")
            visited.add(cur)
            path.append(cur)
            cur = parent_of[cur]
        path.reverse()
        paths[lf] = path
        Sc = M0
        for nid in path:
            node_prob[nid] = node_prob.get(nid, Q(0)) + wk
            _, uj, Mj = edge_of[nid]
            Sc += uj + Mj
            t_rel[nid] = Sc - M0
        check(Sc == Q(1), f"Path to leaf {lf} has total mass {Sc} != 1")
    check(set(node_prob.keys()) == set(range(N_nodes)), "Every node must lie on a root-to-leaf path")

    # 2. Exact integer-power cost contraction
    cost_ub = Q(0)
    for b in range(N_nodes):
        qb = q_bounds[b]
        check(qb > Q(0), f"Nonpositive q_bound for node {b}")
        check(qb ** p_num >= Ms[b] ** p_den, f"q_bound failed for node {b}")
        cost_ub += node_prob[b] * qb
    check(cost_ub < Q(1), f"Cost contraction failed: {cost_ub} >= 1")

    # 3. Full m x m exact rational matrices S0, Mk and exact p_target, p_cols
    def evec(idx):
        v = [Q(0)] * m
        v[idx] = Q(1)
        return v

    ey = [[Q(0)] * m] + [evec(i) for i in range(N_sub)]
    eg = [evec(N_sub + i) for i in range(N_nodes)]

    p_target = [Q(0)] * N_sub
    S0 = zmat(m)
    for lf, wk in leaf_probs.items():
        path = paths[lf]
        Sc = M0
        add_outer(S0, eg[0], eg[0], wk * (M0 ** 2 - edge_of[path[0]][1] ** 2))
        for j, nid in enumerate(path):
            prev, uj, Mj = edge_of[nid]
            cp = Q(2) * wk * (Sc + uj)
            if prev >= 1:
                p_target[prev - 1] += cp
            p_target[nid - 1] -= cp
            Sc += uj + Mj
            if j < len(path) - 1:
                u_next = edge_of[path[j + 1]][1]
                add_outer(S0, eg[nid], eg[nid], wk * (Mj ** 2 - u_next ** 2))
            else:
                add_outer(S0, eg[nid], eg[nid], -wk * (Q(1) - Mj ** 2))

    p_cols = []
    M_list = []
    for p_id, c_id, u_in, M_c in edges:
        xin = [ey[p_id][r] - u_in * eg[p_id][r] for r in range(m)]
        for v in range(N_nodes):
            pv = [Q(0)] * N_sub
            pv[c_id - 1] -= Q(2) * M_c
            if v >= 1:
                pv[v - 1] += Q(2) * M_c
            d1 = [xin[r] - ey[v][r] for r in range(m)]
            d2 = [ey[c_id][r] - ey[v][r] for r in range(m)]
            Mk = zmat(m)
            add_outer(Mk, d1, d1, Q(1))
            add_outer(Mk, d2, d2, Q(-1))
            add_outer(Mk, eg[c_id], eg[c_id], -(M_c ** 2))
            p_cols.append(pv)
            M_list.append(Mk)

    for i in range(N_nodes):
        if i in leaves:
            continue
        for j in range(N_nodes):
            if i == j:
                continue
            pv = [Q(0)] * N_sub
            if j >= 1:
                pv[j - 1] += Q(1)
            if i >= 1:
                pv[i - 1] -= Q(1)
            dy = [ey[j][r] - ey[i][r] for r in range(m)]
            Mk = zmat(m)
            add_outer(Mk, eg[i], dy, Q(-1, 2))
            add_outer(Mk, dy, eg[i], Q(-1, 2))
            p_cols.append(pv)
            M_list.append(Mk)

    check(len(mu) == len(M_list), f"Expected {len(M_list)} multipliers, got {len(mu)}")
    check(all(x >= Q(0) for x in mu), "Found negative multiplier")

    # 4. Exact linear p_i matching
    for r in range(N_sub):
        lhs = sum(p_cols[k][r] * mu[k] for k in range(len(mu)))
        check(lhs == p_target[r], f"p_target mismatch at row {r}")

    # 5. Full m x m matrix S = S0 - sum mu_k M_k and exact symmetry
    S = [[S0[r][c] - sum(mu[k] * M_list[k][r][c] for k in range(len(mu))) for c in range(m)] for r in range(m)]
    for r in range(m):
        for c in range(m):
            check(S[r][c] == S[c][r], f"S not symmetric at ({r},{c})")

    # 6. Leaf gradient rows/cols purely diagonal and >= 0
    leaf_g_indices = sorted(N_sub + lf for lf in leaves)
    for gl in leaf_g_indices:
        check(S[gl][gl] >= Q(0), f"Negative leaf grad diagonal at {gl}")
        for j in range(m):
            if j != gl:
                check(S[gl][j] == Q(0) and S[j][gl] == Q(0), f"Nonzero off-diag on leaf grad ({gl},{j})")

    # 7. Exact nullspace S_k @ u_k == 0 and exact rational LDL^T on top-left (m_k-1)x(m_k-1)
    keep_idx = [i for i in range(m) if i not in set(leaf_g_indices)]
    m_k = len(keep_idx)
    u_lin_full = [-t_rel[i] for i in range(1, N_nodes)] + [Q(1)] * N_nodes
    u_k = [u_lin_full[i] for i in keep_idx]
    check(u_k[-1] == Q(1), "Last coordinate of u_k must be 1")

    S_k = [[S[keep_idx[r]][keep_idx[c]] for c in range(m_k)] for r in range(m_k)]
    for r in range(m_k):
        check(sum(S_k[r][c] * u_k[c] for c in range(m_k)) == Q(0), f"Nullspace failed at row {r}")

    m_sub = m_k - 1
    check(m_sub == expected["rank"], f"{name}: unexpected rank {m_sub}")
    L = zmat(m_sub)
    D = [Q(0)] * m_sub
    for j in range(m_sub):
        L[j][j] = Q(1)
        sd = S_k[j][j] - sum((L[j][k] ** 2) * D[k] for k in range(j))
        check(sd > Q(0), f"Pivot D[{j}] <= 0")
        D[j] = sd
        for i in range(j + 1, m_sub):
            L[i][j] = (S_k[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]

    for i in range(m_sub):
        for j in range(m_sub):
            recon = sum(L[i][k] * D[k] * L[j][k] for k in range(min(i, j) + 1))
            check(recon == S_k[i][j], f"LDL^T mismatch at ({i},{j})")

    # 8. Deterministic horizon check (Swap-Sym multiset invariance)
    path_multisets = [sorted([M0] + [edge_of[nid][2] for nid in paths[lf]]) for lf in sorted(leaves)]
    det_horizon = all(ms == path_multisets[0] for ms in path_multisets)
    check(det_horizon == expected["det_horizon"], f"{name}: det_horizon={det_horizon} != {expected['det_horizon']}")

    # 9. Exact M_base and exact integer-power verification of K_num / K_den over 1 <= k < M_base
    m_min = min(Ms)
    M_base = (m_min.denominator + m_min.numerator - 1) // m_min.numerator
    check(m_min * M_base >= Q(1) and m_min * (M_base - 1) < Q(1), "M_base definition failed")
    K_q = Q(expected["K"])
    check(K_q > Q(0), "K must be strictly positive")
    for k in range(1, M_base):
        # Verify (k + 1) <= K_q * k^(p_den / p_num)  <=>  (k + 1)^p_num <= K_q^p_num * k^p_den
        check(Q(k + 1) ** p_num <= (K_q ** p_num) * (Q(k) ** p_den), f"K bound failed at k={k}")

    print(f"[PASS 100% EXACT Q] {name}")
    print(f"  Exponent p = {p_num}/{p_den} ({fmt_dec_ceil(Q(p_num, p_den), 6)})  |  Exact cost UB < 1: {fmt_dec_ceil(cost_ub, 8)}")
    print(f"  Full S = {m}x{m}, rank = {m_sub} positively rational-weighted squares, D_j > 0: {[fmt_dec_ceil(d, 6) for d in D]}")
    print(f"  Leaf grad diags: { {lf: str(S[N_sub+lf][N_sub+lf]) for lf in sorted(leaves)} }")
    print(f"  Deterministic horizon: {det_horizon}  |  M_base = {M_base}  |  Verified K = {K_q}")


if __name__ == "__main__":
    MANIFEST = [
        {"p": (129, 100), "rank": 4, "det_horizon": False, "K": "2"},
        {"p": (32, 25),   "rank": 6, "det_horizon": True,  "K": "2"},
        {"p": (13, 10),   "rank": 10, "det_horizon": False, "K": "21/10"},
    ]
    certs_path = Path(__file__).resolve().parent.parent / "certificates" / "certs_exact.json"
    certs = json.loads(certs_path.read_text(encoding="utf-8"), parse_float=reject_float)
    check(len(certs) == len(MANIFEST), f"Expected {len(MANIFEST)} certificates, got {len(certs)}")
    for c, exp in zip(certs, MANIFEST):
        verify_cert(c, exp)
    print("\nALL 3 MANIFEST CERTIFICATES PASSED 100% EXACT RATIONAL VERIFICATION (ZERO FLOATS, PYTHON -O SAFE)!")
