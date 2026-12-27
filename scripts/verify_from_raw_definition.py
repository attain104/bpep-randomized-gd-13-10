#!/usr/bin/env python3
"""
Independent From-Scratch Exact Rational Trajectory & Identity Verifier.
Zero floating-point arithmetic, hardened against `python -O`.

Does NOT trust any algebraic simplification in `verify_certificates.py`:
- Runs actual multi-step GD trajectories in R^3 on exact rational 1-smooth convex
  quadratics AND arbitrary rational vector/value assignments at multiple non-unit
  finite scales M in {25, 137/3, 1000/7}.
- Evaluates C_0, C_b, C_{tot, leaf} DIRECTLY from the raw step-by-step definition:
      C = sum_{i=k}^{e-1} h_i [2(f_i - f_e) + (1 - h_i) ||g_i||^2] - M(M - 1)||g_e||^2.
- Evaluates I_block(c, v) DIRECTLY from both its closed form and its telescoping
  support-inequality sum, asserting exact Fraction(0) discrepancy.
- Evaluates the weighted sum of squared norms in R^3 directly from the LDL^T factors
  and verifies EXACT Fraction(0) residual for the global pathwise B-PEP identity across
  all 3 certificates, all 3 scales, and both test families!
"""
import json
from fractions import Fraction as Q
from pathlib import Path


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"RAW VERIFICATION FAILED: {msg}")


def reject_float(s):
    raise RuntimeError(f"Floating-point literal disallowed in certificate JSON: {s}")


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def norm2(u):
    return dot(u, u)


def vsub(u, v):
    return [a - b for a, b in zip(u, v)]


def vadd(u, v):
    return [a + b for a, b in zip(u, v)]


def vscale(s, u):
    return [s * a for a in u]


def matvec(A, x):
    return [dot(row, x) for row in A]


def raw_credit(steps, fs, gs):
    """Evaluate signed block credit C strictly from its raw step-by-step definition."""
    e = len(steps)
    check(len(fs) == e + 1 and len(gs) == e + 1, "Length mismatch in raw_credit")
    M = Q(1) + sum(steps, Q(0))
    f_e = fs[-1]
    G_e = norm2(gs[-1])
    total = Q(0)
    for i in range(e):
        h = steps[i]
        total += h * (Q(2) * (fs[i] - f_e) + (Q(1) - h) * norm2(gs[i]))
    total -= M * (M - Q(1)) * G_e
    return M, total


def raw_i_block(x_in, steps, xs, fs, gs, v, w):
    """Evaluate I_block from its closed form AND verify exact equality with its telescoping sum."""
    M, C = raw_credit(steps, fs, gs)
    y_e = vsub(xs[-1], gs[-1])
    G_e = norm2(gs[-1])
    p_e = fs[-1] - G_e / Q(2)
    closed = norm2(vsub(x_in, v)) - norm2(vsub(y_e, v)) - Q(2) * M * (p_e - w) - (M ** 2) * G_e - C

    # Independent telescoping sum: 2 * sum_{i=0}^e beta_i [w - p_i - <g_i, v - y_i>]
    tele = Q(0)
    e = len(steps)
    for i in range(e + 1):
        beta = steps[i] if i < e else Q(1)
        y_i = vsub(xs[i], gs[i])
        p_i = fs[i] - norm2(gs[i]) / Q(2)
        tele += Q(2) * beta * (w - p_i - dot(gs[i], vsub(v, y_i)))
    check(closed == tele, f"Pathwise block telescoping identity mismatch: {closed} != {tele}")
    return closed


def raw_i_sup(y_i, g_i, p_i, y_j, p_j):
    return p_j - p_i - dot(g_i, vsub(y_j, y_i))


def extract_ldlt_from_cert(cert):
    """Extract (keep_idx, u_k, L, D, leaf_diags) purely in exact Q from cert."""
    M0 = Q(cert["M0"])
    edges = [(int(p), int(c), Q(u), Q(mc)) for p, c, u, mc in cert["edges"]]
    leaf_probs = {int(k): Q(v) for k, v in cert["leaf_probs"].items()}
    mu = [Q(x) for x in cert["mu"]]
    check(all(x >= Q(0) for x in mu), "Found negative multiplier in raw verifier")
    N_sub = len(edges)
    N_nodes = 1 + N_sub
    m = 2 * N_sub + 1
    leaves = set(leaf_probs.keys())
    edge_of = {c: (p, u, mc) for p, c, u, mc in edges}
    parent_of = {c: p for p, c, u, mc in edges}

    paths = {}
    t_rel = [Q(0)] * N_nodes
    for lf in leaf_probs:
        path = []
        cur = lf
        while cur != 0:
            path.append(cur)
            cur = parent_of[cur]
        path.reverse()
        paths[lf] = path
        Sc = M0
        for nid in path:
            _, uj, Mj = edge_of[nid]
            Sc += uj + Mj
            t_rel[nid] = Sc - M0

    def zmat(d):
        return [[Q(0)] * d for _ in range(d)]

    def add_outer(M, v1, v2, coeff):
        for r in range(m):
            a = v1[r]
            if a == 0:
                continue
            ca = coeff * a
            for c in range(m):
                b = v2[c]
                if b != 0:
                    M[r][c] += ca * b

    def evec(idx):
        v = [Q(0)] * m
        v[idx] = Q(1)
        return v

    ey = [[Q(0)] * m] + [evec(i) for i in range(N_sub)]
    eg = [evec(N_sub + i) for i in range(N_nodes)]

    S0 = zmat(m)
    for lf, wk in leaf_probs.items():
        path = paths[lf]
        add_outer(S0, eg[0], eg[0], wk * (M0 ** 2 - edge_of[path[0]][1] ** 2))
        for j, nid in enumerate(path):
            _, _, Mj = edge_of[nid]
            if j < len(path) - 1:
                add_outer(S0, eg[nid], eg[nid], wk * (Mj ** 2 - edge_of[path[j + 1]][1] ** 2))
            else:
                add_outer(S0, eg[nid], eg[nid], -wk * (Q(1) - Mj ** 2))

    M_list = []
    for p_id, c_id, u_in, M_c in edges:
        xin = [ey[p_id][r] - u_in * eg[p_id][r] for r in range(m)]
        for v in range(N_nodes):
            d1 = [xin[r] - ey[v][r] for r in range(m)]
            d2 = [ey[c_id][r] - ey[v][r] for r in range(m)]
            Mk = zmat(m)
            add_outer(Mk, d1, d1, Q(1))
            add_outer(Mk, d2, d2, Q(-1))
            add_outer(Mk, eg[c_id], eg[c_id], -(M_c ** 2))
            M_list.append(Mk)
    for i in range(N_nodes):
        if i in leaves:
            continue
        for j in range(N_nodes):
            if i == j:
                continue
            dy = [ey[j][r] - ey[i][r] for r in range(m)]
            Mk = zmat(m)
            add_outer(Mk, eg[i], dy, Q(-1, 2))
            add_outer(Mk, dy, eg[i], Q(-1, 2))
            M_list.append(Mk)

    S = [[S0[r][c] - sum(mu[k] * M_list[k][r][c] for k in range(len(mu))) for c in range(m)] for r in range(m)]
    leaf_g_set = {N_sub + lf for lf in leaves}
    keep_idx = [i for i in range(m) if i not in leaf_g_set]
    m_k = len(keep_idx)
    u_lin_full = [-t_rel[i] for i in range(1, N_nodes)] + [Q(1)] * N_nodes
    u_k = [u_lin_full[i] for i in keep_idx]
    S_k = [[S[keep_idx[r]][keep_idx[c]] for c in range(m_k)] for r in range(m_k)]
    m_sub = m_k - 1
    L = zmat(m_sub)
    D = [Q(0)] * m_sub
    for j in range(m_sub):
        L[j][j] = Q(1)
        D[j] = S_k[j][j] - sum((L[j][k] ** 2) * D[k] for k in range(j))
        check(D[j] > Q(0), f"Non-positive pivot D[{j}]")
        for i in range(j + 1, m_sub):
            L[i][j] = (S_k[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
    leaf_diags = {lf: S[N_sub + lf][N_sub + lf] for lf in leaves}
    return keep_idx, u_k, L, D, leaf_diags, paths


def test_cert_raw(cert, M_scale, mode):
    """Run full multi-step tree trajectories at exact rational scale M_scale in R^3."""
    M0_rel = Q(cert["M0"])
    edges = [(int(p), int(c), Q(u), Q(mc)) for p, c, u, mc in cert["edges"]]
    leaf_probs = {int(k): Q(v) for k, v in cert["leaf_probs"].items()}
    mu = [Q(x) for x in cert["mu"]]
    check(all(x >= Q(0) for x in mu), "Found negative multiplier in raw verifier")
    N_sub = len(edges)
    N_nodes = 1 + N_sub
    leaves = set(leaf_probs.keys())
    edge_of = {c: (p, u, mc) for p, c, u, mc in edges}

    keep_idx, u_k, L, D, leaf_diags, paths = extract_ldlt_from_cert(cert)

    # Exact rational 1-smooth convex quadratic f(x) = 1/2 x^T A x + b^T x in R^3.
    # Orthogonal Householder reflection U = I - 2 v v^T with unit vector v = (1, -2, 1)^T / sqrt(6),
    # i.e. U = (1/3) * [[2, 2, -1], [2, -1, 2], [-1, 2, 2]], and eigenvalues in (0, 1].
    U = [
        [Q(2, 3), Q(2, 3), Q(-1, 3)],
        [Q(2, 3), Q(-1, 3), Q(2, 3)],
        [Q(-1, 3), Q(2, 3), Q(2, 3)],
    ]
    eigs = [Q(4, 5), Q(2, 5), Q(1, 13)]  # all in (0, 1] -> strictly 1-smooth & convex!
    A = [[sum(U[k][i] * eigs[k] * U[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    b_vec = [Q(3, 7), Q(-5, 11), Q(2, 5)]

    def eval_f_g(x, tag):
        if mode == "smooth_convex_quad":
            Ax = matvec(A, x)
            f_val = dot(x, Ax) / Q(2) + dot(b_vec, x)
            g_val = vadd(Ax, b_vec)
            return f_val, g_val
        else:
            # Arbitrary non-convex rational values/gradients to test PURE ALGEBRAIC identity!
            f_val = Q(17 * tag + 5, 13) + dot(x, [Q(1, 7), Q(-2, 5), Q(3, 11)])
            g_val = [Q((tag * 3 + 1) % 11 - 5, 7), Q((tag * 5 + 2) % 13 - 6, 9), Q((tag * 7 + 3) % 7 - 3, 5)]
            return f_val, g_val

    def run_block(x_in, M_blk, node_id, tag_base):
        """Run a multi-step block of EXACT mass M_blk."""
        check(M_blk >= Q(1), f"Block mass {M_blk} < 1 at scale {M_scale}")
        if mode == "smooth_convex_quad":
            # Use equal steps h <= 1 (valid base-case block -> C_b >= 0!)
            # n = ceil(M_blk), e = n - 1 equal steps
            n_obs = (M_blk.numerator + M_blk.denominator - 1) // M_blk.denominator
            e_steps = n_obs - 1
            steps = [(M_blk - Q(1)) / Q(e_steps)] * e_steps if e_steps > 0 else []
        else:
            # Use non-uniform arbitrary 3-step block summing to M_blk - 1 (tests non-equal steps!)
            rem = M_blk - Q(1)
            steps = [rem * Q(2, 7), rem * Q(3, 7), rem * Q(2, 7)]

        xs = [list(x_in)]
        fs = []
        gs = []
        for idx, h in enumerate(steps):
            fv, gv = eval_f_g(xs[-1], tag_base + idx)
            fs.append(fv)
            gs.append(gv)
            xs.append(vsub(xs[-1], vscale(h, gv)))
        fv, gv = eval_f_g(xs[-1], tag_base + len(steps))
        fs.append(fv)
        gs.append(gv)
        M_chk, C_val = raw_credit(steps, fs, gs)
        check(M_chk == M_blk, f"Mass mismatch {M_chk} != {M_blk}")
        if mode == "smooth_convex_quad":
            check(C_val >= Q(0), f"Equal-step base block credit negative: {C_val}")
        return {"x_in": x_in, "steps": steps, "xs": xs, "fs": fs, "gs": gs, "M": M_blk, "C": C_val}

    # Run root block 0 and all child blocks across ALL branches simultaneously (ghost coupling!)
    x0 = [Q(11, 3), Q(-7, 5), Q(13, 4)]
    blocks = {}
    blocks[0] = run_block(x0, M0_rel * M_scale, 0, 100)
    # Process in topological order (since parent < child in all certificates)
    for p_id, c_id, u_rel, m_rel in edges:
        pb = blocks[p_id]
        h_conn = Q(1) + u_rel * M_scale
        x_in_c = vsub(pb["xs"][-1], vscale(h_conn, pb["gs"][-1]))
        blocks[c_id] = run_block(x_in_c, m_rel * M_scale, c_id, 1000 * (c_id + 1))

    # Extract endpoint shifted coordinates (y_b, g_b, p_b)
    ys = [vsub(blocks[b]["xs"][-1], blocks[b]["gs"][-1]) for b in range(N_nodes)]
    gs_end = [blocks[b]["gs"][-1] for b in range(N_nodes)]
    ps = [blocks[b]["fs"][-1] - norm2(gs_end[b]) / Q(2) for b in range(N_nodes)]

    # Compute raw concatenated C_{tot, leaf} along EVERY root-to-leaf path from scratch!
    C_tot_leaf = {}
    for lf in leaves:
        path = paths[lf]
        full_steps = list(blocks[0]["steps"])
        full_fs = list(blocks[0]["fs"])
        full_gs = list(blocks[0]["gs"])
        for nid in path:
            p_id, u_rel, _ = edge_of[nid]
            h_conn = Q(1) + u_rel * M_scale
            full_steps.append(h_conn)
            # Note: blocks[nid] starts right after the connector step from p_id's endpoint!
            full_steps.extend(blocks[nid]["steps"])
            full_fs.extend(blocks[nid]["fs"])
            full_gs.extend(blocks[nid]["gs"])
        M_tot, C_tot = raw_credit(full_steps, full_fs, full_gs)
        check(M_tot == M_scale, f"Path to leaf {lf} total mass {M_tot} != {M_scale}")
        C_tot_leaf[lf] = C_tot

    # LHS of the global pathwise B-PEP identity: sum_{leaf} w_leaf * C_{tot, leaf}
    lhs = sum(leaf_probs[lf] * C_tot_leaf[lf] for lf in leaves)

    # RHS computed DIRECTLY from raw definitions + LDL^T weighted sum of squares in R^3!
    node_prob = {0: Q(1)}
    for lf, wk in leaf_probs.items():
        for nid in paths[lf]:
            node_prob[nid] = node_prob.get(nid, Q(0)) + wk

    idx_mu = 0
    alpha_sum = {b: Q(0) for b in range(1, N_nodes)}
    iblock_weighted = Q(0)
    for p_id, c_id, u_rel, m_rel in edges:
        blk = blocks[c_id]
        for v in range(N_nodes):
            a_cv = mu[idx_mu]
            idx_mu += 1
            alpha_sum[c_id] += a_cv
            ib = raw_i_block(blk["x_in"], blk["steps"], blk["xs"], blk["fs"], blk["gs"], ys[v], ps[v])
            if mode == "smooth_convex_quad":
                check(ib >= Q(0), f"I_block({c_id}, {v}) < 0 on smooth convex quad: {ib}")
            iblock_weighted += a_cv * ib

    isup_weighted = Q(0)
    for i in range(N_nodes):
        if i in leaves:
            continue
        for j in range(N_nodes):
            if i == j:
                continue
            b_ij = mu[idx_mu]
            idx_mu += 1
            isup = raw_i_sup(ys[i], gs_end[i], ps[i], ys[j], ps[j])
            if mode == "smooth_convex_quad":
                check(isup >= Q(0), f"I_sup({i}, {j}) < 0 on smooth convex quad: {isup}")
            isup_weighted += b_ij * M_scale * isup

    check(idx_mu == len(mu), "Multiplier count mismatch")

    # Weighted sum of squared norms in R^3 from LDL^T + leaf_diags!
    # Rescaled vector z = (y_1 - y_0, ..., y_{N_sub} - y_0, M*g_0, ..., M*g_{N_sub})
    z_vecs = [vsub(ys[b], ys[0]) for b in range(1, N_nodes)] + [vscale(M_scale, gs_end[b]) for b in range(N_nodes)]
    z_keep = [z_vecs[i] for i in keep_idx]
    m_k = len(keep_idx)
    m_sub = m_k - 1
    z_last = z_keep[-1]
    w_vecs = [vsub(z_keep[a], vscale(u_k[a], z_last)) for a in range(m_sub)]

    sos_val = Q(0)
    for j in range(m_sub):
        # Linear combination sum_{a=j}^{m_sub-1} L[a][j] * w_vecs[a]
        lin_vec = [Q(0), Q(0), Q(0)]
        for a in range(j, m_sub):
            lin_vec = vadd(lin_vec, vscale(L[a][j], w_vecs[a]))
        sos_val += D[j] * norm2(lin_vec)
    for lf, ld in leaf_diags.items():
        sos_val += ld * norm2(vscale(M_scale, gs_end[lf]))
    check(sos_val >= Q(0), f"SOS term negative: {sos_val}")

    rhs = (
        blocks[0]["C"]
        + sum((node_prob[b] + alpha_sum[b]) * blocks[b]["C"] for b in range(1, N_nodes))
        + iblock_weighted
        + isup_weighted
        + sos_val
    )

    check(lhs == rhs, f"EXACT PATHWISE IDENTITY RESIDUAL NONZERO for {cert['name']} at M={M_scale} ({mode}): diff={lhs - rhs}")


if __name__ == "__main__":
    certs_path = Path(__file__).resolve().parent.parent / "certificates" / "certs_exact.json"
    certs = json.loads(certs_path.read_text(encoding="utf-8"), parse_float=reject_float)
    scales = [Q(25), Q(137, 3), Q(1000, 7)]
    modes = ["smooth_convex_quad", "arbitrary_nonconvex_algebraic"]
    total_tests = 0
    for cert in certs:
        for M_scale in scales:
            for mode in modes:
                test_cert_raw(cert, M_scale, mode)
                total_tests += 1
        print(f"[PASS EXACT 0/1 RESIDUAL] {cert['name']} across {len(scales)} non-unit scales x {len(modes)} modes (R^3 multi-step raw trajectories)")
    print(f"\nALL {total_tests} INDEPENDENT FROM-SCRATCH EXACT RATIONAL TESTS PASSED WITH RESIDUAL == 0/1!")
