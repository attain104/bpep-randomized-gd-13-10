#!/usr/bin/env python3
"""
Generates `08_randomized_gd_bpep/lean/BpepGd/Certificates.lean` from `certificates/certs_exact.json`.
All 3 certified exact rational certificates (4-Block Comb 129/100, 5-Block Swap-Sym 32/25,
8-Block Comb 13/10) are emitted as pure functional integer-cleared exact identities checked directly
by the Lean 4.37.1 kernel (`by decide`, ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms).
"""
import json
import math
import sys
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from verify_from_raw_definition import extract_ldlt_from_cert


def build_cert_lean_block(cert, cname, K_num, K_den, exp_det_horizon):
    p_num = int(cert["p_num"])
    p_den = int(cert["p_den"])
    M0 = Q(cert["M0"])
    edges = [(int(p), int(c), Q(u), Q(mc)) for p, c, u, mc in cert["edges"]]
    leaf_probs = {int(k): Q(v) for k, v in cert["leaf_probs"].items()}
    q_bounds = {int(k): Q(v) for k, v in cert["q_bounds"].items()}
    mu = [Q(x) for x in cert["mu"]]

    N_sub = len(edges)
    N_nodes = 1 + N_sub
    m = 2 * N_sub + 1
    leaves = sorted(leaf_probs.keys())
    leaf_set = set(leaves)
    edge_of = {c: (p, u, mc) for p, c, u, mc in edges}
    parent_of = {c: p for p, c, u, mc in edges}
    Ms = [M0] + [edge_of[c][2] for c in range(1, N_nodes)]

    P_SCALE = 10000
    Q_SCALE = 10**8
    assert all((mc * P_SCALE).denominator == 1 for mc in Ms)
    assert all((u * P_SCALE).denominator == 1 for _, _, u, _ in edges)
    assert all((w * P_SCALE).denominator == 1 for w in leaf_probs.values())
    assert all((qb * Q_SCALE).denominator == 1 for qb in q_bounds.values())

    paths = {}
    for lf in leaf_probs:
        path = []
        cur = lf
        while cur != 0:
            path.append(cur)
            cur = parent_of[cur]
        path.reverse()
        paths[lf] = path

    keep_idx, u_k, L, D, leaf_diags, _ = extract_ldlt_from_cert(cert)
    m_k = len(keep_idx)
    m_sub = m_k - 1

    D_mu = 1
    for x in mu:
        D_mu = math.lcm(D_mu, x.denominator)
    mu_int = [int(x * D_mu) for x in mu]
    assert all(x >= 0 for x in mu_int)

    S_SCALE = 2 * (P_SCALE ** 3) * D_mu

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
        if i in leaf_set:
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
    S_sub = [[S[keep_idx[r]][keep_idx[c]] for c in range(m_sub)] for r in range(m_sub)]

    col_lcms = [math.lcm(*[L[i][j].denominator for i in range(m_sub)]) for j in range(m_sub)]
    V_int = [[int(L[i][j] * col_lcms[j]) for j in range(m_sub)] for i in range(m_sub)]
    ws = [D[j] / (col_lcms[j] ** 2) for j in range(m_sub)]
    B_lcm = S_SCALE
    for w in ws:
        B_lcm = math.lcm(B_lcm, w.denominator)
    W_int = [int(w * B_lcm) for w in ws]
    assert all(x > 0 for x in W_int)
    S_to_B = B_lcm // S_SCALE
    assert S_to_B * S_SCALE == B_lcm

    for i in range(m_sub):
        for j in range(m_sub):
            s_ij = int(S_sub[i][j] * S_SCALE)
            assert s_ij * S_to_B == sum(W_int[k] * V_int[i][k] * V_int[j][k] for k in range(m_sub))

    m_min = min(Ms)
    M_base = (m_min.denominator + m_min.numerator - 1) // m_min.numerator

    edges_lean = ", ".join(f"({p}, {c}, {int(u * P_SCALE)}, {int(mc * P_SCALE)})" for p, c, u, mc in edges)
    lprobs_lean = ", ".join(f"({lf}, {int(leaf_probs[lf] * P_SCALE)})" for lf in leaves)
    qbounds_lean = ", ".join(f"{int(q_bounds[b] * Q_SCALE)}" for b in range(N_nodes))
    mu_lean = ", ".join(str(x) for x in mu_int)
    W_lean = ", ".join(str(x) for x in W_int)
    V_lean = ", ".join("[" + ", ".join(str(V_int[i][j]) for j in range(m_sub)) + "]" for i in range(m_sub))

    return f"""
/-- Exact rational certificate `{cert['name']}` (`p = {p_num}/{p_den}`, rank `{m_sub}`). -/
def {cname} : RawCert where
  pNum := {p_num}
  pDen := {p_den}
  m0 := {int(M0 * P_SCALE)}
  edges := [{edges_lean}]
  leafProbs := [{lprobs_lean}]
  qBounds := [{qbounds_lean}]
  dMu := {D_mu}
  muInt := [{mu_lean}]
  mBase := {M_base}
  kNum := {K_num}
  kDen := {K_den}
  expectDetHorizon := {"true" if exp_det_horizon else "false"}
  sToB := {S_to_B}
  wInt := [{W_lean}]
  vInt := [{V_lean}]

set_option maxRecDepth 200000 in
theorem {cname}_verified : verifyCert {cname} = true := by
  decide
"""


HEADER = r"""import BpepGd.AlgebraCore
import BpepGd.InductionRate

/-!
# BpepGd.Certificates — Pure-Kernel Verification of All 3 Certified B-PEP Certificates

Verified directly by the Lean 4.37.1 kernel (`by decide`, ZERO `native_decide`, ZERO `sorry`,
ZERO custom axioms, ZERO floating-point arithmetic):
1. `cert4Block_129_100`: 4-Block Comb (`p = 129/100 = 1.290`, rank 4, `M_base = 13`, `K = 2`)
2. `cert5Block_SwapSym_32_25`: 5-Block Swap-Sym (`p = 32/25 = 1.280`, rank 6, `M_base = 10`, `K = 2`,
   100% deterministic horizon verified via identical child-mass multisets!)
3. `cert8Block_13_10`: 8-Block Comb (`p = 13/10 = 1.300`, rank 10, `M_base = 21`, `K = 21/10`)
-/

namespace BpepGd

def pScale : Int := 10000
def qScale : Nat := 100000000

structure RawCert where
  pNum : Nat
  pDen : Nat
  m0 : Int
  edges : List (Nat × Nat × Int × Int)
  leafProbs : List (Nat × Int)
  qBounds : List Nat
  dMu : Nat
  muInt : List Int
  mBase : Nat
  kNum : Nat
  kDen : Nat
  expectDetHorizon : Bool
  sToB : Int
  wInt : List Int
  vInt : List (List Int)

def getI : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getI xs n

def getN : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getN xs n

def getL : List (List Int) → Nat → List Int
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getL xs n

def findEdge : List (Nat × Nat × Int × Int) → Nat → Option (Nat × Int × Int)
  | [], _ => none
  | (p, c, u, mc) :: rest, target =>
      if c == target then some (p, u, mc) else findEdge rest target

def pathToRoot (edges : List (Nat × Nat × Int × Int)) : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, cur =>
      match findEdge edges cur with
      | some (p, _, _) => pathToRoot edges fuel p ++ [cur]
      | none => []

def insertInt (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertInt x ys

def sortInts : List Int → List Int
  | [] => []
  | x :: xs => insertInt x (sortInts xs)

def noDupsNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupsNat xs

/-- Pure O(1) basis entries: `ey i r` for `y_i - y_0` and `eg i r` for `g_i`. -/
def eyVal (i r : Nat) : Int :=
  if i == 0 then 0 else if r + 1 == i then 1 else 0

def egVal (nSub i r : Nat) : Int :=
  if r == nSub + i then 1 else 0

/-- Pure recursive sum of `p_target` contribution along a root-to-leaf path for row `rowIdx` (0-based, node = rowIdx+1). -/
def pathPTarget (edges : List (Nat × Nat × Int × Int)) (wk : Int) (rowNode : Nat) :
    Int → List Nat → Int
  | _, [] => 0
  | sc, nid :: rest =>
      match findEdge edges nid with
      | some (prev, uj, mj) =>
          let cp := 2 * wk * (sc + uj)
          let delta := (if prev == rowNode then cp else 0) - (if nid == rowNode then cp else 0)
          delta + pathPTarget edges wk rowNode (sc + uj + mj) rest
      | none => 0

/-- Pure recursive `S0` contribution along a path (only diagonal on gradient coordinates `nSub + node`). -/
def pathS0Diag (edges : List (Nat × Nat × Int × Int)) (wk dMu2 : Int) (node : Nat) :
    List Nat → Int
  | [] => 0
  | [nid] =>
      if nid == node then
        match findEdge edges nid with
        | some (_, _, mj) => -(wk * (pScale * pScale - mj * mj) * dMu2)
        | none => 0
      else 0
  | nid :: nxt :: rest =>
      let here :=
        if nid == node then
          match findEdge edges nid, findEdge edges nxt with
          | some (_, _, mj), some (_, unxt, _) => wk * (mj * mj - unxt * unxt) * dMu2
          | _, _ => 0
        else 0
      here + pathS0Diag edges wk dMu2 node (nxt :: rest)

/-- Pure functional computation of entry `(r, col)` of `S_int = (2 * pScale^3 * dMu) * S`. -/
def computeSEntry (c : RawCert) (leafPaths : List (Nat × Int × List Nat))
    (nonLeaves : List Nat) (r col : Nat) : Int :=
  let nSub := c.edges.length
  let nNodes := nSub + 1
  let dMu2 : Int := 2 * Int.ofNat c.dMu
  -- 1. S0 contribution (purely diagonal on gradient indices >= nSub)
  let s0Val : Int :=
    if r == col && r ≥ nSub then
      let node := r - nSub
      leafPaths.foldl (fun acc (_, wk, path) =>
        if node == 0 then
          match path with
          | first :: _ =>
              match findEdge c.edges first with
              | some (_, u1, _) => acc + wk * (c.m0 * c.m0 - u1 * u1) * dMu2
              | none => acc
          | [] => acc
        else
          acc + pathS0Diag c.edges wk dMu2 node path) 0
    else 0

  -- 2. Subtract block multipliers (index k = eIdx * nNodes + v)
  let blockSub : Int :=
    (List.range nSub).foldl (fun accE eIdx =>
      match c.edges[eIdx]? with
      | none => accE
      | some (pId, cId, uIn, mc) =>
          let xinR := pScale * eyVal pId r - uIn * egVal nSub pId r
          let xinC := pScale * eyVal pId col - uIn * egVal nSub pId col
          let eyCR := pScale * eyVal cId r
          let eyCC := pScale * eyVal cId col
          let egCR := egVal nSub cId r
          let egCC := egVal nSub cId col
          let baseK := eIdx * nNodes
          (List.range nNodes).foldl (fun accV v =>
            let mk := getI c.muInt (baseK + v)
            if mk == 0 then accV
            else
              let eyVR := pScale * eyVal v r
              let eyVC := pScale * eyVal v col
              let d1R := xinR - eyVR
              let d1C := xinC - eyVC
              let d2R := eyCR - eyVR
              let d2C := eyCC - eyVC
              let mEntry := d1R * d1C - d2R * d2C - mc * mc * egCR * egCC
              accV - 2 * pScale * mk * mEntry) accE) 0

  -- 3. Subtract support multipliers (index starts at nSub * nNodes)
  let p3 : Int := pScale * pScale * pScale
  let nBlocks := nSub * nNodes
  let supPairs : List (Nat × Nat) :=
    nonLeaves.flatMap (fun i =>
      (List.range nNodes).filterMap (fun j => if i == j then none else some (i, j)))
  let supSub : Int :=
    (List.range supPairs.length).foldl (fun acc idx =>
      match supPairs[idx]? with
      | none => acc
      | some (i, j) =>
          let mk := getI c.muInt (nBlocks + idx)
          if mk == 0 then acc
          else
            let egIR := egVal nSub i r
            let egIC := egVal nSub i col
            let dyR := eyVal j r - eyVal i r
            let dyC := eyVal j col - eyVal i col
            let term := egIR * dyC + dyR * egIC
            if term == 0 then acc else acc + mk * p3 * term) 0

  s0Val + blockSub + supSub

/-- Pure functional linear potential check for row `r` (0-based, node = r + 1). -/
def checkPRow (c : RawCert) (leafPaths : List (Nat × Int × List Nat))
    (nonLeaves : List Nat) (r : Nat) : Bool :=
  let nSub := c.edges.length
  let nNodes := nSub + 1
  let rowNode := r + 1
  let pTarget : Int := leafPaths.foldl (fun (acc : Int) (_, wk, path) =>
    acc + pathPTarget c.edges wk rowNode c.m0 path) 0
  let lhsBlocks : Int :=
    (List.range nSub).foldl (fun (accE : Int) eIdx =>
      match c.edges[eIdx]? with
      | none => accE
      | some (_, cId, _, mc) =>
          let baseK := eIdx * nNodes
          (List.range nNodes).foldl (fun (accV : Int) v =>
            let mk := getI c.muInt (baseK + v)
            let coeff : Int := (if v == rowNode then 2 * mc else 0) - (if cId == rowNode then 2 * mc else 0)
            if coeff == 0 then accV else accV + mk * coeff * pScale) accE) 0
  let nBlocks := nSub * nNodes
  let supPairs : List (Nat × Nat) :=
    nonLeaves.flatMap (fun i =>
      (List.range nNodes).filterMap (fun j => if i == j then none else some (i, j)))
  let lhsSups : Int :=
    (List.range supPairs.length).foldl (fun (acc : Int) idx =>
      match supPairs[idx]? with
      | none => acc
      | some (i, j) =>
          let coeff : Int := (if j == rowNode then 1 else 0) - (if i == rowNode then 1 else 0)
          if coeff == 0 then acc
          else acc + getI c.muInt (nBlocks + idx) * coeff * pScale * pScale) 0
  lhsBlocks + lhsSups == pTarget * Int.ofNat c.dMu

/-- Pure-kernel exact integer certificate verifier (zero `Array`, zero `Id.run`, zero floats). -/
def verifyCert (c : RawCert) : Bool :=
  let nSub := c.edges.length
  let nNodes := nSub + 1
  let m := 2 * nSub + 1
  let leaves := c.leafProbs.map Prod.fst
  let parents := c.edges.map Prod.fst
  let children := c.edges.map (fun e => e.2.1)
  let okNodes := (nSub > 0) && (children == (List.range nSub).map (· + 1)) &&
                 c.edges.all (fun e => e.1 < e.2.1)
  let masses : List Int := c.m0 :: c.edges.map (fun e => e.2.2.2)
  let okMasses := masses.all (fun x => 0 < x && x < pScale)
  let okUs := c.edges.all (fun e => 0 < e.2.2.1)
  let okProbs := c.leafProbs.all (fun p => 0 < p.2) &&
                 (c.leafProbs.foldl (fun acc p => acc + p.2) 0 == pScale)
  let okLeavesDisjoint := noDupsNat leaves &&
                          leaves.all (fun lf => 0 < lf && lf < nNodes && !(parents.contains lf))
  let okScale := (c.pDen > 0) && (c.pNum > c.pDen) &&
                 (c.dMu > 0) && (c.sToB > 0) && (c.kNum > 0) && (c.kDen > 0)

  let leafPaths : List (Nat × Int × List Nat) :=
    c.leafProbs.map (fun (lf, wk) => (lf, wk, pathToRoot c.edges nNodes lf))
  let okPathsMass := leafPaths.all (fun (_, _, path) =>
    let tot := path.foldl (fun acc nid =>
      match findEdge c.edges nid with
      | some (_, u, mc) => acc + u + mc
      | none => acc) c.m0
    tot == pScale)
  let nodeProbs : List Int := (List.range nNodes).map (fun b =>
    if b == 0 then pScale
    else leafPaths.foldl (fun acc (_, wk, path) => if path.contains b then acc + wk else acc) 0)
  let okAllOnPath := nodeProbs.all (fun p => 0 < p)
  let tRel : List Int := (List.range nNodes).map (fun b =>
    if b == 0 then 0
    else
      let path := pathToRoot c.edges nNodes b
      path.foldl (fun acc nid =>
        match findEdge c.edges nid with
        | some (_, u, mc) => acc + u + mc
        | none => acc) 0)

  let okQBounds := (c.qBounds.length == nNodes) &&
    (List.range nNodes).all (fun b =>
      let qb := getN c.qBounds b
      let mb := (getI masses b).toNat
      qb > 0 && (qb ^ c.pNum) * (pScale.toNat ^ c.pDen) ≥ (mb ^ c.pDen) * (qScale ^ c.pNum))
  let costSum : Nat := (List.range nNodes).foldl (fun acc b =>
    acc + (getI nodeProbs b).toNat * getN c.qBounds b) 0
  let okCost := costSum < pScale.toNat * qScale

  let mMin : Nat := masses.foldl (fun acc x => Nat.min acc x.toNat) pScale.toNat
  let okMBase := (c.mBase > 0) && (mMin * c.mBase ≥ pScale.toNat) && (mMin * (c.mBase - 1) < pScale.toNat)
  let okK := (List.range (c.mBase - 1)).all (fun idx =>
    let k := idx + 1
    ((k + 1) ^ c.pNum) * (c.kDen ^ c.pNum) ≤ (c.kNum ^ c.pNum) * (k ^ c.pDen))

  let pathMultisets : List (List Int) := leafPaths.map (fun (_, _, path) =>
    sortInts (c.m0 :: path.map (fun nid =>
      match findEdge c.edges nid with
      | some (_, _, mc) => mc
      | none => 0)))
  let isDetHorizon :=
    match pathMultisets with
    | [] => false
    | ms0 :: rest => rest.all (fun ms => ms == ms0)
  let okDet := (isDetHorizon == c.expectDetHorizon)

  let nonLeaves := (List.range nNodes).filter (fun i => !(leaves.contains i))
  let okMuNonneg := c.muInt.all (fun x => 0 ≤ x)
  let okMuLen := c.muInt.length == nSub * nNodes + nonLeaves.length * (nNodes - 1)
  let okPTarget := (List.range nSub).all (fun r => checkPRow c leafPaths nonLeaves r)

  -- Materialize full m x m matrix once as pure List (List Int)
  let sRows : List (List Int) :=
    (List.range m).map (fun r => (List.range m).map (fun col => computeSEntry c leafPaths nonLeaves r col))
  let sAt (r col : Nat) : Int := getI (getL sRows r) col

  let leafGIndices := leaves.map (fun lf => nSub + lf)
  let okSymm := (List.range m).all (fun r => (List.range m).all (fun col => sAt r col == sAt col r))
  let okLeafG := leafGIndices.all (fun gl =>
    (0 ≤ sAt gl gl) &&
    (List.range m).all (fun j => j == gl || (sAt gl j == 0 && sAt j gl == 0)))

  let keepIdx := (List.range m).filter (fun i => !(leafGIndices.contains i))
  let mK := keepIdx.length
  let uLinFull : List Int := ((List.range nSub).map (fun i => -(getI tRel (i + 1)))) ++ List.replicate nNodes pScale
  let uK : List Int := keepIdx.map (fun idx => getI uLinFull idx)
  let okULast := getI uK (mK - 1) == pScale
  let okNull := (List.range mK).all (fun r =>
    let gr := getN keepIdx r
    let dot : Int := (List.range mK).foldl (fun (acc : Int) col =>
      acc + sAt gr (getN keepIdx col) * getI uK col) 0
    dot == 0)

  let mSub := mK - 1
  let okWPos := (c.wInt.length == mSub) && c.wInt.all (fun w => 0 < w)
  let okVShape := (c.vInt.length == mSub) && c.vInt.all (fun row => row.length == mSub)
  let okFact := (List.range mSub).all (fun i =>
    let gi := getN keepIdx i
    let vi := getL c.vInt i
    (List.range mSub).all (fun j =>
      let gj := getN keepIdx j
      let vj := getL c.vInt j
      let lhs := sAt gi gj * c.sToB
      let rhs : Int := (List.range mSub).foldl (fun (acc : Int) k =>
        acc + getI c.wInt k * getI vi k * getI vj k) 0
      lhs == rhs))

  okNodes && okMasses && okUs && okProbs && okLeavesDisjoint && okScale &&
  okPathsMass && okAllOnPath && okQBounds && okCost && okMBase && okK && okDet &&
  okMuNonneg && okMuLen && okPTarget && okSymm && okLeafG && okULast && okNull &&
  okWPos && okVShape && okFact
"""


def main():
    certs = json.loads((ROOT / "certificates" / "certs_exact.json").read_text(encoding="utf-8"))
    specs = [
        ("cert4Block_129_100", 2, 1, False),
        ("cert5Block_SwapSym_32_25", 2, 1, True),
        ("cert8Block_13_10", 21, 10, False),
    ]
    parts = [HEADER]
    for cert, (cname, kn, kd, det) in zip(certs, specs):
        parts.append(build_cert_lean_block(cert, cname, kn, kd, det))
    parts.append("\nend BpepGd\n")
    out_path = ROOT / "lean" / "BpepGd" / "Certificates.lean"
    out_path.write_text("\n".join(parts), encoding="utf-8")
    print(f"Generated {out_path} ({out_path.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
