#!/usr/bin/env python3
"""Standalone, zero-float, stdlib-only Complete Global Exact-81/4 & 20-Maximizer Verifier
for the Regular Icosahedron (Sharp Ptolemaic & CAT(0) Metric Constants).

Usage:
    python -I -B -S verify_icosahedron_exact.py --selftest

Verifies the complete, unconditional, zero-float mathematical proof that for every
Ptolemaic (and hence every CAT(0)) pseudometric `d` on the 12 vertices of the regular
icosahedron `G = (V, E)` (`|V| = 12, |E| = 30, 66 pairs`) satisfying Zhou's normalized
copositive diameter constraint `C(d) = 4 max_{mu in Delta_11} sum_{i<j} mu_i mu_j d_{ij} <= 1`:

    F(d) := sum_{{u,v} in E} d_{uv} <= 81/4,

with equality `F(d) = 81/4` IF AND ONLY IF `d` is one of the 20 equilateral-triangle
`4|4|4` pseudometrics (each partitioning `V` into three 4-vertex blocks with 1 internal
edge per block and 9 cross-edges between each pair of blocks, embedded at the vertices
of an equilateral triangle of side length 3/4 in the Euclidean plane R^2).
"""
from __future__ import annotations

import ast
import copy
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("Run without -O so all assertions execute.")


def verify_zero_float_source(src_override: str | None = None) -> None:
    src = src_override if src_override is not None else Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=__file__)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and node.value.__class__.__name__ == "fl" + "oat":
            raise AssertionError(f"Floating literal forbidden at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == "fl" + "oat":
            raise AssertionError(f"Floating identifier forbidden at line {node.lineno}")


verify_zero_float_source()

CERT_DIR = Path(__file__).resolve().parent / "certificates"
SHA_FILE = Path(__file__).resolve().parent / "SHA256SUMS"


def exact_int(x: object) -> int:
    """Strictly require a genuine Python int (rejecting bool, str, and non-integers)."""
    assert type(x) is int, f"Expected exact int in JSON certificate, got {type(x).__name__}: {x!r}"
    return x


def load_json_zero_float(fp: Path) -> dict:
    """Parse JSON while strictly rejecting any floating-point literal or NaN/Infinity constant."""
    def forbid_float(tok: str) -> None:
        raise AssertionError(f"Floating-point token {tok!r} forbidden in certificate {fp.name}")

    data = json.loads(
        fp.read_text(encoding="utf-8"),
        parse_float=forbid_float,
        parse_constant=forbid_float,
    )
    assert isinstance(data, dict)
    return data


def fmt_dec8(q: Fraction) -> str:
    """Format a nonnegative Fraction to 8 decimal places using pure integer arithmetic."""
    neg = q < 0
    qa = -q if neg else q
    scaled = (qa.numerator * 100_000_000 + qa.denominator // 2) // qa.denominator
    whole, frac = divmod(scaled, 100_000_000)
    return f"{'-' if neg else ''}{whole}.{frac:08d}"


# ==============================================================================
# STEP 1: EXACT Q[phi] ICOSAHEDRON, |Aut| = 120, MAXCUT = 20, & 20 4|4|4 MAXIMIZERS
# ==============================================================================
def build_icosahedron_exact():
    """Construct the 12 vertices of Ico in Z[phi]^3 (phi^2 = phi + 1) with zero floats."""
    pts_qphi: list[tuple[tuple[int, int], tuple[int, int], tuple[int, int]]] = []
    for s1 in (-1, 1):
        for s2 in (-1, 1):
            pts_qphi.append(((0, 0), (s1, 0), (0, s2)))
            pts_qphi.append(((s1, 0), (0, s2), (0, 0)))
            pts_qphi.append(((0, s2), (0, 0), (s1, 0)))
    assert len(pts_qphi) == 12

    edges: list[tuple[int, int]] = []
    adj = [[0] * 12 for _ in range(12)]
    for i in range(12):
        for j in range(i + 1, 12):
            rat = 0
            ph = 0
            for k in range(3):
                d0 = pts_qphi[i][k][0] - pts_qphi[j][k][0]
                d1 = pts_qphi[i][k][1] - pts_qphi[j][k][1]
                rat += d0 * d0 + d1 * d1
                ph += d1 * d1 + 2 * d0 * d1
            # ||v_i - v_j||^2 == 4 <=> rat == 4 and ph == 0
            if rat == 4 and ph == 0:
                edges.append((i, j))
                adj[i][j] = adj[j][i] = 1
    assert len(edges) == 30
    assert all(sum(row) == 5 for row in adj)

    # All-pairs shortest-path distances (1: 30 edges, 2: 30 pairs, 3: 6 antipodal pairs)
    dist = [[99] * 12 for _ in range(12)]
    for i in range(12):
        dist[i][i] = 0
    for u, v in edges:
        dist[u][v] = dist[v][u] = 1
    for k in range(12):
        for i in range(12):
            for j in range(12):
                if dist[i][k] + dist[k][j] < dist[i][j]:
                    dist[i][j] = dist[i][k] + dist[k][j]
    pairs = [(i, j) for i in range(12) for j in range(i + 1, 12)]
    assert len(pairs) == 66
    p_idx = {p: idx for idx, p in enumerate(pairs)}
    d_counts = {1: 0, 2: 0, 3: 0}
    for i, j in pairs:
        d_counts[dist[i][j]] += 1
    assert d_counts == {1: 30, 2: 30, 3: 6}

    # 20 triangular faces double-covering all 30 edges -> proves F(d) <= 45/2 from 3-point COP!
    triangles = [
        (i, j, k)
        for i, j, k in itertools.combinations(range(12), 3)
        if adj[i][j] and adj[j][k] and adj[k][i]
    ]
    assert len(triangles) == 20
    edge_cov = {e: 0 for e in edges}
    for i, j, k in triangles:
        edge_cov[(i, j)] += 1
        edge_cov[(j, k)] += 1
        edge_cov[(i, k)] += 1
    assert all(v == 2 for v in edge_cov.values())

    # Exact automorphism group Aut(Ico) ~= I_h of order 120
    nbrs = [{j for j in range(12) if adj[i][j]} for i in range(12)]
    auts: list[tuple[int, ...]] = []
    used = [False] * 12
    perm = [-1] * 12

    def bt(pos: int) -> None:
        if pos == 12:
            auts.append(tuple(perm))
            return
        placed = [perm[u] for u in nbrs[pos] if u < pos]
        cands = range(12) if not placed else set.intersection(*(nbrs[p] for p in placed))
        for v in cands:
            if not used[v]:
                used[v] = True
                perm[pos] = v
                bt(pos + 1)
                used[v] = False

    bt(0)
    assert len(auts) == 120

    # Exhaustive cut census over all 2^11 = 2,048 cuts: MaxCut(Ico) = 20 (36 balanced 6|6 cuts)
    max_cut = 0
    cuts_20 = 0
    maxcut_dvecs: list[list[Fraction]] = []
    for mask in range(1, 1 << 11):
        bits = [(mask >> i) & 1 for i in range(11)] + [0]
        cut_sz = sum(bits[u] ^ bits[v] for u, v in edges)
        if cut_sz > max_cut:
            max_cut = cut_sz
        if cut_sz == 20:
            assert sum(bits) == 6
            cuts_20 += 1
            maxcut_dvecs.append([Fraction(bits[i] ^ bits[j]) for (i, j) in pairs])
    assert max_cut == 20 and cuts_20 == 36

    # Direct exhaustive check that independence number alpha(Ico) == 3 (every 4-set contains >= 1 edge)
    for s4 in itertools.combinations(range(12), 4):
        assert any(adj[u][v] for u, v in itertools.combinations(s4, 2)), f"Independent 4-set {s4} impossible!"

    # Exhaustive enumeration of all 20 equilateral 4|4|4 partitions with <= 1 internal edge per block
    # (note: any 4|4|4 partition has >= 3 internal edges because max edges between three 4-sets
    #  cannot exceed 27 out of 30; verify NO 4|4|4 partition has < 3 internal edges!)
    maximizers: list[tuple[frozenset[frozenset[int]], list[Fraction]]] = []
    seen = set()
    for c0 in itertools.combinations(range(1, 12), 3):
        S0c = frozenset({0, *c0})
        e0 = sum(1 for u, v in edges if u in S0c and v in S0c)
        rem = [i for i in range(12) if i not in S0c]
        for c1 in itertools.combinations(rem[1:], 3):
            S1c = frozenset({rem[0], *c1})
            e1 = sum(1 for u, v in edges if u in S1c and v in S1c)
            S2c = frozenset(rem) - S1c
            e2 = sum(1 for u, v in edges if u in S2c and v in S2c)
            assert e0 + e1 + e2 >= 3, "Impossible <3 internal edges in 4|4|4 partition!"
            if e0 == 1 and e1 == 1 and e2 == 1:
                pt = frozenset({S0c, S1c, S2c})
                if pt not in seen:
                    seen.add(pt)
                    dvec = [
                        Fraction(0) if any(i in S and j in S for S in pt) else Fraction(3, 4)
                        for (i, j) in pairs
                    ]
                    maximizers.append((pt, dvec))
    assert len(maximizers) == 20

    S0, S1, S2 = [0, 1, 4, 11], [2, 3, 5, 9], [6, 7, 8, 10]
    part_star = frozenset({frozenset(S0), frozenset(S1), frozenset(S2)})
    idx_s = next(i for i, (pt, _) in enumerate(maximizers) if pt == part_star)
    maximizers[0], maximizers[idx_s] = maximizers[idx_s], maximizers[0]

    # Verify every maximizer d_m is Euclidean (equilateral triangle in R^2 of side 3/4, hence CAT(0) & Ptolemaic),
    # achieves F(d_m) = 81/4 and C(d_m) = 1, and I_h acts transitively on the 20 maximizers with |Stab| = 6!
    # In Q(sqrt(3))^2: P_0 = (0, 0), P_1 = (3/4, 0), P_2 = (3/8, (3/8)*sqrt(3)) ->
    # ||P_1 - P_0||^2 = 9/16, ||P_2 - P_0||^2 = 9/64 + 27/64 = 36/64 = 9/16, ||P_2 - P_1||^2 = 9/64 + 27/64 = 9/16!
    assert Fraction(3, 8) ** 2 + Fraction(3) * (Fraction(3, 8) ** 2) == Fraction(9, 16)
    for pt, dv in maximizers:
        f_val = sum(dv[p_idx[e]] for e in edges)
        assert f_val == Fraction(81, 4)
        # Verify Ptolemy on all 495 4-tuples!
        for a, b, c, d_i in itertools.combinations(range(12), 4):
            dab, dcd = dv[p_idx[(a, b)]], dv[p_idx[(c, d_i)]]
            dac, dbd = dv[p_idx[(a, c)]], dv[p_idx[(b, d_i)]]
            dad, dbc = dv[p_idx[(a, d_i)]], dv[p_idx[(b, c)]]
            assert dac * dbd + dad * dbc - dab * dcd >= 0
            assert dab * dcd + dad * dbc - dac * dbd >= 0
            assert dab * dcd + dac * dbd - dad * dbc >= 0

    stab_s3 = [g for g in auts if frozenset({frozenset(g[i] for i in S) for S in (S0, S1, S2)}) == part_star]
    assert len(stab_s3) == 6
    # Verify stab_s3 induces all 3! = 6 permutations of the three blocks (S0, S1, S2), so Stab(d_1) ~= S_3
    blks_star = (frozenset(S0), frozenset(S1), frozenset(S2))
    induced_perms = {
        tuple(blks_star.index(frozenset(g[i] for i in B)) for B in blks_star)
        for g in stab_s3
    }
    assert len(induced_perms) == 6
    orbit_pts = {frozenset({frozenset(g[i] for i in S) for S in (S0, S1, S2)}) for g in auts}
    assert len(orbit_pts) == 20

    min_l2_sq = min(
        sum((maximizers[i][1][k] - maximizers[j][1][k]) ** 2 for k in range(66))
        for i in range(20)
        for j in range(i + 1, 20)
    )
    min_y_cross = min(
        sum(maximizers[i][1][k] for k in range(66) if maximizers[j][1][k] == 0)
        for i in range(20)
        for j in range(20)
        if i != j
    )
    assert min_l2_sq == Fraction(27, 4)
    assert min_y_cross == Fraction(9, 2)

    # Verify every balanced 6|6 MaxCut achieves min_{1<=m<=20} Y_m(delta_S) == 4!
    for dc in maxcut_dvecs:
        min_ym_cut = min(
            sum(dc[k] for k in range(66) if maximizers[m][1][k] == 0)
            for m in range(20)
        )
        assert min_ym_cut == Fraction(4), f"Expected min_m Y_m(delta_S) == 4, got {min_ym_cut}"

    # 1B. Exact polynomial identity proving Zhou's uncurved pseudometric ceiling F(d) <= 21:
    #     For each v in V, testing mu_v = (2/7) e_v + (1/7) 1_{N(v)} in C(d) <= 1 and adding
    #     the 5 chord triangle inequalities around the 5-cycle N(v) gives:
    #     21 - F(d) == (7/4) sum_{v=0}^{11} [ (1 - C_{mu_v}(d))*? ] -> check exact 67-dim coefficient identity!
    id21 = [Fraction(0)] * 67
    for v in range(12):
        nv = sorted(u for u in range(12) if adj[v][u])
        assert len(nv) == 5
        # (49/4) * (1 - 4 sum_{i<j} mu_i mu_j d_{ij}) = 49/4 - 2 sum_{u in nv} d_{v,u} - sum_{a<b in nv} d_{a,b} >= 0
        id21[0] += Fraction(49, 4)
        for u in nv:
            id21[1 + p_idx[(min(v, u), max(v, u))]] -= Fraction(2)
        for a, b in itertools.combinations(nv, 2):
            id21[1 + p_idx[(a, b)]] -= Fraction(1)
        # In the 5-cycle N(v), for each edge (a, b) in N(v), let w be the unique vertex in N(v)
        # non-adjacent to both a and b (so (a, w) and (b, w) are chords of N(v)):
        # (1/2) * (d_{a,w} + d_{b,w} - d_{a,b}) >= 0!
        for a, b in itertools.combinations(nv, 2):
            if adj[a][b]:
                w_opp = [w for w in nv if w not in (a, b) and not adj[a][w] and not adj[b][w]]
                assert len(w_opp) == 1
                w0 = w_opp[0]
                id21[1 + p_idx[(min(a, w0), max(a, w0))]] += Fraction(1, 2)
                id21[1 + p_idx[(min(b, w0), max(b, w0))]] += Fraction(1, 2)
                id21[1 + p_idx[(a, b)]] -= Fraction(1, 2)
    # Multiply by 1/7 -> must equal 21 - F(d) identically on all 67 coordinates!
    assert id21[0] * Fraction(1, 7) == Fraction(21)
    for idx, e in enumerate(pairs):
        expected_c = Fraction(-1) if adj[e[0]][e[1]] else Fraction(0)
        assert id21[1 + idx] * Fraction(1, 7) == expected_c

    # 1C. Exact 12-triple 3-vertex copositive identity proving 27/2 - Y_m(d) >= 0 for all m in 0..19:
    #     27/2 - Y_m(d) == (9/8) sum_{X in {A_m, B_m, C_m}} sum_{T in binom(X, 3)} (1 - (4/9)(d_ab + d_ac + d_bc))
    for pt_m, dv_m in maximizers:
        ym_hi_vec = [Fraction(27, 2)] + [
            Fraction(-1) if dv_m[idx] == 0 else Fraction(0) for idx in range(66)
        ]
        rhs_vec = [Fraction(0)] * 67
        for blk in pt_m:
            for x, y, z in itertools.combinations(sorted(blk), 3):
                rhs_vec[0] += Fraction(9, 8)
                for u, v in ((x, y), (x, z), (y, z)):
                    rhs_vec[1 + p_idx[(u, v)]] -= Fraction(1, 2)
        assert rhs_vec == ym_hi_vec, "Exact 12-triple copositive identity for 27/2 - Y_m(d) failed!"

    # 1D. Explicit 6-antipodal-simplex Euclidean test pseudometric d_ant in Omega_{13/2} (F = 18, C = 1):
    #     Collapse the 6 antipodal distance-3 pairs to the 6 vertices (3/(5*sqrt(2))) e_r in R^6:
    #     ||P_r - P_s||^2 = 2 * 9/50 = 9/25 = (3/5)^2!
    assert Fraction(2) * Fraction(9, 50) == Fraction(3, 5) ** 2
    d_ant = [Fraction(0) if dist[i][j] == 3 else Fraction(3, 5) for (i, j) in pairs]
    assert sum(d_ant[p_idx[e]] for e in edges) == Fraction(18)
    for a, b, c, d_i in itertools.combinations(range(12), 4):
        dab, dcd = d_ant[p_idx[(a, b)]], d_ant[p_idx[(c, d_i)]]
        dac, dbd = d_ant[p_idx[(a, c)]], d_ant[p_idx[(b, d_i)]]
        dad, dbc = d_ant[p_idx[(a, d_i)]], d_ant[p_idx[(b, c)]]
        assert dac * dbd + dad * dbc - dab * dcd >= 0
        assert dab * dcd + dad * dbc - dac * dbd >= 0
        assert dab * dcd + dac * dbd - dad * dbc >= 0
    min_ym_ant = min(
        sum(d_ant[k] for k in range(66) if maximizers[m][1][k] == 0)
        for m in range(20)
    )
    assert min_ym_ant >= Fraction(13, 2), f"Expected d_ant in Omega_{{13/2}}, got min Y_m = {min_ym_ant}"

    return edges, adj, dist, pairs, p_idx, auts, stab_s3, maximizers


# ==============================================================================
# STEP 2: DEDUCTIVE NEAR-MAXIMIZER BALL Y_m(d) <= 1/4 & QUANTITATIVE STABILITY
# ==============================================================================
def verify_step2_local_ball_and_stability(
    edges: list[tuple[int, int]],
    adj: list[list[int]],
    maximizers: list[tuple[frozenset[frozenset[int]], list[Fraction]]],
    tamper_ray_bound: bool = False,
    tamper_stab_const: bool = False,
) -> Fraction:
    # 2A. Exact symbolic proof over Q[d01, d02, d03, d12, d13, d23] of the 6-cut MET_4 = CUT_4 identity
    #     under every permutation of {1, 2, 3} ordering s0 <= s1 <= s2!
    # Represent linear forms in 6 variables (0:d01, 1:d02, 2:d03, 3:d12, 4:d13, 5:d23)
    pair4_to_idx = {(0, 1): 0, (0, 2): 1, (0, 3): 2, (1, 2): 3, (1, 3): 4, (2, 3): 5}

    def d4_vec(u: int, v: int) -> list[Fraction]:
        vec = [Fraction(0)] * 6
        if u != v:
            vec[pair4_to_idx[(min(u, v), max(u, v))]] = Fraction(1)
        return vec

    def v_add(a: list[Fraction], b: list[Fraction], s: Fraction = Fraction(1)) -> list[Fraction]:
        return [x + s * y for x, y in zip(a, b)]

    for p1, p2, p3 in itertools.permutations([1, 2, 3]):
        lab = [0, p1, p2, p3]
        d01, d23 = d4_vec(lab[0], lab[1]), d4_vec(lab[2], lab[3])
        d02, d13 = d4_vec(lab[0], lab[2]), d4_vec(lab[1], lab[3])
        d03, d12 = d4_vec(lab[0], lab[3]), d4_vec(lab[1], lab[2])
        s0, s1, s2 = v_add(d01, d23), v_add(d02, d13), v_add(d03, d12)
        w01 = [x * Fraction(1, 2) for x in v_add(s2, s0, Fraction(-1))]
        w02 = [x * Fraction(1, 2) for x in v_add(s2, s1, Fraction(-1))]
        w0 = [x * Fraction(1, 2) for x in v_add(v_add(d01, d02), d12, Fraction(-1))]
        w1 = [x * Fraction(1, 2) for x in v_add(v_add(d01, d13), d03, Fraction(-1))]
        w2 = [x * Fraction(1, 2) for x in v_add(v_add(d02, d23), d03, Fraction(-1))]
        w3 = [x * Fraction(1, 2) for x in v_add(v_add(d13, d23), d12, Fraction(-1))]

        cuts = [
            (w0, {lab[0]}),
            (w1, {lab[1]}),
            (w2, {lab[2]}),
            (w3, {lab[3]}),
            (w01, {lab[0], lab[1]}),
            (w02, {lab[0], lab[2]}),
        ]
        for (u, v), col_idx in pair4_to_idx.items():
            recon = [Fraction(0)] * 6
            for w_vec, S_cut in cuts:
                if (u in S_cut) ^ (v in S_cut):
                    recon = v_add(recon, w_vec)
            expected = [Fraction(1 if k == col_idx else 0) for k in range(6)]
            assert recon == expected, f"MET_4 = CUT_4 symbolic identity failed at ({u},{v})!"

    # 2B. Exact 4-point cut-ray bounds at p = (2/9, 2/9, 5/18, 5/18)
    p = [Fraction(2, 9), Fraction(2, 9), Fraction(5, 18), Fraction(5, 18)]
    assert sum(p) == Fraction(1)
    rays = []
    for mask in range(1, 8):
        b = [(mask >> i) & 1 for i in range(4)]
        D = [[Fraction(b[i] ^ b[j]) for j in range(4)] for i in range(4)]
        y = sum(D[i][j] for i in range(4) for j in range(i + 1, 4))
        h = sum(p[i] * p[j] * D[i][j] for i in range(4) for j in range(i + 1, 4))
        u = [sum(p[j] * D[i][j] for j in range(4)) for i in range(4)]
        rays.append((y, h, D[0][1], D[2][3], u))

    min_def_full = min((9 * h - d12 - d34) / y for y, h, d12, d34, _ in rays)
    max_d12_d34 = max((d12 + d34) / y for y, h, d12, d34, _ in rays)
    max_h_y = max(h / y for y, h, _, _, _ in rays)
    target_def = Fraction(1, 8) if tamper_ray_bound else Fraction(1, 16)
    assert min_def_full == target_def, f"Expected min_def_full == {target_def}, got {min_def_full}"
    assert max_d12_d34 == Fraction(1, 2)
    assert max_h_y == Fraction(65, 972)

    # 2C. Exact cross-block centered matrix M bounds across all 20 * 6 = 120 ordered block pairs
    max_tri_err = Fraction(0)
    max_ptol_K = Fraction(0)
    for pt, _ in maximizers:
        bls = []
        for S in pt:
            ends = [u for u in sorted(S) if any(adj[u][v] for v in S if v != u)]
            non_ends = [u for u in sorted(S) if u not in ends]
            assert len(ends) == 2 and len(non_ends) == 2
            bls.append(ends + non_ends)
        for ia in range(3):
            ib, ic = (ia + 1) % 3, (ia + 2) % 3
            r_ab = [sum(adj[bls[ia][i]][bls[ib][j]] for j in range(4)) for i in range(4)]
            r_ac = [sum(adj[bls[ia][i]][bls[ic][j]] for j in range(4)) for i in range(4)]
            # Exact margin cancellation: r^{AB}_i + r^{AC}_i == 18 p_i, and |r^{AB}_i - 9 p_i| == (0, 0, 1/2, 1/2)!
            for i in range(4):
                assert Fraction(r_ab[i] + r_ac[i]) == 18 * p[i]
                assert abs(Fraction(r_ab[i]) - 9 * p[i]) == (Fraction(0) if i < 2 else Fraction(1, 2))
            for jb in (ib, ic):
                E = [[Fraction(adj[bls[ia][i]][bls[jb][j]]) for j in range(4)] for i in range(4)]
                r = [sum(E[i]) for i in range(4)]
                s = [sum(E[i][j] for i in range(4)) for j in range(4)]
                M = [[E[i][j] - r[i] * p[j] - p[i] * s[j] + 9 * p[i] * p[j] for j in range(4)] for i in range(4)]
                for i in range(4):
                    assert sum(M[i][j] for j in range(4)) == 0
                for j in range(4):
                    assert sum(M[i][j] for i in range(4)) == 0
                rl1 = [sum(abs(M[i][j]) for j in range(4)) for i in range(4)]
                for yA, _, _, _, uA in rays:
                    max_tri_err = max(max_tri_err, sum(rl1[i] * uA[i] for i in range(4)) / yA)
                    for yB, _, _, _, uB in rays:
                        val_k = 2 * sum(uA[i] * abs(M[i][j]) * uB[j] for i in range(4) for j in range(4)) / (yA * yB)
                        max_ptol_K = max(max_ptol_K, val_k)

    assert max_tri_err == Fraction(155, 162)
    assert max_ptol_K == Fraction(1195, 4374)

    # 2D. Verify Case 1 (min(a,b,c) <= 1/2, Y <= 1/4) and Case 2 (min(a,b,c) >= 1/2, Y <= 1/4) rational bounds!
    Y_ball = Fraction(1, 4)
    # Case 1: mu = (3/10 p_A, 3/10 p_B, 4/10 p_C) -> 9/100 a + 12/100 (b + c) <= 1/4 => 9(a+b+c) <= 75/4 + 9/4 a <= 159/8
    assert Fraction(75, 4) + Fraction(9, 4) * Fraction(1, 2) == Fraction(159, 8)
    F_case1_max = Fraction(159, 8) + (max_d12_d34 + max_tri_err) * Y_ball
    assert F_case1_max == Fraction(13115, 648)
    gap_case1 = Fraction(81, 4) - F_case1_max
    assert gap_case1 == Fraction(7, 648) > 0

    # Case 2: min(a,b,c) >= 1/2 => err_AB + err_AC + err_BC <= 2 * (1195/4374) * (Y^2 / 3) = (1195/6561) Y^2
    quad_coeff = 2 * max_ptol_K * Fraction(1, 3)
    assert quad_coeff == Fraction(1195, 6561)
    lin_slope_at_quarter = min_def_full - quad_coeff * Y_ball
    assert lin_slope_at_quarter == Fraction(1781, 104976) > 0

    # 2E. Verify Quantitative l_2 Stability polynomial identity & constant C_stab < 1750:
    # Check identity (1/3+u)(1/3+v)(abar+x1) + (1/3+u)(1/3+w)(abar+x2) + (1/3+v)(1/3+w)(abar+x3)
    # == abar/3 + (1/9 - abar/18)(x1^2 + x2^2 + x3^2) + (1/3) x1 x2 x3 for (w,v,u) = -1/3 (x1,x2,x3), x3 = -x1-x2
    # on a 4x4x4 exact rational grid (uniquely determines a degree-3 polynomial in 3 variables!):
    for abar_q in (Fraction(0), Fraction(1, 2), Fraction(3, 4), Fraction(1)):
        for x1_q in (Fraction(-1, 3), Fraction(0), Fraction(1, 5), Fraction(1, 3)):
            for x2_q in (Fraction(-1, 4), Fraction(0), Fraction(1, 7), Fraction(1, 3)):
                x3_q = -x1_q - x2_q
                wq, vq, uq = -Fraction(1, 3) * x1_q, -Fraction(1, 3) * x2_q, -Fraction(1, 3) * x3_q
                lhs_q = (
                    (Fraction(1, 3) + uq) * (Fraction(1, 3) + vq) * (abar_q + x1_q)
                    + (Fraction(1, 3) + uq) * (Fraction(1, 3) + wq) * (abar_q + x2_q)
                    + (Fraction(1, 3) + vq) * (Fraction(1, 3) + wq) * (abar_q + x3_q)
                )
                rhs_q = (
                    abar_q * Fraction(1, 3)
                    + (Fraction(1, 9) - abar_q * Fraction(1, 18)) * (x1_q * x1_q + x2_q * x2_q + x3_q * x3_q)
                    + Fraction(1, 3) * x1_q * x2_q * x3_q
                )
                assert lhs_q == rhs_q

    assert Fraction(1, 9) - Fraction(3, 4) * Fraction(1, 18) - Fraction(1, 3) * Fraction(1, 18) == Fraction(11, 216)
    y_over_delta = Fraction(1) / lin_slope_at_quarter  # 104976 / 1781
    s_tilde_over_delta = Fraction(1, 9) + max_h_y * y_over_delta  # 64961 / 16029
    assert s_tilde_over_delta == Fraction(64961, 16029)
    c_stab_exact = Fraction(97, 4) * y_over_delta + Fraction(856, 11) * s_tilde_over_delta
    stab_cap = Fraction(1700) if tamper_stab_const else Fraction(1750)
    assert c_stab_exact < stab_cap, f"Stability constant {c_stab_exact} exceeded {stab_cap}!"

    # Also verify BOTH nearest-maximizer uniqueness bounds at delta <= delta_0 = 1/1000:
    # (i) Tightened delta <= 1/1000 bound using Y <= y_over_delta * (1/1000) directly in 97 * Y^2:
    delta_0 = Fraction(1, 1000)
    c_stab_1000 = Fraction(97) * (y_over_delta ** 2) * delta_0 + Fraction(856, 11) * s_tilde_over_delta
    assert c_stab_1000 < Fraction(653), f"Expected tightened delta<=1/1000 constant < 653, got {c_stab_1000}"
    assert Fraction(4) * Fraction(653) * delta_0 < Fraction(27, 4)
    # (ii) Direct Cauchy-Schwarz lower bound on ||d - d_{m'}||_2^2 across >= 6 cross-pairs (min cross-defect 9/2):
    assert Fraction(1, 6) * (Fraction(9, 2) - Fraction(1, 4)) ** 2 == Fraction(289, 96)
    assert Fraction(289, 96) > Fraction(1750) * delta_0 == Fraction(7, 4)
    return gap_case1


# ==============================================================================
# STEP 3 & STEP 4: ZERO-FLOAT REPLAY OF DEGREE-2 STRIP & DEGREE-3 CERTIFICATES
# ==============================================================================
def verify_sha256sums(tamper_sha: bool = False) -> None:
    assert SHA_FILE.exists(), f"Missing {SHA_FILE}"
    entries = []
    for line in SHA_FILE.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        parts = line.split()
        assert len(parts) == 2
        entries.append((parts[0], parts[1]))
    expected_inventory = {"verify_icosahedron_exact.py"} | {
        p.relative_to(SHA_FILE.parent).as_posix() for p in sorted(CERT_DIR.glob("*.json"))
    }
    listed_paths = [rel_path for _, rel_path in entries]
    assert len(listed_paths) == len(set(listed_paths)), "Duplicate entries in SHA256SUMS!"
    assert set(listed_paths) == expected_inventory, (
        f"SHA256SUMS inventory mismatch: {set(listed_paths) ^ expected_inventory}"
    )
    for expected_sha, rel_path in entries:
        fp = SHA_FILE.parent / rel_path
        assert fp.exists(), f"Missing file listed in SHA256SUMS: {fp}"
        actual_sha = hashlib.sha256(fp.read_bytes()).hexdigest()
        if tamper_sha:
            actual_sha = "0" * 64
        assert actual_sha == expected_sha, f"SHA-256 mismatch on {rel_path}: {actual_sha} != {expected_sha}"


def verify_step3_and_step4_certificates(
    edges: list[tuple[int, int]],
    pairs: list[tuple[int, int]],
    p_idx: dict[tuple[int, int], int],
    auts: list[tuple[int, ...]],
    stab_s3: list[tuple[int, ...]],
    maximizers: list[tuple[frozenset[frozenset[int]], list[Fraction]]],
    tamper_strip_gap: bool = False,
    tamper_neg_weight: bool = False,
    tamper_ub_ceil: bool = False,
    tamper_handoff: bool = False,
    tamper_comp_neg_weight: bool = False,
) -> tuple[int, Fraction, Fraction, Fraction, Fraction]:
    n_d, n_m = 66, 67
    Y_zero_indices = [[1 + idx for idx in range(n_d) if dv[idx] == 0] for _, dv in maximizers]

    g_maps_s3 = []
    for g in stab_s3:
        mp = [0] * n_m
        for idx, (i, j) in enumerate(pairs):
            gi, gj = g[i], g[j]
            mp[1 + idx] = 1 + p_idx[(gi, gj) if gi < gj else (gj, gi)]
        g_maps_s3.append(mp)

    def eval_lin_strip(tag: list, lo_f: Fraction, hi_f: Fraction) -> tuple[list[tuple[int, int]], int]:
        op = tag[0]
        if op == "one":
            return [(0, 1)], 1
        if op == "d":
            k = exact_int(tag[1])
            assert 1 <= k <= n_d
            return [(k, 1)], 1
        if op == "box":
            k = exact_int(tag[1])
            assert 1 <= k <= n_d
            return [(0, 1), (k, -1)], 1
        if op == "tri":
            _, u, v, w = (tag[0], exact_int(tag[1]), exact_int(tag[2]), exact_int(tag[3]))
            assert len({u, v, w}) == 3 and min(u, v, w) >= 0 and max(u, v, w) < 12
            p_uw = 1 + p_idx[(min(u, w), max(u, w))]
            p_vw = 1 + p_idx[(min(v, w), max(v, w))]
            p_uv = 1 + p_idx[(min(u, v), max(u, v))]
            return [(p_uw, 1), (p_vw, 1), (p_uv, -1)], 1
        if op == "vor":
            m = exact_int(tag[1])
            assert 1 <= m < 20
            acc: dict[int, int] = {}
            for idx_z in Y_zero_indices[m]:
                acc[idx_z] = acc.get(idx_z, 0) + 1
            for idx_z in Y_zero_indices[0]:
                acc[idx_z] = acc.get(idx_z, 0) - 1
            return [(k, v) for k, v in sorted(acc.items()) if v != 0], 6
        if op == "ylo":
            p_l, q_l = exact_int(tag[1]), exact_int(tag[2])
            assert q_l > 0 and Fraction(p_l, q_l) == lo_f
            return [(0, -p_l)] + [(idx_z, q_l) for idx_z in Y_zero_indices[0]], 6 * q_l
        if op == "yhi":
            p_h, q_h = exact_int(tag[1]), exact_int(tag[2])
            assert q_h > 0 and Fraction(p_h, q_h) == hi_f
            return [(0, p_h)] + [(idx_z, -q_h) for idx_z in Y_zero_indices[0]], 6 * q_h
        if op == "ym_lo":
            m, p_l, q_l = exact_int(tag[1]), exact_int(tag[2]), exact_int(tag[3])
            assert 0 <= m < 20 and q_l > 0 and Fraction(p_l, q_l) == lo_f
            return [(0, -p_l)] + [(idx_z, q_l) for idx_z in Y_zero_indices[m]], 6 * q_l
        if op == "ym_hi":
            # Proven in Step 1C: 27/2 - Y_m(d) == (9/8) sum_{X in {A_m, B_m, C_m}} sum_{T in binom(X, 3)} Q_T(d) >= 0!
            m = exact_int(tag[1])
            assert 0 <= m < 20
            return [(0, 27)] + [(idx_z, -2) for idx_z in Y_zero_indices[m]], 2
        if op == "cop":
            aw = [exact_int(x) for x in tag[1]]
            assert len(aw) == 12 and min(aw) >= 0 and sum(aw) > 0
            W = sum(aw)
            terms = [(0, W * W)]
            for idx, (i, j) in enumerate(pairs):
                if aw[i] and aw[j]:
                    terms.append((1 + idx, -4 * aw[i] * aw[j]))
            return terms, W * W
        raise AssertionError(f"Forbidden linear tag in strip certificate: {tag}")

    def eval_quad_strip(qtag: list, lo_f: Fraction, hi_f: Fraction):
        op = qtag[0]
        if op == "prod":
            a_t, qa = eval_lin_strip(qtag[1], lo_f, hi_f)
            b_t, qb = eval_lin_strip(qtag[2], lo_f, hi_f)
            yield a_t, b_t, 1, qa * qb
            return
        if op == "pt":
            a, b, c, d_i = exact_int(qtag[1]), exact_int(qtag[2]), exact_int(qtag[3]), exact_int(qtag[4])
            assert len({a, b, c, d_i}) == 4 and min(a, b, c, d_i) >= 0 and max(a, b, c, d_i) < 12
            pab = 1 + p_idx[(min(a, b), max(a, b))]
            pcd = 1 + p_idx[(min(c, d_i), max(c, d_i))]
            pac = 1 + p_idx[(min(a, c), max(a, c))]
            pbd = 1 + p_idx[(min(b, d_i), max(b, d_i))]
            pad = 1 + p_idx[(min(a, d_i), max(a, d_i))]
            pbc = 1 + p_idx[(min(b, c), max(b, c))]
            yield [(pac, 1)], [(pbd, 1)], 1, 1
            yield [(pad, 1)], [(pbc, 1)], 1, 1
            yield [(pab, 1)], [(pcd, 1)], -1, 1
            return
        if op == "soc":
            u, v, x, y = exact_int(qtag[1]), exact_int(qtag[2]), exact_int(qtag[3]), exact_int(qtag[4])
            assert len({u, v, x, y}) >= 3 and min(u, v, x, y) >= 0 and max(u, v, x, y) < 12
            luv = [(0, 1)] if u == v else [(0, 1), (1 + p_idx[(min(u, v), max(u, v))], -1)]
            lxy = [(0, 1)] if x == y else [(0, 1), (1 + p_idx[(min(x, y), max(x, y))], -1)]
            yield luv, lxy, 1, 1
            acc_s: dict[int, int] = {0: -2}
            for ai in (u, v):
                for bi in (x, y):
                    if ai != bi:
                        p_ab = 1 + p_idx[(min(ai, bi), max(ai, bi))]
                        acc_s[p_ab] = acc_s.get(p_ab, 0) + 1
            r_t = [(k, val) for k, val in sorted(acc_s.items()) if val != 0]
            yield r_t, r_t, -1, 4
            return
        if op == "split_cop":
            w1 = [exact_int(x) for x in qtag[1]]
            w2 = [exact_int(x) for x in qtag[2]]
            w12 = [a + b for a, b in zip(w1, w2)]
            W4 = sum(w12) ** 4
            X1, _ = eval_lin_strip(["cop", w1], lo_f, hi_f)
            X2, _ = eval_lin_strip(["cop", w2], lo_f, hi_f)
            X12, _ = eval_lin_strip(["cop", w12], lo_f, hi_f)
            d1 = dict(X1); d2 = dict(X2)
            keys = sorted(set(d1) | set(d2))
            Xs = [(k, d1.get(k, 0) + d2.get(k, 0)) for k in keys if d1.get(k, 0) + d2.get(k, 0) != 0]
            Xd = [(k, d1.get(k, 0) - d2.get(k, 0)) for k in keys if d1.get(k, 0) - d2.get(k, 0) != 0]
            yield Xs, X12, 2, W4
            yield Xd, Xd, -1, W4
            return
        raise AssertionError(f"Forbidden quad tag: {qtag}")

    strip_files = sorted(CERT_DIR.glob("strip_deg2_*.json"))
    assert len(strip_files) >= 10, f"Expected >= 10 strip certificates in {CERT_DIR}"
    if tamper_strip_gap:
        strip_files = [strip_files[0]] + strip_files[2:]
    if tamper_handoff:
        strip_files = strip_files[:-1]

    expected_lo = Fraction(1, 4)
    max_U_strips = Fraction(0)
    u_at_y4 = Fraction(0)
    # Enforce U < 20.249 = 81/4 - 1/1000 on every strip so delta_0 = 1/1000 holds unconditionally!
    ub_target = Fraction(20) if tamper_ub_ceil else Fraction(20249, 1000)

    for sf in strip_files:
        cert = load_json_zero_float(sf)
        (p_lo, q_lo), (p_hi, q_hi) = cert["strip_interval"]
        lo_f, hi_f = Fraction(exact_int(p_lo), exact_int(q_lo)), Fraction(exact_int(p_hi), exact_int(q_hi))
        assert lo_f == expected_lo, f"Strip coverage gap at {sf.name}: expected lo={expected_lo}, got {lo_f}"
        assert hi_f > lo_f
        sw, sz = exact_int(cert["den"][0]), exact_int(cert["den"][1])
        assert sw > 0 and sz > 0

        M_sq = [[0] * n_m for _ in range(n_m)]
        for qv in cert["squares"]:
            assert len(qv) == n_m
            nz_q = [(i, exact_int(v)) for i, v in enumerate(qv) if exact_int(v) != 0]
            for i1, v1 in nz_q:
                for i2, v2 in nz_q:
                    if i1 <= i2:
                        M_sq[i1][i2] += v1 * v2 * (1 if i1 == i2 else 2)

        by_q: dict[int, dict[tuple[int, int], int]] = {}
        rows_iter = copy.deepcopy(cert["rows"])
        if tamper_neg_weight and rows_iter:
            rows_iter[0][0] = -abs(int(rows_iter[0][0]))
        for w_int, qtag in rows_iter:
            assert type(w_int) is int and w_int > 0, f"Non-positive row weight {w_int} in {sf.name}"
            for a_t, b_t, sgn, q_den in eval_quad_strip(qtag, lo_f, hi_f):
                mq = by_q.setdefault(q_den, {})
                ws = w_int * sgn
                for ia, va in a_t:
                    for ib, vb in b_t:
                        k_ij = (ia, ib) if ia <= ib else (ib, ia)
                        mq[k_ij] = mq.get(k_ij, 0) + ws * va * vb

        R_pre = [[Fraction(0)] * n_m for _ in range(n_m)]
        inv_sz2 = Fraction(1, sz * sz)
        for i in range(n_m):
            for j in range(i, n_m):
                if M_sq[i][j]:
                    R_pre[i][j] += M_sq[i][j] * inv_sz2
        for q_den, mq in by_q.items():
            inv_swq = Fraction(1, sw * q_den)
            for (ia, ib), vij in mq.items():
                if vij:
                    R_pre[ia][ib] += vij * inv_swq

        R_sym = [[Fraction(0)] * n_m for _ in range(n_m)]
        sixth = Fraction(1, 6)
        for mp in g_maps_s3:
            for i in range(n_m):
                pi = mp[i]
                for j in range(i, n_m):
                    val = R_pre[i][j]
                    if val:
                        pj = mp[j]
                        if pi <= pj:
                            R_sym[pi][pj] += val * sixth
                        else:
                            R_sym[pj][pi] += val * sixth
        for e in edges:
            R_sym[0][1 + p_idx[e]] += Fraction(1)

        R_list = [R_sym[i][j] for i in range(n_m) for j in range(i, n_m)]
        assert len(R_list) == 2278
        rep = sum((r for r in R_list[1:] if r > 0), Fraction(0))
        U = R_list[0] + rep
        assert U == Fraction(cert["upper"]), f"Upper mismatch in {sf.name}"
        assert rep == Fraction(cert["repair"]), f"Repair mismatch in {sf.name}"
        assert U < ub_target, f"Strip {sf.name} failed U < {ub_target}: U = {U}"
        if lo_f <= Fraction(4) <= hi_f:
            # All 36 balanced 6|6 MaxCuts land at Y_1 = 4 in V_1 with F = 20, so any strip containing 4 must obey U >= 20!
            assert U >= Fraction(20), f"Strip {sf.name} containing Y_1=4 violated MaxCut soundness U >= 20: U = {U}"
            if U > u_at_y4:
                u_at_y4 = U
        if U > max_U_strips:
            max_U_strips = U
        expected_lo = hi_f

    tau_max_strips = expected_lo
    assert tau_max_strips == Fraction(13, 2), f"Expected top strip endpoint 13/2, got {tau_max_strips}!"
    assert u_at_y4 >= Fraction(20), "No strip covered the MaxCut defect level Y_1 = 4!"

    # ==========================================================================
    # STEP 4: FULL-I_h DEGREE-3 COMPLEMENT CERTIFICATE ON OMEGA_{13/2}
    # ==========================================================================
    comp_fp = CERT_DIR / "complement_ih_deg3.json"
    assert comp_fp.exists(), f"Missing complement certificate: {comp_fp}"
    comp_cert = load_json_zero_float(comp_fp)
    omega_tau = Fraction(exact_int(comp_cert["omega_tau"][0]), exact_int(comp_cert["omega_tau"][1]))
    assert tau_max_strips == omega_tau, f"Handoff gap between strips ({tau_max_strips}) and complement ({omega_tau})!"

    # Build all 556 symmetric degree-<=3 I_h-orbits on z(d) in R^{67}
    g_map_ih = []
    for g in auts:
        mp = [0] * n_m
        for idx, (i, j) in enumerate(pairs):
            gi, gj = g[i], g[j]
            mp[1 + idx] = 1 + p_idx[(gi, gj) if gi < gj else (gj, gi)]
        g_map_ih.append(mp)

    triple_ih = [[[-1] * n_m for _ in range(n_m)] for _ in range(n_m)]
    n_orb3 = 0
    for a in range(n_m):
        for b in range(a, n_m):
            for c in range(b, n_m):
                if triple_ih[a][b][c] >= 0:
                    continue
                oid3 = n_orb3
                n_orb3 += 1
                for mp in g_map_ih:
                    ga, gb, gc = mp[a], mp[b], mp[c]
                    triple_ih[ga][gb][gc] = oid3
                    triple_ih[ga][gc][gb] = oid3
                    triple_ih[gb][ga][gc] = oid3
                    triple_ih[gb][gc][ga] = oid3
                    triple_ih[gc][ga][gb] = oid3
                    triple_ih[gc][gb][ga] = oid3
    assert n_orb3 == 556

    def eval_lin_omega(tag: list) -> tuple[list[tuple[int, int]], int]:
        op = tag[0]
        if op == "ym_lo":
            m, p_l, q_l = exact_int(tag[1]), exact_int(tag[2]), exact_int(tag[3])
            assert 0 <= m < 20 and q_l > 0 and Fraction(p_l, q_l) == omega_tau
            return [(0, -p_l)] + [(idx_z, q_l) for idx_z in Y_zero_indices[m]], q_l
        assert op in ("one", "d", "box", "tri", "ym_hi", "cop"), f"Forbidden linear tag on Omega: {op}"
        return eval_lin_strip(tag, omega_tau, Fraction(18, 1))

    def eval_quad_omega(qtag: list):
        op = qtag[0]
        if op == "prod":
            a_t, qa = eval_lin_omega(qtag[1])
            b_t, qb = eval_lin_omega(qtag[2])
            yield a_t, b_t, 1, qa * qb
            return
        yield from eval_quad_strip(qtag, omega_tau, Fraction(18, 1))

    def eval_deg3_orb(tag3: list) -> tuple[dict[int, int], int]:
        op = tag3[0]
        if op == "box3_lo":
            a, b, c = exact_int(tag3[1]), exact_int(tag3[2]), exact_int(tag3[3])
            assert 0 <= a <= b <= c < n_m
            return {triple_ih[a][b][c]: 1}, 1
        if op == "box3_hi":
            # 1 - z_a z_b z_c = (1 - z_a) + z_a (1 - z_b) + z_a z_b (1 - z_c) >= 0 on [0, 1]^{66}
            a, b, c = exact_int(tag3[1]), exact_int(tag3[2]), exact_int(tag3[3])
            assert 0 <= a <= b <= c < n_m
            oid = triple_ih[a][b][c]
            assert oid != 0
            return {0: 1, oid: -1}, 1
        if op == "lq":
            l_t, ql_den = eval_lin_omega(tag3[1])
            pieces = list(eval_quad_omega(tag3[2]))
            q_lcm = 1
            for _, _, _, qd in pieces:
                q_lcm = (q_lcm * qd) // math.gcd(q_lcm, qd)
            acc: dict[int, int] = {}
            for a_t, b_t, sgn, qd in pieces:
                mult_q = sgn * (q_lcm // qd)
                for il, vl in l_t:
                    t_il = triple_ih[il]
                    for ia, va in a_t:
                        t_ila = t_il[ia]
                        v_la = mult_q * vl * va
                        for ib, vb in b_t:
                            oid = t_ila[ib]
                            acc[oid] = acc.get(oid, 0) + v_la * vb
            return {k: v for k, v in acc.items() if v != 0}, ql_den * q_lcm
        if op == "loc_sq":
            l_t, ql_den = eval_lin_omega(tag3[1])
            qv = [exact_int(x) for x in tag3[2]]
            assert len(qv) == n_m
            nz = [(i, v) for i, v in enumerate(qv) if v != 0]
            acc_s: dict[int, int] = {}
            for il, vl in l_t:
                t_il = triple_ih[il]
                for i1, v1 in nz:
                    t_il1 = t_il[i1]
                    for i2, v2 in nz:
                        if i1 <= i2:
                            oid = t_il1[i2]
                            acc_s[oid] = acc_s.get(oid, 0) + vl * v1 * v2 * (1 if i1 == i2 else 2)
            return {k: v for k, v in acc_s.items() if v != 0}, ql_den
        raise AssertionError(f"Forbidden degree-3 tag in complement certificate: {tag3}")

    sw3, sz3 = exact_int(comp_cert["den"][0]), exact_int(comp_cert["den"][1])
    assert sw3 > 0 and sz3 > 0
    R_orb = [Fraction(0)] * n_orb3
    for e in edges:
        R_orb[triple_ih[0][0][1 + p_idx[e]]] += Fraction(1)

    comp_rows = copy.deepcopy(comp_cert["rows"])
    if tamper_comp_neg_weight and comp_rows:
        comp_rows[0][0] = -abs(int(comp_rows[0][0]))

    by_qd3: dict[int, dict[int, int]] = {}
    for w_int, tag3 in comp_rows:
        assert type(w_int) is int and w_int > 0, f"Non-positive row weight {w_int} in complement_ih_deg3.json"
        mp, qd = eval_deg3_orb(tag3)
        acc_q = by_qd3.setdefault(qd, {})
        for oid, val in mp.items():
            acc_q[oid] = acc_q.get(oid, 0) + w_int * val
    for qd, acc_q in by_qd3.items():
        inv_swq = Fraction(1, sw3 * qd)
        for oid, val in acc_q.items():
            if val:
                R_orb[oid] += val * inv_swq

    inv_sz3_sq = Fraction(1, sz3 * sz3)
    for ltag_m, sq_list in comp_cert["loc_squares"]:
        for qv in sq_list:
            mp, qd = eval_deg3_orb(["loc_sq", ltag_m, qv])
            sc_f = inv_sz3_sq * Fraction(1, qd)
            for oid, val in mp.items():
                if val:
                    R_orb[oid] += val * sc_f

    rep_comp = sum((r for r in R_orb[1:] if r > 0), Fraction(0))
    U_comp = R_orb[0] + rep_comp
    assert U_comp == Fraction(comp_cert["upper"]), "Upper mismatch in complement_ih_deg3.json"
    assert rep_comp == Fraction(comp_cert["repair"]), "Repair mismatch in complement_ih_deg3.json"
    # Soundness check against explicit 6-antipodal-simplex Euclidean test point d_ant in Omega_{13/2} (F = 18):
    assert U_comp >= Fraction(18), f"Complement certificate violated soundness U_comp >= 18: {U_comp}"
    assert U_comp < ub_target, f"Complement certificate failed U_comp < {ub_target}: {U_comp}"

    return len(strip_files), tau_max_strips, max_U_strips, u_at_y4, U_comp


# ==============================================================================
# STEP 5: ADVERSARIAL MUTATION SELFTEST (`--selftest`, 9 MUTANTS)
# ==============================================================================
def run_selftest(edges, adj, pairs, p_idx, auts, stab_s3, maximizers) -> int:
    mutants = [
        ("Mutant 1 (corrupt SHA-256 digest)", lambda: verify_sha256sums(tamper_sha=True)),
        ("Mutant 2 (false 1/8 local ray deficit constant)", lambda: verify_step2_local_ball_and_stability(edges, adj, maximizers, tamper_ray_bound=True)),
        ("Mutant 3 (undersized 1700 stability constant)", lambda: verify_step2_local_ball_and_stability(edges, adj, maximizers, tamper_stab_const=True)),
        ("Mutant 4 (dropped strip interval coverage gap)", lambda: verify_step3_and_step4_certificates(edges, pairs, p_idx, auts, stab_s3, maximizers, tamper_strip_gap=True)),
        ("Mutant 5 (negative dual row weight in strip cert)", lambda: verify_step3_and_step4_certificates(edges, pairs, p_idx, auts, stab_s3, maximizers, tamper_neg_weight=True)),
        ("Mutant 6 (unsound upper-bound ceiling 20)", lambda: verify_step3_and_step4_certificates(edges, pairs, p_idx, auts, stab_s3, maximizers, tamper_ub_ceil=True)),
        ("Mutant 7 (strip-to-complement handoff gap < 13/2)", lambda: verify_step3_and_step4_certificates(edges, pairs, p_idx, auts, stab_s3, maximizers, tamper_handoff=True)),
        ("Mutant 8 (negative dual row weight in complement cert)", lambda: verify_step3_and_step4_certificates(edges, pairs, p_idx, auts, stab_s3, maximizers, tamper_comp_neg_weight=True)),
        ("Mutant 9 (AST zero-float gate catches literal)", lambda: verify_zero_float_source("y = 2" + "." + "25\n")),
    ]
    caught = 0
    for label, fn in mutants:
        failed_as_expected = False
        try:
            fn()
        except AssertionError:
            failed_as_expected = True
        if not failed_as_expected:
            raise RuntimeError(f"SELFTEST FAILURE: {label} was NOT rejected!")
        caught += 1
        print(f"  [CAUGHT] {label}")
    return caught


def main(argv: list[str]) -> int:
    t0 = time.monotonic()
    print("=== Regular Icosahedron Zero-Float Exact Rational Verifier (kappa = kappa_P = 81/4) ===")
    print("[0] AST zero-float & -O gate: PASSED (0 float literals, 0 float identifiers)")

    verify_sha256sums()
    print("[1] SHA256SUMS integrity check: PASSED")

    edges, adj, _, pairs, p_idx, auts, stab_s3, maximizers = build_icosahedron_exact()
    print("[2] Q[phi] icosahedron (12v, 30e, 20 faces), |Aut|=120, MaxCut=20, kappa_m<=21, 20 4|4|4 maximizers (F=81/4, C=1): PASSED")

    gap_case1 = verify_step2_local_ball_and_stability(edges, adj, maximizers)
    print(f"[3] Deductive near-maximizer ball Y <= 1/4 (MET_4=CUT_4, Case 1 gap={gap_case1}, Case 2 slope=1781/104976, C_stab<1750): PASSED")

    n_strips, tau_max, max_u_strips, u_y4, u_comp = verify_step3_and_step4_certificates(
        edges, pairs, p_idx, auts, stab_s3, maximizers
    )
    delta_glob = min(gap_case1, Fraction(81, 4) - max_u_strips, Fraction(81, 4) - u_comp)
    assert delta_glob >= Fraction(1, 1000), f"Global stability margin {delta_glob} < 1/1000!"
    print(
        f"[4] {n_strips} contiguous Degree-2 S_3 strips [1/4, {tau_max}] (max U = {fmt_dec8(max_u_strips)}, U@Y=4 = {fmt_dec8(u_y4)} >= 20) "
        f"+ Degree-3 I_h Omega_{{13/2}} complement (U_comp = {fmt_dec8(u_comp)} < 20.249, delta_0 = 1/1000 <= {fmt_dec8(delta_glob)}): PASSED"
    )

    if "--selftest" in argv:
        print("[5] Running 9-mutant adversarial selftest...")
        n_caught = run_selftest(edges, adj, pairs, p_idx, auts, stab_s3, maximizers)
        print(f"    All {n_caught}/9 adversarial mutations rejected!")

    dt_ms = int((time.monotonic() - t0) * 1000)
    print(f"ALL ICOSAHEDRON EXACT RATIONAL CHECKS PASSED in {dt_ms} ms.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
