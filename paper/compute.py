#!/usr/bin/env python3
"""Hermetic exact computation for the gap-gcd and shifted-divisibility notes.

Computes from first principles every arithmetic, clique, coloring, and
small-window value emitted to `numbers.json` through `ouropen_emit.Emitter`
(the D_n clique thresholds through 15,120, the 66-vertex induced subgraph H
with a fresh independent DSATUR non-7-colorability search of 5,056 nodes and
explicit 8-coloring, the 2-adic coloring check on D_14850, exact T(M) tables
for M = 2..12, and shift-graph homomorphism checks for k = 0, 1).  No
manuscript or metadata file is read.  Section 2 describes the 6,470-operation Lean
proof tape in GapGcdGraph. The kernel verifies the tape, which this script
does not emit. Section 2.1 reports the SAT result for the 116-vertex core
at n = 4500. Section 3 reports the SAT results for M = 54 and 55. This
script does not rerun the SAT solvers.

Graph families:
  D_n : vertices 1..n, u ~ v iff gcd(u, v) = |u - v|.
  T(M): vertices M..M^2 - 1, u ~ v (u < v) iff u divides v + 1.
"""

from __future__ import annotations

# Standard Library
from fractions import Fraction
from math import factorial, gcd
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

# First Party
from ouropen_emit import Emitter  # noqa: E402

# Box 1 adjacency rules.
def gap_gcd_adj(u: int, v: int) -> bool:
    """D_n edge: distinct u, v with gcd(u, v) = |u - v|."""
    return u != v and gcd(u, v) == abs(u - v)


def shifted_div_adj(u: int, v: int) -> bool:
    """T(M): min(u, v) divides max(u, v) + 1."""
    a, b = min(u, v), max(u, v)
    return a != b and (b + 1) % a == 0


# Certificate subgraph H of D_n: each vertex as exponents of the first five
# primes (2, 3, 5, 7, 11), so the list is visibly 11-smooth.
H_EXPONENTS = (
    (3, 1, 1, 1, 1), (6, 1, 0, 2, 0), (1, 3, 2, 1, 0), (7, 1, 2, 0, 0),
    (3, 5, 1, 0, 0), (2, 2, 2, 0, 1), (5, 2, 1, 1, 0), (7, 4, 0, 0, 0),
    (0, 3, 1, 1, 1), (6, 1, 1, 0, 1), (3, 3, 0, 2, 0), (2, 5, 0, 0, 1),
    (9, 1, 0, 1, 0), (2, 0, 1, 2, 1), (4, 3, 2, 0, 0), (1, 2, 1, 0, 2),
    (0, 7, 1, 0, 0), (5, 0, 0, 3, 0), (3, 0, 3, 0, 1), (0, 2, 2, 2, 0),
    (4, 2, 0, 1, 1), (6, 0, 2, 1, 0), (10, 0, 0, 0, 1), (2, 4, 1, 1, 0),
    (8, 2, 1, 0, 0), (1, 1, 2, 1, 1), (5, 1, 0, 0, 2), (4, 6, 0, 0, 0),
    (4, 1, 1, 2, 0), (3, 3, 1, 0, 1), (0, 5, 0, 2, 0), (5, 1, 3, 0, 0),
    (6, 3, 0, 1, 0), (2, 0, 2, 0, 2), (1, 5, 2, 0, 0), (5, 0, 1, 1, 1),
    (0, 2, 3, 0, 1), (1, 4, 0, 1, 1), (8, 0, 0, 2, 0), (3, 2, 2, 1, 0),
    (7, 2, 0, 0, 1), (0, 1, 1, 1, 2), (9, 0, 2, 0, 0), (3, 1, 0, 2, 1),
    (5, 4, 1, 0, 0), (2, 3, 0, 0, 2), (4, 1, 2, 0, 1), (1, 3, 1, 2, 0),
    (0, 5, 1, 0, 1), (7, 1, 1, 1, 0), (0, 0, 2, 2, 1), (2, 3, 3, 0, 0),
    (4, 0, 0, 1, 2), (3, 5, 0, 1, 0), (9, 3, 0, 0, 0), (2, 2, 1, 1, 1),
    (8, 0, 1, 0, 1), (5, 2, 0, 2, 0), (0, 4, 2, 1, 0), (4, 4, 0, 0, 1),
    (11, 0, 0, 1, 0), (6, 2, 2, 0, 0), (3, 1, 1, 0, 2), (2, 6, 1, 0, 0),
    (6, 1, 0, 1, 1), (1, 3, 2, 0, 1),
)

CLIQUE_TARGET = 7  # scan thresholds of omega(D_n) for clique sizes 1..7
COLORS_REFUTED = 7  # Theorem 3 rules out proper colorings with 7 colors
SMALL_N_MAX = 40  # exact chi(D_n) for n <= SMALL_N_MAX
T_TABLE_MAX = 12  # Table 2 covers T(M) for 2 <= M <= T_TABLE_MAX
PROP7_MAX = 1000  # check the Proposition 8 color count for 2 <= M <= PROP7_MAX
T_SAT = (54, 55)  # sizes of the two reported SAT instances for T(M)


# ---------------------------------------------------------------------------
# Number-theory helpers
# ---------------------------------------------------------------------------
def first_primes(count: int) -> list[int]:
    out: list[int] = []
    cand = 2
    while len(out) < count:
        if all(cand % p for p in out):
            out.append(cand)
        cand += 1
    return out


def divisors(n: int) -> list[int]:
    small, large = [], []
    d = 1
    while d * d <= n:
        if n % d == 0:
            small.append(d)
            if d * d != n:
                large.append(n // d)
        d += 1
    return small + large[::-1]


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def floor_log2(n: int) -> int:
    return n.bit_length() - 1


def is_smooth(n: int, primes: list[int]) -> bool:
    for p in primes:
        while n % p == 0:
            n //= p
    return n == 1


# ---------------------------------------------------------------------------
# Generic graph helpers (adjacency as dict[int, set[int]])
# ---------------------------------------------------------------------------
def build_graph(verts: list[int], adj) -> dict[int, set[int]]:
    g = {v: set() for v in verts}
    for i, u in enumerate(verts):
        for w in verts[i + 1:]:
            if adj(u, w):
                g[u].add(w)
                g[w].add(u)
    return g


def edge_count(g: dict[int, set[int]]) -> int:
    return sum(len(s) for s in g.values()) // 2


def has_clique(cands: list[int], nbr, need: int) -> bool:
    """True if `cands` contains `need` pairwise adjacent vertices."""
    if need == 0:
        return True
    if len(cands) < need:
        return False
    for i, u in enumerate(cands):
        rest = [w for w in cands[i + 1:] if w in nbr[u]]
        if has_clique(rest, nbr, need - 1):
            return True
    return False


def all_cliques(g: dict[int, set[int]], size: int) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []

    def grow(cl: list[int], cands: list[int]) -> None:
        if len(cl) == size:
            out.append(tuple(cl))
            return
        for i, u in enumerate(cands):
            grow(cl + [u], [w for w in cands[i + 1:] if w in g[u]])

    grow([], sorted(g))
    return out


class Colorer:
    """Exact k-colorability by DSATUR branching with forward checking."""

    def __init__(self, g: dict[int, set[int]], k: int) -> None:
        self.g = g
        self.k = k
        self.nodes = 0

    def solve(self, pre: dict[int, int] | None = None) -> dict[int, int] | None:
        col: dict[int, int] = {}
        for v, c in (pre or {}).items():
            if any(col.get(w) == c for w in self.g[v]):
                return None
            col[v] = c
        return self._rec(col)

    def _rec(self, col: dict[int, int]) -> dict[int, int] | None:
        self.nodes += 1
        free = [v for v in self.g if v not in col]
        if not free:
            return dict(col)
        best, best_key, best_opts = None, None, None
        for v in free:
            used = {col[w] for w in self.g[v] if w in col}
            opts = [c for c in range(self.k) if c not in used]
            if not opts:
                return None
            key = (len(opts), -len(self.g[v]))
            if best_key is None or key < best_key:
                best, best_key, best_opts = v, key, opts
        # Symmetry: never open more than one fresh color.
        top = max(col.values(), default=-1)
        tried_fresh = False
        for c in best_opts:
            if c > top:
                if tried_fresh:
                    continue
                tried_fresh = True
            col[best] = c
            res = self._rec(col)
            if res is not None:
                return res
            del col[best]
        return None


def chromatic_number(g: dict[int, set[int]]) -> tuple[int, dict[int, int]]:
    if not g:
        return 0, {}
    k = 1
    while True:
        res = Colorer(g, k).solve()
        if res is not None:
            return k, res
        k += 1


def is_proper(g: dict[int, set[int]], col: dict[int, int]) -> bool:
    return all(col[u] != col[w] for u in g for w in g[u])


def shortest_odd_cycle(g: dict[int, set[int]]) -> list[int] | None:
    """Shortest odd cycle via BFS from every root (small graphs only)."""
    best: list[int] | None = None
    for root in sorted(g):
        dist, par = {root: 0}, {root: None}
        queue = [root]
        for u in queue:
            for w in sorted(g[u]):
                if w not in dist:
                    dist[w], par[w] = dist[u] + 1, u
                    queue.append(w)
                elif dist[w] == dist[u] and u < w:
                    pu, pw = [u], [w]
                    while pu[-1] != pw[-1]:
                        pu.append(par[pu[-1]])
                        pw.append(par[pw[-1]])
                    cyc = pu + pw[-2::-1]
                    if best is None or len(cyc) < len(best):
                        best = cyc
    return best


# ---------------------------------------------------------------------------
# D_n: clique thresholds (largest element of a k-clique is the scan index v)
# ---------------------------------------------------------------------------
def top_clique_exists(v: int, need: int) -> bool:
    """Does D_v contain a clique of size need + 1 whose largest element is v?

    Neighbors u < v of v satisfy v - u | v, so they are v - d for proper
    divisors d of v.
    """
    cands = [v - d for d in divisors(v) if d < v]
    if len(cands) < need:
        return False
    nbr = {u: set() for u in cands}
    for i, u in enumerate(cands):
        for w in cands[i + 1:]:
            if gap_gcd_adj(u, w):
                nbr[u].add(w)
                nbr[w].add(u)
    alive = set(cands)
    changed = True
    while changed:
        changed = False
        for u in list(alive):
            if len(nbr[u] & alive) < need - 1:
                alive.discard(u)
                changed = True
    pool = sorted(alive)
    sub = {u: nbr[u] & alive for u in pool}
    return has_clique(pool, sub, need)


def clique_thresholds(kmax: int) -> dict[int, int]:
    """Least n with omega(D_n) >= k, for k = 1..kmax."""
    out = {1: 1}
    best, v = 1, 1
    while best < kmax:
        v += 1
        if top_clique_exists(v, best):
            best += 1
            out[best] = v
    return out


def factor_tex(n: int) -> str:
    """Prime factorization of n as a LaTeX math string."""
    if n == 1:
        return '1'
    parts, p = [], 2
    while n > 1:
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        if k:
            parts.append(f'{p}^{{{k}}}' if k > 1 else f'{p}')
        p += 1
    return '\\cdot '.join(parts)


def threshold_rows(thr: dict[int, int]) -> list[str]:
    """Rows: k, least n with omega >= k, last n with omega = k, factorization."""
    rows = []
    for k in sorted(thr):
        lo = f'{thr[k]:,}'.replace(',', '{,}')
        hi = (f"${thr[k + 1] - 1:,}$".replace(',', '{,}') if k + 1 in thr
              else '--')
        rows.append(f'${k}$ & ${lo}$ & {hi} & ${factor_tex(thr[k])}$')
    return rows


def omega_from_thresholds(n: int, thr: dict[int, int]) -> int:
    return max(k for k, t in thr.items() if t <= n)


def gap_gcd_edges(n: int):
    """All edges (u, u + g) of D_n: gcd(u, v) = v - u = g iff g | u."""
    for g in range(1, n):
        for u in range(g, n - g + 1, g):
            yield u, u + g


def small_gap_graph(n: int) -> dict[int, set[int]]:
    return build_graph(list(range(1, n + 1)), gap_gcd_adj)


def find_induced_c5(g: dict[int, set[int]]) -> tuple[int, ...] | None:
    vs = sorted(g)
    for a in vs:
        for b in g[a]:
            for c in g[b] - {a} - g[a]:
                for d in g[c] - {a, b} - g[a] - g[b]:
                    for e in (g[d] & g[a]) - {b, c} - g[b] - g[c]:
                        return (a, b, c, d, e)
    return None


def find_induced_claw(g: dict[int, set[int]]) -> tuple[int, ...] | None:
    for center in sorted(g):
        nb = sorted(g[center])
        for i, x in enumerate(nb):
            for j in range(i + 1, len(nb)):
                y = nb[j]
                if y in g[x]:
                    continue
                for z in nb[j + 1:]:
                    if z not in g[x] and z not in g[y]:
                        return (center, x, y, z)
    return None


def is_induced_cycle(g: dict[int, set[int]], cyc: tuple[int, ...]) -> bool:
    k = len(cyc)
    for i in range(k):
        for j in range(i + 1, k):
            want = (j - i) in (1, k - 1)
            if (cyc[j] in g[cyc[i]]) != want:
                return False
    return True


# ---------------------------------------------------------------------------
# T(M)
# ---------------------------------------------------------------------------
def window_graph(m: int) -> dict[int, set[int]]:
    hi = m * m
    g = {v: set() for v in range(m, hi)}
    for u in range(m, hi):
        w = 2 * u - 1
        while w < hi:
            if w > u:
                g[u].add(w)
                g[w].add(u)
            w += u
    return g


def window_edge_count(m: int) -> int:
    hi = m * m
    # w > u, w < hi, u | w + 1  <=>  w = q u - 1 with 2 <= q <= hi // u
    return sum(max(0, hi // u - 1) for u in range(m, hi))


def is_triangle_free(g: dict[int, set[int]]) -> bool:
    return all(not (g[u] & g[w]) for u in g for w in g[u] if u < w)


def largest_component(g: dict[int, set[int]]) -> list[int]:
    seen: set[int] = set()
    best: list[int] = []
    for s in sorted(g):
        if s in seen:
            continue
        comp, stack = [], [s]
        seen.add(s)
        while stack:
            u = stack.pop()
            comp.append(u)
            for w in g[u]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        if len(comp) > len(best):
            best = comp
    return sorted(best)


def gap_seq(w: int) -> list[int]:
    s = [0]
    for _ in range(w):
        s.append(s[-1] + 2 * factorial(s[-1]))
    return s


def shift_hom_check(k: int) -> tuple[int, bool]:
    """Build the shift-graph homomorphism for N = 2^k + 1 and verify it."""
    n_pts = 2 ** k + 1
    s = gap_seq(n_pts)
    big_s = s[n_pts]
    ell = 2 * factorial(big_s)
    m = ell + 1
    p = ell * m

    def vert(x: int, y: int) -> int:
        num, den = p - big_s + s[x], s[y] - s[x]
        assert num % den == 0
        return num // den

    ok = True
    pts = range(n_pts)
    for x in pts:
        for y in pts:
            if x < y:
                ok &= m <= vert(x, y) < m * m
    for z in pts:
        for x in pts:
            for y in pts:
                if z < x < y:
                    a, b = vert(z, x), vert(x, y)
                    ok &= b < a and (a + 1) % b == 0
    return m, ok


def prop7_colors(m: int) -> int:
    """Colors used by c(v) = floor(log2(v - 1)) on M..M^2 - 1."""
    return floor_log2(m * m - 2) - floor_log2(m - 1) + 1


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def main() -> None:
    e = Emitter()

    # ---- certificate subgraph H ------------------------------------------
    primes = first_primes(len(H_EXPONENTS[0]))
    h_verts = sorted(prod_pow(primes, ex) for ex in H_EXPONENTS)
    e.check('h_distinct', len(set(h_verts)) == len(h_verts))
    e.check('h_smooth', all(is_smooth(v, primes) for v in h_verts))
    n_star = max(h_verts)
    h = build_graph(h_verts, gap_gcd_adj)
    degs = [len(h[v]) for v in h_verts]
    e.emit('smooth_prime', primes[-1], note='largest prime in H factorizations')
    e.emit('n_star', n_star,
           note='largest vertex of H and witness n for Lemma 1 and Theorems 2–4')
    e.emit('h_min', min(h_verts), note='smallest vertex of H')
    e.emit('h_order', len(h_verts), note='vertices of H')
    e.emit('h_size', edge_count(h), note='edges of H')
    e.emit('h_deg_min', min(degs))
    e.emit('h_deg_max', max(degs))
    e.emit('h_deg_mean', Fraction(2 * edge_count(h), len(h_verts)),
           tex=f'{2 * edge_count(h) / len(h_verts):.2f}',
           note='mean degree of H')

    cliques6 = all_cliques(h, CLIQUE_TARGET - 1)
    e.check('h_no_7_clique', not all_cliques(h, CLIQUE_TARGET))
    clique = min(cliques6, key=lambda c: (max(c), max(c) - min(c)))
    e.emit('h_six_cliques', len(cliques6), note='6-cliques inside H')
    for idx, v in enumerate(clique):
        e.emit(f'clq_{"abcdef"[idx]}', v, note='Lemma 1 clique vertex')
    e.check('clique_pairwise', all(
        gap_gcd_adj(a, b) for i, a in enumerate(clique) for b in clique[i + 1:]))
    top = max(clique)
    e.emit('clq_top', top)
    e.check('clq_top_is_f', top == clique[-1])
    gaps = sorted(top - u for u in clique[:-1])
    e.emit('clq_gaps', len(gaps),
           tex=', '.join(str(x) for x in gaps), note='v - u_i for the clique')
    e.emit('clq_quots', len(gaps),
           tex=', '.join(str(top // (top - u)) for u in clique[:-1]),
           note='m_i = v/(v - u_i) for the clique')
    e.check('clq_gaps_divide', all(top % d == 0 for d in gaps))
    # Quotient criterion (m' - m) | m (m - 1) for the ten pairs m < m'.
    quots = [top // (top - u) for u in clique[:-1]]
    pairs = [(a, b) for i, a in enumerate(quots) for b in quots[i + 1:]]
    e.check('clq_quot_criterion',
            all(a * (a - 1) % (b - a) == 0 for a, b in pairs))
    e.emit('clq_pairs', len(pairs), note='pairs of lower clique vertices')
    e.emit('clq_pair_quots_list', len(pairs),
           tex=', '.join(str(a * (a - 1) // (b - a)) for a, b in pairs),
           note="m(m - 1)/(m' - m) over the pairs m < m'")

    h_rest = [v for v in h_verts if v not in clique]
    e.emit('h_list_clique', len(clique),
           tex=', '.join(str(v) for v in clique), note='clique part of H')
    e.emit('h_list_rest', len(h_rest),
           tex=', '.join(str(v) for v in h_rest), note='other vertices of H')
    e.emit('h_rest_count', len(h_rest))

    # Exact non-7-colorability of H with the clique precolored 0..5.
    pre = {v: i for i, v in enumerate(clique)}
    col7 = Colorer(h, COLORS_REFUTED)
    e.check('h_not_7_colorable', col7.solve(pre) is None)
    e.emit('h_dsatur_nodes', col7.nodes,
           note='search nodes of the independent Python DSATUR refutation')
    col8 = Colorer(h, COLORS_REFUTED + 1)
    h_col8 = col8.solve(pre)
    e.check('h_8_colorable', h_col8 is not None and is_proper(h, h_col8))
    e.emit('h_chi', COLORS_REFUTED + 1, note='chi(H)')
    h_v2 = {v: v2(v) for v in h_verts}
    e.check('h_v2_proper', is_proper(h, h_v2))
    e.emit('h_v2_colors', len(set(h_v2.values())),
           note='distinct 2-adic valuations on H')
    e.emit('h_v2_lo', min(h_v2.values()))
    e.emit('h_v2_hi', max(h_v2.values()))

    # ---- clique thresholds of D_n -----------------------------------------
    thr = clique_thresholds(CLIQUE_TARGET)
    for k in range(1, CLIQUE_TARGET + 1):
        e.emit(f'thr_{k}', thr[k], note=f'least n with omega(D_n) >= {k}')
    e.emit_table('thr_table', ' \\\\\n'.join(threshold_rows(thr)) + ' \\\\')
    omega_star = omega_from_thresholds(n_star, thr)
    e.emit('omega_star', omega_star, note='omega(D_n) at n = n_star')
    e.check('omega_star_six', omega_star == CLIQUE_TARGET - 1)
    e.emit('omega_plateau_hi', thr[CLIQUE_TARGET] - 1,
           note='largest n with omega(D_n) = 6')
    e.emit('m1_max', n_star // (CLIQUE_TARGET - 1),
           note='bound on m_1 in Theorem 2')


    # ---- whole-graph facts for D_n --------------------------------------
    n_edges, v2_ok, gap_ok = 0, True, True
    for u, w in gap_gcd_edges(n_star):
        n_edges += 1
        v2_ok &= v2(u) != v2(w)
    e.check('dn_v2_proper', v2_ok)
    e.emit('dn_star_edges', n_edges, note='edges of D_{n_star}')
    e.emit('v2_bound_star', floor_log2(n_star) + 1,
           note='floor(log2 n_star) + 1 colors')
    for u, w in [(a, b) for a in range(1, SMALL_N_MAX + 1)
                 for b in range(a + 1, SMALL_N_MAX + 1)]:
        gap_ok &= gap_gcd_adj(u, w) == ((w - u) != 0 and u % (w - u) == 0)
    e.check('gap_edge_characterization', gap_ok)

    # Small n: chromatic numbers, perfectness witnesses.
    chi_small = {}
    for n in range(1, SMALL_N_MAX + 1):
        chi_small[n] = chromatic_number(small_gap_graph(n))[0]
    first_gap = min(n for n in chi_small
                    if chi_small[n] > omega_from_thresholds(n, thr))
    e.emit('chi_gap_n', first_gap, note='least n with chi(D_n) > omega(D_n)')
    e.emit('chi_gap_prev', first_gap - 1)
    e.emit('chi_at_gap', chi_small[first_gap])
    e.emit('omega_at_gap', omega_from_thresholds(first_gap, thr))
    e.emit('chi_before_gap', chi_small[first_gap - 1])
    e.check('chi_before_equals_omega',
            chi_small[first_gap - 1] == omega_from_thresholds(first_gap - 1, thr))
    e.check('chi_small_le_omega_plus_one', all(
        chi_small[n] <= omega_from_thresholds(n, thr) + 1 for n in chi_small))
    e.emit('small_n_max', SMALL_N_MAX, note='input_param: exact chi range')

    c5_n = next(n for n in range(1, SMALL_N_MAX + 1)
                if find_induced_c5(small_gap_graph(n)) is not None)
    claw_n = next(n for n in range(1, SMALL_N_MAX + 1)
                  if find_induced_claw(small_gap_graph(n)) is not None)
    g_c5 = small_gap_graph(c5_n)
    c5 = canonical_cycle(find_induced_c5(g_c5))
    e.check('c5_induced', is_induced_cycle(g_c5, c5))
    e.check('c5_unique_top', max(c5) == c5_n)
    e.emit('c5_n', c5_n, note='least n with an induced C5 in D_n')
    e.emit('c5_cycle', len(c5), tex=', '.join(str(x) for x in c5))
    claw = find_induced_claw(small_gap_graph(claw_n))
    e.emit('claw_n', claw_n, note='least n with an induced claw in D_n')
    e.emit('claw_center', claw[0])
    e.emit('claw_leaves', len(claw) - 1,
           tex=', '.join(str(x) for x in claw[1:]))

    # ---- T(M) ---------------------------------------------------------------
    rows = []
    for m in range(2, T_TABLE_MAX + 1):
        g = window_graph(m)
        e.check(f'tm_edges_formula_{m}', edge_count(g) == window_edge_count(m))
        e.check(f'tm_triangle_free_{m}', is_triangle_free(g))
        chi, colr = chromatic_number(g)
        e.check(f'tm_proper_{m}', is_proper(g, colr))
        iso = sum(1 for v in g if not g[v])
        comp = len(largest_component(g))
        rows.append((m, len(g), edge_count(g), iso, comp, chi,
                     prop7_colors(m)))
    e.emit_table('tm_table', ' \\\\\n'.join(
        ' & '.join(f'${x}$' for x in r) for r in rows) + ' \\\\')
    e.emit('t_table_max', T_TABLE_MAX, note='input_param: Table 2 range')
    chis = {r[0]: r[5] for r in rows}
    first3 = min(m for m in chis if chis[m] >= 3)
    e.emit('tm_first_chi3', first3, note='least M with chi(T(M)) = 3')
    e.emit('tm_bip_m', first3 - 1)
    e.emit('tm_chi_bip', chis[first3 - 1])
    e.emit('tm_chi_first3', chis[first3])
    e.emit('tm_max_chi_table', max(chis.values()))
    g6 = window_graph(first3)
    comp6 = largest_component(g6)
    sub6 = {v: g6[v] & set(comp6) for v in comp6}
    cyc = shortest_odd_cycle(sub6)
    e.check('t6_odd_cycle', cyc is not None and len(cyc) % 2 == 1)
    e.check('t6_cycle_edges', all(
        cyc[(i + 1) % len(cyc)] in g6[cyc[i]] for i in range(len(cyc))))
    e.emit('t6_order', len(g6))
    e.emit('t6_size', edge_count(g6))
    e.emit('t6_comp', len(comp6), note='largest component of T(6)')
    e.emit('t6_cycle_len', len(cyc))
    e.emit('t6_cycle', len(cyc), tex=', '.join(str(x) for x in cyc))
    _, col6 = chromatic_number(sub6)
    classes = [sorted(v for v in comp6 if col6[v] == c) for c in range(3)]
    for idx, cls in enumerate(classes):
        e.emit(f't6_class_{"abc"[idx]}', len(cls),
               tex=', '.join(str(x) for x in cls))
    e.check('t6_three_coloring', is_proper(sub6, col6))

    for m in T_SAT:
        e.emit(f'tsat_{m}_m', m, note='input_param: reported SAT instance')
        e.emit(f'tsat_{m}_order', m * m - m)
        e.emit(f'tsat_{m}_size', window_edge_count(m))

    # Proposition 8 color count.
    excess = [prop7_colors(m) - floor_log2(m) for m in range(2, PROP7_MAX + 1)]
    e.check('prop7_le_log_plus_two', max(excess) <= 2)
    e.emit('prop7_excess_max', max(excess))
    e.emit('prop7_max', PROP7_MAX, note='input_param: Proposition 8 range')
    first_plus2 = 2 + excess.index(2)
    e.emit('prop7_first_plus2', first_plus2,
           note='least M using floor(log2 M) + 2 colors')
    prop7_ok = True
    prop7_norm_ok = True
    for m in range(2, T_TABLE_MAX + 1):
        g = window_graph(m)
        prop7_ok &= is_proper(g, {v: floor_log2(v - 1) for v in g})
        prop7_ok &= len({floor_log2(v - 1) for v in g}) == prop7_colors(m)
        norm_col = {v: floor_log2((v - 1) // (m - 1)) for v in g}
        prop7_norm_ok &= is_proper(g, norm_col)
        prop7_norm_ok &= max(norm_col.values()) + 1 <= floor_log2(m) + 1
    e.check('prop7_proper_small', prop7_ok)
    e.check('prop7_norm_proper_small', prop7_norm_ok)

    # gapSeq and the shift-graph homomorphism for N = 2, 3.
    s = gap_seq(3)
    e.emit('gs_two', s[2])
    e.emit('gs_three', s[3])
    m0, ok0 = shift_hom_check(0)
    m1, ok1 = shift_hom_check(1)
    e.check('shift_hom_k0', ok0)
    e.check('shift_hom_k1', ok1)
    e.emit('m_k0', m0, note='M(0) = 2 (s_2)! + 1')
    e.emit('m_k1_bits', m1.bit_length(), note='bits of M(1) = 2 (s_3)! + 1')
    e.emit('m_k1_digits', len(str(m1)), note='decimal digits of M(1)')

    e.save()


def canonical_cycle(cyc: tuple[int, ...]) -> tuple[int, ...]:
    """Rotate to start at the maximum, then step to the smaller neighbor."""
    i = cyc.index(max(cyc))
    rot = cyc[i:] + cyc[:i]
    if rot[1] > rot[-1]:
        rot = (rot[0],) + tuple(reversed(rot[1:]))
    return rot


def prod_pow(primes: list[int], exps: tuple[int, ...]) -> int:
    out = 1
    for p, k in zip(primes, exps):
        out *= p ** k
    return out


if __name__ == '__main__':
    main()
