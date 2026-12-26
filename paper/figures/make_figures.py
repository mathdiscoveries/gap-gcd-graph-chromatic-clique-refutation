#!/usr/bin/env python3
"""Generate the two figures of the gap-gcd / shifted-divisibility note.

Standalone: recomputes the D_n clique-number staircase, the 66-vertex
certificate subgraph H, and the small shifted-divisibility windows T(M)
directly from the graph definitions without importing compute.py.  Panel A
also annotates the separately reported dual-solver SAT witness SAT_LO = 4500
(lower bound 8) and the certified Lean lower bound 8 at n = 14,850 as
documented in Section 4.

  figures/hero_divisibility_graphs.png   6.5 x 1.75 in, 300 DPI
  figures/discovery_architecture.png     6.8 x 2.35 in, 300 DPI
"""

from __future__ import annotations

# Standard Library
from math import gcd
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch  # noqa: E402
import networkx as nx  # noqa: E402

HERE = Path(__file__).resolve().parent
NAVY = '#1B365D'
TEAL = '#2A7B88'
AMBER = '#C87D20'
GRAY = '#7A8494'
LIGHT = '#E9EDF2'
INK = '#1F2933'

plt.rcParams.update({
    'font.family': 'sans-serif',
    'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
    'font.size': 8,
    'axes.titlesize': 8.5,
    'axes.labelsize': 8,
    'xtick.labelsize': 8,
    'ytick.labelsize': 8,
    'figure.facecolor': 'white',
    'savefig.facecolor': 'white',
    'axes.edgecolor': GRAY,
})

N_STAR = 14850
SAT_LO = 4500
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


def gap_adj(u: int, v: int) -> bool:
    return u != v and gcd(u, v) == abs(u - v)


def divisors(n: int) -> list[int]:
    return [d for d in range(1, n + 1) if n % d == 0] if n < 64 else (
        sorted({d for i in range(1, int(n ** 0.5) + 1) if n % i == 0
                for d in (i, n // i)}))


def has_clique(cands, nbr, need):
    if need == 0:
        return True
    for i, u in enumerate(cands):
        if len(cands) - i < need:
            return False
        if has_clique([w for w in cands[i + 1:] if w in nbr[u]], nbr, need - 1):
            return True
    return False


PLOT_XMAX = 22000


def thresholds(kmax: int = 7, xmax: int = PLOT_XMAX) -> dict[int, int]:
    out, best = {1: 1}, 1
    for v in range(2, xmax + 1):
        cands = [v - d for d in divisors(v) if d < v]
        if len(cands) < best:
            continue
        nbr = {u: {w for w in cands if gap_adj(u, w)} for u in cands}
        if has_clique(cands, nbr, best):
            best += 1
            out[best] = v
    assert best == kmax and max(out) == kmax, (
        f'Expected max clique {kmax} through {xmax}, got {best}: {out}'
    )
    return out


def window_graph(m: int) -> nx.Graph:
    g = nx.Graph()
    g.add_nodes_from(range(m, m * m))
    for u in range(m, m * m):
        for w in range(2 * u - 1, m * m, u):
            g.add_edge(u, w)
    return g


def h_graph() -> nx.Graph:
    verts = []
    for ex in H_EXPONENTS:
        v = 1
        for p, k in zip((2, 3, 5, 7, 11), ex):
            v *= p ** k
        verts.append(v)
    g = nx.Graph()
    g.add_nodes_from(verts)
    for i, u in enumerate(verts):
        for w in verts[i + 1:]:
            if gap_adj(u, w):
                g.add_edge(u, w)
    return g


# ---------------------------------------------------------------------------
def hero() -> None:
    thr = thresholds()
    fig = plt.figure(figsize=(6.5, 1.75), dpi=300)
    ax = fig.add_axes([0.065, 0.25, 0.47, 0.62])
    xs = [1]
    ys = [1]
    for k in sorted(thr)[1:]:
        xs += [thr[k], thr[k]]
        ys += [k - 1, k]
    xs.append(PLOT_XMAX)
    ys.append(ys[-1])
    ax.axvspan(SAT_LO, thr[7] - 1, color=AMBER, alpha=0.16, lw=0)
    ax.plot(xs, ys, color=NAVY, lw=1.6, label=r'$\omega(D_n)$')
    ns = [2 ** j for j in range(0, 15)] + [PLOT_XMAX]
    lb = [j + 1 for j in range(0, 15)] + [15]
    ax.step(ns, lb, where='post', color=GRAY, lw=1.0, ls='--',
            label=r'$\lfloor\log_2 n\rfloor+1$')
    for k in sorted(thr):
        ax.plot(thr[k], k, 'o', ms=2.6, color=NAVY)
    ax.plot([N_STAR], [8], marker='D', ms=4.2, color=TEAL, zorder=5)
    ax.annotate(r'$n=14850$: $\omega=6$, $\chi\geq 8$ (Lean)',
                xy=(N_STAR, 8), xytext=(14, 0.7), fontsize=8,
                color=TEAL, arrowprops=dict(arrowstyle='-', color=TEAL,
                                            lw=0.7))
    ax.text(4700, 2.6, r'$\chi>\omega+1$' + '\n(SAT)', fontsize=8,
            color=AMBER, ha='left')
    ax.set_xscale('log')
    ax.set_xlim(1, PLOT_XMAX)
    ax.set_ylim(0, 15.5)
    ax.set_yticks([0, 2, 4, 6, 8, 10, 12, 14])
    ax.set_xlabel(r'$n$ (log scale)', labelpad=1)
    ax.set_ylabel('colors / clique size', labelpad=2)
    ax.legend(loc='upper left', fontsize=8, frameon=False,
              handlelength=1.6, borderaxespad=0.2)
    ax.set_title(r'(a) $D_n$: clique thresholds and the $\chi$ gap',
                 loc='left', color=NAVY, pad=3)
    for sp in ('top', 'right'):
        ax.spines[sp].set_visible(False)

    # (b) T(6)
    bx = fig.add_axes([0.58, 0.02, 0.41, 0.85])
    g = window_graph(6)
    comp = max(nx.connected_components(g), key=len)
    sub = g.subgraph(comp)
    cyc = nx.cycle_basis(sub)
    odd = min((c for c in cyc if len(c) % 2), key=len)
    col = nx.coloring.greedy_color(sub, strategy='DSATUR')
    pos = nx.kamada_kawai_layout(sub)
    palette = [NAVY, TEAL, AMBER]
    cyc_edges = {frozenset((odd[i], odd[(i + 1) % len(odd)]))
                 for i in range(len(odd))}
    plain = [e for e in sub.edges if frozenset(e) not in cyc_edges]
    nx.draw_networkx_edges(sub, pos, edgelist=plain, ax=bx, edge_color=GRAY,
                           width=0.7)
    nx.draw_networkx_edges(sub, pos, edgelist=[tuple(e) for e in cyc_edges],
                           ax=bx, edge_color=AMBER, width=2.0)
    nx.draw_networkx_nodes(sub, pos, ax=bx, node_size=200,
                           node_color=[palette[col[v]] for v in sub],
                           edgecolors='white', linewidths=0.6)
    nx.draw_networkx_labels(sub, pos, ax=bx, font_size=7,
                            font_color='white')
    bx.set_title(r'(b) $T(6)$: largest component, 3 colors',
                 loc='left', color=NAVY, pad=3)
    rest = len(g) - len(comp)
    bx.text(0.0, 0.97,
            r'$\omega=2$ (triangle-free)' + '\n' + 'amber: odd 5-cycle'
            + '\n' + f'{rest} vertices elsewhere',
            transform=bx.transAxes, ha='left', va='top', fontsize=8,
            color=INK)
    bx.axis('off')
    fig.savefig(HERE / 'hero_divisibility_graphs.png', dpi=300)
    plt.close(fig)


def box(ax, x, y, w, h, text, fc, ec, tc=INK, fs=7.6, bold=False):
    ax.add_patch(FancyBboxPatch((x, y), w, h,
                                boxstyle='round,pad=0.02,rounding_size=0.08',
                                fc=fc, ec=ec, lw=0.9))
    ax.text(x + w / 2, y + h / 2, text, ha='center', va='center',
            fontsize=fs, color=tc, weight='bold' if bold else 'normal')


def arrow(ax, a, b, color=GRAY):
    ax.add_patch(FancyArrowPatch(a, b, arrowstyle='-|>', mutation_scale=7,
                                 color=color, lw=0.9))


def architecture() -> None:
    fig = plt.figure(figsize=(6.8, 2.35), dpi=300)
    h = h_graph()
    degs = [d for _, d in h.degree()]

    # (a-left) degree histogram of H
    ax = fig.add_axes([0.055, 0.19, 0.15, 0.62])
    bins = range(min(degs), max(degs) + 2, 3)
    ax.hist(degs, bins=bins, color=TEAL, edgecolor='white', lw=0.5)
    ax.set_xlabel('degree in $H$', labelpad=1)
    ax.set_ylabel('vertices', labelpad=1)
    ax.set_title('(a) $H$: %d vertices' % h.number_of_nodes(),
                 loc='left', color=NAVY, pad=4)
    ax.text(0.98, 0.97, '%d edges' % h.number_of_edges(),
            transform=ax.transAxes, ha='right', va='top', fontsize=8,
            color=GRAY)
    for sp in ('top', 'right'):
        ax.spines[sp].set_visible(False)

    # (a-right) two-branch proof
    fx = fig.add_axes([0.215, 0.0, 0.42, 0.86])
    fx.set_xlim(0, 10)
    fx.set_ylim(0, 6)
    fx.axis('off')
    box(fx, 0.05, 3.3, 4.75, 2.55,
        'Theorem 2: ' + r'$\omega\leq 6$' + '\n' + r'$m_i=v/(v-u_i)$'
        + '\n' + r'$m_1\leq 2475$, five blocks', '#EEF3F8', NAVY, fs=8)
    box(fx, 5.2, 3.3, 4.75, 2.55,
        'Theorem 3: ' + r'$\chi\geq 8$' + '\n' + 'clique colored 0..5'
        + '\n' + 'replayed search tape', '#EAF4F5', TEAL, fs=8)
    box(fx, 0.05, 0.2, 4.75, 2.1,
        'Lemma 1: 6-clique' + '\n' + r'$\{10080,\dots,10800\}$',
        '#F7F8FA', GRAY, fs=8)
    box(fx, 5.2, 0.2, 4.75, 2.1,
        'Theorem 4 at' + '\n' + r'$n=14850$, $k=6$', '#FBF3E8', AMBER, fs=8)
    arrow(fx, (7.55, 3.3), (7.55, 2.35), AMBER)
    arrow(fx, (3.6, 3.3), (5.6, 2.35), AMBER)

    # (b) shift homomorphism
    bx = fig.add_axes([0.655, 0.02, 0.335, 0.84])
    bx.set_xlim(0, 10)
    bx.set_ylim(0, 6)
    bx.axis('off')
    bx.set_title(r'(b) $T(M)$: shift-graph homomorphism',
                 loc='left', color=NAVY, pad=4)
    px = {'z': 1.2, 'x': 4.4, 'y': 7.6}
    for k, xv in px.items():
        bx.plot([xv], [4.5], 'o', ms=5, color=NAVY)
        bx.text(xv, 3.85, f'$s_{k}$', ha='center', fontsize=8, color=NAVY)
    bx.plot([0.4, 9.2], [4.5, 4.5], color=GRAY, lw=0.6)
    for (a, b), c, lab in ((('z', 'x'), TEAL, r'$v(z,x)$'),
                           (('x', 'y'), AMBER, r'$v(x,y)$')):
        bx.add_patch(FancyArrowPatch((px[a], 4.65), (px[b], 4.65),
                                     connectionstyle='arc3,rad=-0.45',
                                     arrowstyle='-', color=c, lw=1.3))
        bx.text((px[a] + px[b]) / 2, 5.6, lab, ha='center', fontsize=8,
                color=c)
    box(bx, 0.05, 1.55, 9.9, 2.0,
        r'$z<x<y$: $v(x,y)<v(z,x)$,' + '\n' + r'$v(x,y)\mid v(z,x)+1$,'
        + '\n' + r'all $v(x,y)\in[M,M^2)$', '#F7F8FA', GRAY, fs=8)
    box(bx, 0.05, 0.05, 9.9, 1.3,
        r'injective $y\mapsto\{c(v(x,y))\}$' + '\n' + r'$\Rightarrow N\leq 2^k$',
        '#FBF3E8', AMBER, fs=8)
    fig.savefig(HERE / 'discovery_architecture.png', dpi=300,
                bbox_inches='tight', pad_inches=0.05)
    plt.close(fig)


def main() -> None:
    hero()
    architecture()


if __name__ == '__main__':
    main()
