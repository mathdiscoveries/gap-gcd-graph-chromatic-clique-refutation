# Disproof of `χ(D_n) ≤ ω(D_n) + 1` and Two-Adic Upper Bound for Gap-GCD Graphs `D_n` (`GapGcdGraph`)

Pure-kernel Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization refuting the Vizing-type
chromatic-clique bound $\chi(D_n) \le \omega(D_n) + 1$ for the Gap-GCD graph $D_n$ at $n = 14850$
and proving the elementary two-adic valuation coloring bound $\chi(D_n) \le \lfloor \log_2 n \rfloor + 1$.

> **Disclosure:** Generated and checked by AI systems. The package lists the models used in the workflow. It does not identify the model and version responsible for the original discovery or include raw prompt transcripts. No human mathematician has yet refereed the proof.

## Results (5 of 5 Compared Declarations)

For every integer $n \ge 1$, define the finite simple graph $D_n$ on $\{1, 2, \dots, n\}$
(`PosVert n := {u : ℕ // 1 ≤ u ∧ u ≤ n}`), where distinct vertices $u, v$ are adjacent if and only
if $\gcd(u, v) = |u - v|$.

1. **`GapGcdGraph.clique6_14850` (supporting witness lemma):** $D_{14850}$ contains a $6$-clique
   ($\omega(D_{14850}) \ge 6$), witnessed in `GapGcdGraph/Basic.lean` by
   $\{10080, 10368, 10560, 10584, 10752, 10800\}$.
2. **`GapGcdGraph.cliqueFree7_14850`:** $D_{14850}$ is $7$-clique-free ($\omega(D_{14850}) \le 6$,
   hence $\omega(D_{14850}) = 6$), certified via reciprocal-quotient reduction across
   $m_1 \in \{2, \dots, 2475\}$ in 5 `decide +kernel` chunks.
3. **`GapGcdGraph.not_colorable_14850`:** $D_{14850}$ admits no proper $7$-coloring
   ($\chi(D_{14850}) \ge 8$), certified via a 66-vertex $11$-smooth induced subgraph
   $H \subseteq D_{14850}$ ($\min H = 9240$, $\max H = 14850$) and a 6,470-operation bitmask DSATUR
   refutation tape ($515$ branches, checked via `decide +kernel`).
4. **`GapGcdGraph.not_gapGcdGraph_chromatic_le_clique_succ`:** Disproves the universal bound
   $\forall n \ge 1,\, \forall k \in \mathbb{N},\, \mathrm{CliqueFree}_{k+1}(D_n) \to \mathrm{Colorable}_{k+1}(D_n)$,
   instantiated at $n = 14850$, $k = 6$.
5. **`GapGcdGraph.gapGcdGraph_colorable_log_add_one`:** For every $n \ge 1$,
   $D_n$ admits a proper $(\lfloor \log_2 n \rfloor + 1)$-coloring via the $2$-adic valuation map
   $u \mapsto \nu_2(u)$ (giving in particular $\chi(D_{14850}) \le 14$, proved in
   `GapGcdGraph.gapGcdGraph_colorable_14_14850`).

All 5 compared declarations are proved with `0 sorry` outside `Challenge.lean`, `0 native_decide`,
and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only. Together,
`not_colorable_14850` and `gapGcdGraph_colorable_log_add_one` certify **$\chi(D_{14850}) \in [8, 14]$**
inside the pure Lean 4 kernel.

**Counterexample minimality:** Our Lean 4 proof certifies failure at `n = 14850`; `14850` is
**not** claimed to be the least counterexample, and the least counterexample is unknown.
Separately, outside Lean (summarized in the companion preprint and archive at
`https://mathdiscoveries.org/results/gap-gcd-graph-chromatic-clique-refutation`; external solver
logs are not shipped in this standalone Lean package), the SAT solvers CaDiCaL and Kissat both
returned `UNSAT` (not DRAT-checked) for 7-coloring a 116-vertex, 1,029-edge induced core inside
`[2700, 4500]` while `omega(D_4500) = 6`; conditional on those unformalized SAT results and the
unformalized size-7 clique threshold `15120`, the bound already fails at `n = 4500` and hence for
every `n` in `[4500, 15119]`. See `GapGcdGraph/BARRIERS.md` for all unformalized contextual remarks
and open questions.

## Prior Work and Credit

- **Cliques of $D_n$ (special sets in the sense of Heath-Brown & OEIS A213918 / A221279):** Sets of positive
  integers with $|s_i - s_j| = \gcd(s_i, s_j)$ are recorded in **OEIS [A221279](https://oeis.org/A221279)**
  (entry read in full) as **"special sets (in the sense of Heath-Brown)"**. Their original source is
  D. R. Heath-Brown, *The divisor function at consecutive integers*, *Mathematika* **31** (1984),
  141–149, doi:`10.1112/S0025579300010743` (original unread, statement via Hildebrand §2, Lemma 1).
  Their existence for every finite size is stated as Heath-Brown's Key Lemma in A. Hildebrand,
  *The divisor function at consecutive integers*, *Pacific J. Math.* **129** (1987), 307–319,
  doi:`10.2140/pjm.1987.129.307` (open-access PDF read directly; Section 2, Lemma 1, p. 309); an
  elementary construction also appears in
  [Math.SE 2099305](https://math.stackexchange.com/questions/2099305) (accepted answer read in full).
  The clique thresholds $1, 2, 4, 12, 48, 240, 15120$ for sizes $1$ through $7$ are the largest elements
  of the 2013 example sets in **OEIS [A213918](https://oeis.org/A213918)** (entry read in full; A213918
  minimizes the smallest element, giving upper bounds on the largest element, and exhaustive search
  confirms no smaller maximum exists). They are credited prior data, not a contribution of this work.
- **Sibling arithmetic graph coloring:** On the sibling gcd-defined graph $B_n$
  ($a \sim b \iff a \neq b \text{ and } \max(a,b)/\gcd(a,b) \le n$), see B. Bosek, M. Dębski,
  J. Grytczuk, J. Sokół, M. Śleszyńska-Nowak, and W. Żelazny, *Graph coloring and Graham's greatest
  common divisor problem*, *Discrete Math.* **341** (2018), 781–785,
  doi:`10.1016/j.disc.2017.11.006` (original unread; its conjecture $\chi(B_n) = n$ for every
  $n \ge 1$ is cited via the introduction of the Wang and Wang paper below); J. Grytczuk,
  *From the 1-2-3 conjecture to the Riemann hypothesis*, *European J. Combin.* **91** (2021), 103213,
  doi:`10.1016/j.ejc.2020.103213` (author's open-access preprint
  [arXiv:2003.02887](https://arxiv.org/abs/2003.02887) read in full, §3.3; published-edition
  correspondence not checked); A. E. Caicedo, T. A. C. Chartier, and P. P. Pach, *Coloring the
  n-Smooth Numbers with n Colors*, *Electron. J. Combin.* **28**(1) (2021), #P1.34,
  doi:`10.37236/8492` (published open-access PDF read in full, §1.3); and L. Wang and R. Wang,
  *Obstructions to coloring arithmetic graphs*, [arXiv:2609.15081](https://arxiv.org/abs/2609.15081)
  (2026; full text read in full, Theorems 1.1 and 4.1), which refutes $\chi(B_n) = n$ via
  $\chi(B_{205}) = 206$.
- **Companion manuscript shift-graph and Hasse-diagram background:** The companion preprint archived at
  `https://mathdiscoveries.org/results/gap-gcd-graph-chromatic-clique-refutation` pairs $D_n$ with a
  separate shifted-divisibility window graph family formalized in its own standalone Lean 4 package,
  and additionally cites P. Erdős and A. Hajnal, *On chromatic number of graphs and set-systems*,
  *Acta Math. Acad. Sci. Hungar.* **17** (1966), 61–99, doi:`10.1007/BF02020444` (open-access PDF
  from the Rényi Institute Erdős archive read in full, §§1–13); P. Erdős and A. Hajnal, *On
  chromatic number of infinite graphs*, in *Theory of Graphs* (Proc. Colloq., Tihany, 1966),
  Academic Press, 1968, pp. 83–98, Zbl 0164.24803 (open-access PDF from the Rényi Institute Erdős
  archive read in full, §§1–4); G. Simonyi and G. Tardos, *On directed local chromatic number,
  shift graphs, and Borsuk-like graphs*, *J. Graph Theory* **66** (2011), 65–82,
  doi:`10.1002/jgt.20494` (author's open-access preprint
  [arXiv:0906.2897](https://arxiv.org/abs/0906.2897) read in full, §3; published-edition
  correspondence not checked); and A. Suk and I. Tomon, *Hasse diagrams with large chromatic number*,
  *Bull. London Math. Soc.* **53** (2021), 747–758,
  [arXiv:2001.09901](https://arxiv.org/abs/2001.09901) (author's open-access preprint read in full,
  §§1–4; published-edition correspondence not checked).

## Package Layout

- `Challenge.lean`: sole standalone statement-first specification declaring `PosVert`,
  `gapGcdGraph`, and all 5 compared declarations (holds 5 intentional `sorry` specification
  placeholders per the Palomar Comparator interface).
- `Solution.lean`: re-exports all 5 proved theorems from `GapGcdGraph` matching `Challenge.lean`
  and `comparator.json`.
- `comparator.json`: Comparator manifest listing all 5 theorems and standard permitted axioms.
- `GapGcdGraph.lean`: library root importing `GapGcdGraph.Defs` and `GapGcdGraph.Basic`.
- `GapGcdGraph/Defs.lean`: `PosVert` and `gapGcdGraph`.
- `GapGcdGraph/Basic.lean`: self-contained pure-kernel proofs of all 5 compared theorems plus
  `gapGcdGraph_colorable_14_14850`.
- `GapGcdGraph/Sanity.lean`: hypothesis-satisfiability witness for
  `gapGcdGraph_colorable_log_add_one` plus affirmative and negative adjacency/coloring tests on
  $D_2$ and $D_4$.
- `GapGcdGraph/Verify.lean`: `#print axioms` audit over the 6 explicitly listed public theorems in
  `GapGcdGraph` (the 5 sanity theorems in `GapGcdGraph/Sanity.lean` are not separately queried).
- `GapGcdGraph/receipt.json`: recorded receipt from the completed Lean 4 kernel build, axiom audit,
  and `Challenge`/`Solution` specification audit.
- `GapGcdGraph/BARRIERS.md`: explicit record of unformalized contextual remarks and open questions.
- `GapGcdGraph/fidelity.json`: statement-fidelity mapping against the archived informal claims (`https://mathdiscoveries.org/results/gap-gcd-graph-chromatic-clique-refutation`).
- `formalization.yaml`: package metadata (`v0.4`).

## Verification & Building

- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` only; `0 sorry` outside `Challenge.lean`,
  `0 native_decide`, `autoImplicit = false`, `relaxedAutoImplicit = false`.
- **Archive:** `https://mathdiscoveries.org/results/gap-gcd-graph-chromatic-clique-refutation`

```bash
lake exe cache get
lake build GapGcdGraph Challenge Solution GapGcdGraph.Sanity
lake env lean GapGcdGraph/Verify.lean
```

## Prior Work and Antecedents

- Rob Burns, "Extremely symmetric primes" ([arXiv:2005.02922](https://arxiv.org/abs/2005.02922)).
- D. R. Heath-Brown, "Consecutive Almost-Primes" ([doi:10.18311/jims/1987/21975](https://doi.org/10.18311/jims/1987/21975)).
- D. R. Heath-Brown, "A Note on the Paper ‘Consecutive Almost-Primes'" ([doi:10.18311/jims/1999/21998](https://doi.org/10.18311/jims/1999/21998)).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
