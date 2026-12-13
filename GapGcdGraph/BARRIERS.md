# Claims Outside the Pure Lean 4 Kernel (`GapGcdGraph`)

All four theorems specified in `Challenge.lean` (`4 of 4` compared declarations in
`Challenge.lean` / `Solution.lean` / `comparator.json`; not yet submitted to the Palomar Registry)
are proved unconditionally in `Solution.lean` and the `GapGcdGraph/` library in pure-kernel Lean 4
(`v4.35.0`, Mathlib `v4.35.0`) using `decide +kernel`, with zero `sorry` outside `Challenge.lean`'s
four specification placeholders, zero `native_decide`, zero external hypotheses, and standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) only:

1. `GapGcdGraph.clique6_14850`: `D_14850` contains a `6`-clique (`ω(D_14850) ≥ 6`), witnessed in
   `GapGcdGraph/Basic.lean` by `{10080, 10368, 10560, 10584, 10752, 10800}`.
2. `GapGcdGraph.cliqueFree7_14850`: `D_14850` is `7`-clique-free (`ω(D_14850) ≤ 6`, so together
   with `clique6_14850`, `ω(D_14850) = 6`), certified via reciprocal-quotient reduction across
   `m_1 ∈ {2..2475}` in 5 `decide +kernel` chunks.
3. `GapGcdGraph.not_colorable_14850`: `D_14850` admits no proper `7`-coloring (`χ(D_14850) ≥ 8`),
   certified via a 66-vertex `11`-smooth induced subgraph `H ⊆ D_14850` (`min = 9240`,
   `max = 14850`) and a 6,470-operation bitmask DSATUR refutation tape (`515` branches, checked by
   `decide +kernel`).
4. `GapGcdGraph.not_gapGcdGraph_chromatic_le_clique_succ`: exact negation of the universal bound
   `∀ n k, 1 ≤ n → (gapGcdGraph n).CliqueFree (k + 1) → Nonempty ((gapGcdGraph n).Coloring (Fin (k + 1)))`.

## Scope & Unformalized External Context (Not Main Claims)

There are **zero** unformalized main theorems and **zero** atomic external hypotheses in
`Challenge.lean`. The following contextual remarks are explicitly outside the Lean 4 formalization:

1. **`2`-adic valuation coloring observation (`χ(D_n) ≤ ⌊log_2 n⌋ + 1`, so `χ(D_14850) ∈ [8, 14]`):**
   - An unformalized `2`-adic valuation coloring observation: coloring each vertex `v ∈ {1, ..., n}`
     by its `2`-adic valuation `v_2(v)` is an elementary proper coloring (if `v_2(u) = v_2(v) = r`
     with `u ≠ v`, writing `u = 2^r a`, `v = 2^r b` with `a, b` odd gives `2^(r + 1) ∣ |u - v|`,
     contradicting `gcd(u, v) = |u - v|`). Together with `not_colorable_14850`, this gives
     `χ(D_14850) ∈ [8, 14]`. Left unformalized in this initial 4-theorem deposit (directly
     formalizable in Lean if included in a later update).
2. **Clique thresholds and prior-work credit (`1, 2, 4, 12, 48, 240, 15120`):**
   - Cliques of `D_n` are recorded in **OEIS A221279** (entry read in full) as **"special sets (in the
     sense of Heath-Brown)"**, and their existence in every finite size is stated as Heath-Brown's Key
     Lemma in A. Hildebrand, *The divisor function at consecutive integers*, *Pacific J. Math.* 129,
     1987, 307–319, doi:`10.2140/pjm.1987.129.307` (open-access PDF read directly; Section 2, Lemma 1,
     p. 309; see also Math.SE 2099305, accepted answer read in full). The thresholds
     `1, 2, 4, 12, 48, 240, 15120` are the largest elements of the 2013 example sets in **OEIS A213918**
     (entry read in full; A213918 minimizes the smallest element, giving upper bounds on the largest
     element, and exhaustive search confirms no smaller maximum exists). They are credited prior data,
     not a contribution of this package, and are not formalized in Lean (aside from `ω(D_14850) = 6` at
     `n = 14850`).
3. **Minimality (`n = 4500` unformalized SAT context vs. `n = 14850` Lean certificate) and asymptotic growth:**
   - This Lean 4 package certifies failure of the universal bound at `n = 14850`. Separately,
     outside Lean (summarized in the companion preprint and archive at
     `https://mathdiscoveries.org/results/gap-gcd-graph-chromatic-clique-refutation`; external
     solver inputs and logs are not shipped in this standalone Lean package), the SAT solvers
     CaDiCaL and Kissat both returned `UNSAT` (not DRAT-checked) for 7-coloring a 116-vertex,
     1,029-edge induced core in `[2700, 4500]` while `omega(D_4500) = 6`; conditional on those
     unformalized SAT results, monotonicity implies failure for every `n` in `[4500, 15119]` (an
     optional Lean certificate at `n = 4500` is deferred in this deposit). The value `n = 14850` is
     **not** claimed to be the least counterexample — the least counterexample is unknown.
     Determining the exact least counterexample, the exact value of `χ(D_14850)` in `[8, 14]`, the
     growth rate of `χ(D_n)`, and whether `χ(D_n) - ω(D_n)` is unbounded all remain open.
