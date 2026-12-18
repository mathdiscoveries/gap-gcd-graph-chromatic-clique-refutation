/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Log

/-!
# Palomar Challenge: Chromatic-Clique Separation and Two-Adic Upper Bound for Gap-GCD Graphs `D_n`

Standalone statement-first specification declaring `PosVert`, `gapGcdGraph`, and all five
compared theorems refuting `χ(D_n) ≤ ω(D_n) + 1` at `n = 14850` (`ω(D_14850) = 6`,
`χ(D_14850) ≥ 8`) together with the two-adic valuation coloring bound
`χ(D_n) ≤ ⌊log_2 n⌋ + 1`, matched by `Solution.lean` and `comparator.json`.

Cliques of `D_n` correspond to Heath-Brown's "special sets" (Heath-Brown 1984; Hildebrand 1987;
see OEIS A213918 and A221279).
-/

@[expose] public section

namespace GapGcdGraph

/-- Vertex type `{1, 2, ..., n}` for the Gap-GCD graph `D_n`. -/
abbrev PosVert (n : ℕ) := {u : ℕ // 1 ≤ u ∧ u ≤ n}

/-- The Gap-GCD graph `D_n` on `{1, ..., n}`:
distinct vertices `u, v` are adjacent if and only if `Nat.gcd u v = Int.natAbs (u - v)`. -/
def gapGcdGraph (n : ℕ) : SimpleGraph (PosVert n) where
  Adj u v := u ≠ v ∧ Nat.gcd u.1 v.1 = Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ))
  symm := ⟨fun u v ⟨hne, h⟩ =>
    ⟨hne.symm, (Nat.gcd_comm v.1 u.1).trans
      (h.trans ((Int.natAbs_neg ((u.1 : ℤ) - (v.1 : ℤ))).symm.trans
        (congrArg Int.natAbs (neg_sub (u.1 : ℤ) (v.1 : ℤ)))))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Supporting witness lemma: `D_14850` contains a `6`-clique (`ω(D_14850) ≥ 6`). -/
theorem clique6_14850 :
    ∃ s : Finset (PosVert 14850), (gapGcdGraph 14850).IsNClique 6 s := by
  sorry

/-- `D_14850` is `7`-clique-free (`ω(D_14850) ≤ 6`). -/
theorem cliqueFree7_14850 : (gapGcdGraph 14850).CliqueFree 7 := by
  sorry

/-- `D_14850` admits no proper `7`-coloring (`χ(D_14850) ≥ 8`). -/
theorem not_colorable_14850 : ¬ Nonempty ((gapGcdGraph 14850).Coloring (Fin 7)) := by
  sorry

/-- Disproof of the Vizing-type chromatic-clique bound: it is false that for all `n ≥ 1` and
`k : ℕ`, `(gapGcdGraph n).CliqueFree (k + 1)` implies
`Nonempty ((gapGcdGraph n).Coloring (Fin (k + 1)))`. -/
theorem not_gapGcdGraph_chromatic_le_clique_succ :
    ¬ (∀ (n k : ℕ), 1 ≤ n → (gapGcdGraph n).CliqueFree (k + 1) →
        Nonempty ((gapGcdGraph n).Coloring (Fin (k + 1)))) := by
  sorry

/-- Two-adic valuation coloring upper bound: for every `n ≥ 1`, `D_n` admits a proper
`(Nat.log 2 n + 1)`-coloring. -/
theorem gapGcdGraph_colorable_log_add_one (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ((gapGcdGraph n).Coloring (Fin (Nat.log 2 n + 1))) := by
  sorry

end GapGcdGraph
