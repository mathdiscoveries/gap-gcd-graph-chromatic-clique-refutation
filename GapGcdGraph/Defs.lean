module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Definitions for the Gap-GCD Graph `D_n`

Defines the vertex type `PosVert n` (`{1, 2, ..., n}`) and the Gap-GCD graph
`gapGcdGraph n`, where distinct vertices `u, v` are adjacent if and only if
`Nat.gcd u v = Int.natAbs ((u : ℤ) - (v : ℤ))`.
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

end GapGcdGraph
