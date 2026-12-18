module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import GapGcdGraph

/-!
# Sanity Tests for `GapGcdGraph`

The first four compared theorems in `Challenge.lean` are closed (zero outer binders), while
`gapGcdGraph_colorable_log_add_one` quantifies over `n ≥ 1`. This module provides a
hypothesis-satisfiability witness for `gapGcdGraph_colorable_log_add_one` together with
affirmative and negative tests of `PosVert` and `gapGcdGraph`, including the upstream `K_3`
witness `{2, 3, 4}` in `D_4`.
-/

@[expose] public section

namespace GapGcdGraph.Sanity

/-- Hypothesis-satisfiability witness for `gapGcdGraph_colorable_log_add_one`. -/
theorem gapGcdGraph_colorable_log_add_one_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨1, le_refl 1, trivial⟩

/-- Affirmative clique test: `{2, 3, 4}` forms a triangle (`K_3`) in `D_4`. -/
theorem sanity_pos_triangle_D4 :
    let u : PosVert 4 := ⟨2, by omega⟩
    let v : PosVert 4 := ⟨3, by omega⟩
    let w : PosVert 4 := ⟨4, by omega⟩
    (gapGcdGraph 4).Adj u v ∧ (gapGcdGraph 4).Adj u w ∧ (gapGcdGraph 4).Adj v w :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- Negative adjacency test: `1` and `3` are not adjacent in `D_4` (`gcd 1 3 = 1 ≠ 2`). -/
theorem sanity_neg_nonedge_D4 :
    ¬ (gapGcdGraph 4).Adj ⟨1, by omega⟩ ⟨3, by omega⟩ := by
  rintro ⟨_, h⟩
  change Nat.gcd 1 3 = Int.natAbs ((1 : ℤ) - (3 : ℤ)) at h
  exact absurd h (by decide)

/-- Affirmative coloring test: `D_2` on `{1, 2}` admits a proper `2`-coloring. -/
theorem sanity_pos_coloring_D2 :
    Nonempty ((gapGcdGraph 2).Coloring (Fin 2)) := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v.1 = 1 then 0 else 1) ?_⟩
  intro u v huv
  have hu := u.2
  have hv := v.2
  have hne : u.1 ≠ v.1 := fun h => huv.1 (Subtype.ext h)
  by_cases h1 : u.1 = 1 <;> by_cases h2 : v.1 = 1 <;> simp [h1, h2] <;> omega

/-- Negative coloring test: `D_2` admits no `1`-coloring since `1` and `2` are adjacent. -/
theorem sanity_neg_no_1coloring_D2 :
    IsEmpty ((gapGcdGraph 2).Coloring (Fin 1)) := by
  refine ⟨fun c => ?_⟩
  have hadj : (gapGcdGraph 2).Adj ⟨1, by omega⟩ ⟨2, by omega⟩ :=
    ⟨by decide, by decide⟩
  exact c.valid hadj (Subsingleton.elim _ _)

end GapGcdGraph.Sanity
