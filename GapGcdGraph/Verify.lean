/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GapGcdGraph

/-!
# Axiom Verification (`GapGcdGraph.Verify`)

Audits the 6 explicitly listed public theorems in `GapGcdGraph` via `#print axioms`.
-/

#print axioms GapGcdGraph.clique6_14850
#print axioms GapGcdGraph.cliqueFree7_14850
#print axioms GapGcdGraph.not_colorable_14850
#print axioms GapGcdGraph.not_gapGcdGraph_chromatic_le_clique_succ
#print axioms GapGcdGraph.gapGcdGraph_colorable_log_add_one
#print axioms GapGcdGraph.gapGcdGraph_colorable_14_14850
