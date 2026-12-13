/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GapGcdGraph

/-!
# Axiom Verification (`GapGcdGraph.Verify`)

Audits every public theorem in `GapGcdGraph` via `#print axioms`.
-/

#print axioms GapGcdGraph.clique6_14850
#print axioms GapGcdGraph.cliqueFree7_14850
#print axioms GapGcdGraph.not_colorable_14850
#print axioms GapGcdGraph.not_gapGcdGraph_chromatic_le_clique_succ
