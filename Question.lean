/-
Copyright 2025 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0
Adapted from FormalConjectures/ErdosProblems/212.lean by negating the existence claim.
-/
module

public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace StatementReview

/-- No dense subset of the plane has only rational distances between distinct points. -/
theorem solve212 :
    ¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast :=
  by sorry

end StatementReview
