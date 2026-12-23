module

-- Ported to the Lean 4.35 module system.
public import Mathlib

@[expose] public section

/-!
Independent statement of the target, written from the original problem (erdosproblems.com/212:
"Is there a dense subset of ℝ² such that all pairwise distances are rational?") and from
Formal Conjectures `Erdos212.erdos_212`. Imports mathlib only.
-/

/-- The Formal Conjectures statement `Erdos212.erdos_212`, copied verbatim. -/
def Audit.erdos_212 : Prop :=
  ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast

/-- The same question stated in `ℝ × ℝ`-free elementary terms: a dense set of complex numbers
any two distinct members of which are at rational distance. -/
def Audit.erdos_212_plain : Prop :=
  ∃ u : Set ℂ, Dense u ∧ ∀ a ∈ u, ∀ b ∈ u, a ≠ b → ∃ q : ℚ, (q : ℝ) = ‖a - b‖
