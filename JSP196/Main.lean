module

-- Ported to the Lean 4.35 module system.

public import JSP196.Elementary
public import JSP196.Chain

@[expose] public section

/-!
# Erdős problem 212 (JSP-000196)

No dense subset of the plane has all pairwise distances rational. The statement is the negation
of `Erdos212.erdos_212` of Formal Conjectures, verbatim.
-/

namespace JSP196

theorem interfaceI : InterfaceI := fun K hK f g hf hg hf6 hg6 hfs hgs =>
  interfaceI_of_bombieriLang K hK f g hf hg hf6 hg6 hfs hgs

/-- **Erdős 212, negative answer.** -/
theorem erdos_212_neg :
    ¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast :=
  erdos_212_neg_of_interfaceI interfaceI

end JSP196

#print axioms JSP196.erdos_212_neg
