module

-- Ported to the Lean 4.35 module system.
public import Audit.Statement
public import Answer

@[expose] public section

/-- The submitted theorem answers the Formal Conjectures question in the negative. -/
example : ¬ Audit.erdos_212 := StatementReview.solve212

/-- …and the plainly worded question as well. -/
theorem Audit.not_erdos_212_plain : ¬ Audit.erdos_212_plain := by
  rintro ⟨u, hu, h⟩
  refine JSP196.erdos_212_neg ⟨u, hu, fun a ha b hb hab => ?_⟩
  obtain ⟨q, hq⟩ := h a ha b hb hab
  exact ⟨q, by rw [hq, Complex.dist_eq]⟩

#print axioms Audit.not_erdos_212_plain
