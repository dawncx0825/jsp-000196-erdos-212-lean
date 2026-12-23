module

-- Ported to the Lean 4.35 module system.
public import Answer
import Lean.Util.CollectAxioms

@[expose] public section
open Lean Elab Command

#check @JSP196.erdos_212_neg

-- Lean records axioms across module boundaries even when opaque proofs are hidden.
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for n in [`JSP196.erdos_212_neg_of_interfaceI, `JSP196.interfaceI_of_bombieriLang,
            `OAI.NumberTheory.Vojta.strong_bombieri_lang, `JSP196.interfaceI,
            `JSP196.erdos_212_neg, `StatementReview.solve212] do
    let axs ← Lean.collectAxioms n
    logInfo m!"{n}: axioms = {axs}"
    unless axs.all (allowed.contains ·) && allowed.all (axs.contains ·) do
      throwError "Unexpected axiom set in {n}: {axs}"
