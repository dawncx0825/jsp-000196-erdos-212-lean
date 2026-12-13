import JSP196.Main
open Lean Elab Command

/-- All constants reachable from `root` (through types and values). -/
partial def reach (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      let mut used := ci.type.getUsedConstantsAsSet
      if let some v := ci.value? (allowOpaque := true) then
        used := used.union v.getUsedConstantsAsSet
      for m in used do
        if !seen.contains m then todo := todo.push m
  return seen

run_cmd do
  let env ← getEnv
  let s := reach env `JSP196.erdos_212_neg
  let all := s.toList
  logInfo m!"total constants reached: {all.length}"
  let abc := all.filter fun n => (`OAI.NumberTheory.ABC).isPrefixOf n
  logInfo m!"constants under OAI.NumberTheory.ABC: {abc.length}"
  for n in [`OAI.NumberTheory.ABC.abc, `OAI.NumberTheory.ABC.Conjecture, `OAI.NumberTheory.ABC.radical,
            `OAI.NumberTheory.ABC.Effective.explicit_abc_bound, `OAI.NumberTheory.Vojta.strong_bombieri_lang,
            `OAI.NumberTheory.Vojta.geometric_and_arithmetic_setup, `OAI.NumberTheory.Vojta.Geometry.canonicalSpec,
            `sorryAx] do
    logInfo m!"{n}: in env = {(env.find? n).isSome}, reached = {s.contains n}"
  let ours := all.filter fun n => (`JSP196).isPrefixOf n
  logInfo m!"JSP196 constants reached: {ours.length}"
  let axs := all.filter fun n => match env.find? n with | some (.axiomInfo _) => true | _ => false
  logInfo m!"axioms reached: {axs}"
  -- names of reached ABC constants that are theorems whose name mentions abc/conjecture
  let sus := abc.filter fun n => let s := n.toString.toLower; (s.splitOn "conjecture").length > 1 || (s.splitOn "radical").length > 1
  logInfo m!"reached ABC constants mentioning conjecture/radical: {sus.take 20}"

#check @JSP196.erdos_212_neg
