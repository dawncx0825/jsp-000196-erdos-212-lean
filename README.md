# The Erdős–Ulam problem in Lean 4

No dense subset of the plane has rational distance between every pair of distinct points.
This is a negative answer to [Erdős problem 212](https://www.erdosproblems.com/212)
and to the corresponding [Formal Conjectures question](https://github.com/google-deepmind/formal-conjectures/blob/e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88/FormalConjectures/ErdosProblems/212.lean).

```lean
theorem StatementReview.solve212 :
    ¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast
```

This branch tests the Lean 4.35 port of [the original formalization](https://github.com/dawncx0825/jsp-000196-erdos-212-lean/tree/fb16a5ccc159faad1444191414e7dc13c8e8871a).
The argument, sources and credits are set out in [PROOF.md](PROOF.md).
The branch is for verification. No registry acceptance is claimed.

## Proof

[Elementary](JSP196/Elementary.lean) derives the contradiction from an algebraic
statement called `InterfaceI`. It selects six anchors, constructs a finitely generated field,
and associates points to a double cover of the product of two projective lines.
[Chain](JSP196/Chain.lean) proves the required algebraic statement using OpenAI's
strong Bombieri–Lang theorem. [Main](JSP196/Main.lean) combines these results,
discharging the hypothesis of the elementary theorem.
[Answer](Answer.lean) refers to this final declaration.

OpenAI proved the arithmetic theorem. The implication from Bombieri–Lang is due to
Terence Tao and J. Shaffaf. The six-anchor argument follows
[Peilin Liu's mathematical solution](https://github.com/TheJustinSunPrize/awards/pull/5769).
The Lean development uses an abstract resolution and logarithmic ramification
to verify general type. Xiru An directed the original formalization with Claude Code.
OpenAI Codex assisted with the port. [NOTICE](NOTICE) gives the origins of the
vendored modules and the compatibility changes by Evan Sinclair Smith.

## Verification

The dependency closure includes all 1,270 required modules of
[openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI).
The source manifest records original and ported Git blob identifiers.
The build does not need a second checkout of OpenAI's library.

```sh
python3 scripts/audit.py
lake exe cache get
lake build Question Answer
lake build Audit
lake env lean Audit/Dependencies.lean
```

To compare the recorded upstream blob identifiers against Git, pass an
openai/math checkout containing the pinned commit to `python3 scripts/audit.py`.
The script verifies the module closure and target text. Lean checks the actual proofs.
[Audit/Bridge.lean](Audit/Bridge.lean) also derives a statement using the norm of
the difference and explicit rational witnesses. [Audit/Dependencies.lean](Audit/Dependencies.lean)
checks Lean's exported axiom information for the arithmetic input, the intermediate
results and the final theorem against `propext`, `Classical.choice` and `Quot.sound`.

[Question](Question.lean) contains the independent comparison target and its
expected placeholder. The solution does not import this file. The
[comparison configuration](comparator.json) selects only `StatementReview.solve212`.
