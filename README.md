# Erdős problem 212 in Lean 4 (JSP-000196)

**Theorem.** There is no dense subset of the plane all of whose pairwise distances are rational.

```lean
theorem JSP196.erdos_212_neg :
    ¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast
```

This is the negation, word for word, of `Erdos212.erdos_212` in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/212.lean`), i.e. a negative answer to
[Erdős problem 212](https://www.erdosproblems.com/212) (the Erdős–Ulam problem), listed as
JSP-000196 in the Justin Sun Prize problem bank.

## What this is, and what it rests on

The proof is **complete relative to OpenAI's Lean library**: it imports the theorem
`OAI.NumberTheory.Vojta.strong_bombieri_lang` (strong Bombieri–Lang over finitely generated
fields of characteristic zero) from [openai/math](https://github.com/openai/math) at commit
`0a7d702ba75db81ba09de7600adeefcd637588c1` and does not re-prove it. Everything between that
theorem and the statement above is proved here, with no `sorry` and no axioms beyond
`propext`, `Classical.choice`, `Quot.sound`.

The mathematics is described in [`PROOF.md`](PROOF.md). Credit for the mathematical solution:

- OpenAI, *Vojta's conjecture and strong Bombieri–Lang* (11 December 2026), Theorem C(i);
- T. Tao (2014) and J. Shaffaf (2018) for the implication from Bombieri–Lang;
- Peilin Liu, *Planar distances in finitely generated fields* (12–13 December 2026,
  [TheJustinSunPrize/awards#5769](https://github.com/TheJustinSunPrize/awards/pull/5769)),
  a complete mathematical solution from OpenAI's theorem, whose reduction (six anchors, the double
  cover u² = f(z)g(w) of P¹×P¹) we follow.

Our contribution is the Lean formalization, and a different verification that the surface is of
general type (an abstract resolution plus the logarithmic ramification formula, instead of an
explicit blow-up of the 36 nodes); see Section 3 of `PROOF.md`.

**Authorship and tools.** The Lean development was written with Claude (Anthropic's AI model,
through Claude Code), working under the direction of the repository owner, on 13 December 2026.
The checks listed below were run locally on the same day.

The abc theorem of the OpenAI library is not used: the statement
`OAI.NumberTheory.ABC.Conjecture` is not among the constants the final theorem depends on.
(OpenAI's own proof of `strong_bombieri_lang` does use about 1,800 auxiliary declarations stored
under the `OAI.NumberTheory.ABC` directory.)

## Reproduce

Requirements: [elan](https://github.com/leanprover/elan), Python 3, git. The toolchain is
`leanprover/lean4:v4.34.1` (`lean-toolchain`); mathlib is pinned to
`d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml`, `lake-manifest.json`), the mathlib
revision used by openai/math at the pinned commit.

```sh
python3 scripts/fetch_openai.py   # 1,270 modules of openai/math at the pinned commit -> oai_lean/
lake exe cache get                # mathlib build cache
lake build                        # OpenAI modules (about 5 minutes on 12 cores), then this proof (about 1 minute)
```

`lake build` ends with

```
info: JSP196/Main.lean:23:0: 'JSP196.erdos_212_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit/Bridge.lean:14:0: 'Audit.not_erdos_212_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Further checks:

```sh
lake env lean Audit/Dependencies.lean   # walks every constant the theorem depends on
ulimit -n 10240
for m in JSP196.Elementary JSP196.Base JSP196.LeafImmersion JSP196.Surface JSP196.LeafP1SNC \
    JSP196.LeafP1Big JSP196.Boundary JSP196.LeafDominant JSP196.LeafChart JSP196.Affine \
    JSP196.LeafEtale JSP196.Branch JSP196.LeafBranch JSP196.Chain JSP196.Main \
    Audit.Statement Audit.Bridge; do
  lake env leanchecker $m && echo "$m ok"   # kernel replay, one module at a time
done
```

## Files

| File | Content |
| --- | --- |
| `JSP196/Elementary.lean` | mathlib only: if the K-points of u² = f(z)g(w) lie on a nonzero G(z, w) (`InterfaceI`), then the theorem holds |
| `JSP196/Base.lean` | algebra of u² = f(z)g(w); the schemes `Aff`, `Q = P¹×P¹`, `Surf`; projectivity |
| `JSP196/LeafImmersion.lean` | (z, w, u) embeds the affine surface in P¹×P¹×P¹ |
| `JSP196/Surface.lean` | integrality and geometric integrality, K-points, elimination of u |
| `JSP196/LeafP1SNC.lean` | zeros of a separable polynomial form a simple normal crossings divisor on P¹ |
| `JSP196/LeafP1Big.lean` | 2(K + D) − D is big on P¹ when deg D ≥ 5 |
| `JSP196/Boundary.lean` | normal crossings and bigness on Q (external product) |
| `JSP196/LeafDominant.lean`, `LeafChart.lean`, `Affine.lean`, `LeafEtale.lean` | the projection to Q: dominant, no extra points over the good locus, affine there, étale there |
| `JSP196/Branch.lean` | base change to the algebraic closure; the abstract bigness lemma; branch condition from stalkwise squares |
| `JSP196/LeafBranch.lean` | the equation of the boundary pulls back to a unit times a square |
| `JSP196/Chain.lean` | general type (`Pair π ∅`), then `interfaceI_of_bombieriLang` |
| `JSP196/Main.lean` | `JSP196.erdos_212_neg` |
| `Audit/Statement.lean`, `Audit/Bridge.lean` | the target statement written independently (mathlib only), and its proof from the theorem |
| `Audit/Dependencies.lean` | dependency walk: axioms reached, `sorryAx` and the abc statement not reached |

## Checks run, and not run

Run locally (Apple silicon, 12 cores) before publication:

- clean build from a fresh checkout layout, with the output shown above;
- the dependency walk (155,709 constants; axioms reached: `Quot.sound`, `Classical.choice`,
  `propext`; `sorryAx` not reached; `OAI.NumberTheory.ABC.Conjecture` not reached);
- a text scan of all 1,270 fetched OpenAI source files for `sorry`, `axiom`, `native_decide`,
  `implemented_by`, `extern`, `unsafe`, `debug.*` outside comments: none found;
- kernel replay (`leanchecker`) of the 17 modules of this repository, one module per invocation,
  with `ulimit -n 10240` (a single invocation on all modules ran out of file handles): all exit 0.

Not run: kernel replay of mathlib and of the OpenAI modules from scratch (`leanchecker --fresh`);
OpenAI's Comparator tool; the prize organisers' `lean-verify` workflow. The mathematical
correctness of OpenAI's theorem is taken from their Lean proof as it compiles; it has not been
independently reviewed here.

## Licence

Apache-2.0; see `LICENSE` and `NOTICE` (the latter lists the lemmas adapted from openai/math).
