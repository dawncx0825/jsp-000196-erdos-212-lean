# Erdős problem 212 (JSP-000196): mathematical solution behind the Lean proof

**Statement.** There is no dense subset of the plane all of whose pairwise distances are rational.

Lean: `JSP196.erdos_212_neg` in `Main.lean`,

```lean
theorem erdos_212_neg :
    ¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast
```

the negation, word for word, of `Erdos212.erdos_212` in Formal Conjectures
(`FormalConjectures/ErdosProblems/212.lean`, local copy at commit `1fc9b81b`).

## Sources and credit

- The deep input is OpenAI's theorem *strong Bombieri–Lang over finitely generated fields of
  characteristic zero* (*Vojta's conjecture and strong Bombieri–Lang*, 11 December 2026,
  Theorem C(i)), in its Lean form `OAI.NumberTheory.Vojta.strong_bombieri_lang` from
  `github.com/openai/math` at commit `0a7d702ba75db81ba09de7600adeefcd637588c1`. Our Lean imports that library; nothing in it is
  re-proved here. The result is therefore complete relative to that library.
- That Bombieri–Lang implies a negative answer is due to T. Tao (2014) and J. Shaffaf (2018).
- A complete mathematical solution from OpenAI's theorem was made public by Peilin Liu,
  *Planar distances in finitely generated fields* (12–13 December 2026; submitted to the prize
  repository as PR #5769, without Lean). Sections 1–2 below follow §1 of that note (six anchors,
  the double cover u² = f(z)g(w) of P¹×P¹).
- What is ours: the Lean formalization, and the argument of Section 3. Liu's note verifies general
  type on an explicit smooth model (blow up the 36 nodes, compute K = π*σ*O(1,1)). We do not build
  that model; we use an abstract resolution together with the logarithmic ramification formula.

## 1. From distances to a surface

Let S ⊂ ℝ² = ℂ have all pairwise distances rational and suppose S is dense. Choose six distinct
points A_1, …, A_6 of S, three of them not collinear. Write z = x + iy, w = x − iy, and z_j, w_j
for the anchors; put

  f(t) = ∏ (t − z_j),  g(t) = ∏ (t − w_j),  K = ℚ(i, Re A_j, Im A_j) ⊂ ℂ.

K is finitely generated over ℚ, and f, g ∈ K[t] are monic, separable, of degree 6.
For P = (x, y) ∈ S the squared distances to three non-collinear anchors are rational, which gives
two independent linear equations for x, y over K; so z_P, w_P ∈ K. The rational number
u = ∏_j |P − A_j| satisfies u² = ∏_j (z_P − z_j)(w_P − w_j) = f(z_P) g(w_P).
Hence every point of S gives a K-point of the affine surface

  X° : u² = f(z) g(w).

**Interface.** It suffices to prove: *there is a nonzero G ∈ K[Z, W] with G(z, w) = 0 for every
(z, w, u) ∈ K³ with u² = f(z)g(w).* Indeed P ↦ G(P, P̄) is then a continuous function vanishing on
the dense set S, hence on ℂ; so H(x, y) = G(x + iy, x − iy) vanishes on ℝ², hence H = 0, hence
G = 0, a contradiction. (`Elementary.lean`, mathlib only.)

## 2. The projective surface and Bombieri–Lang

Let X be the closure of X° in P¹×P¹×P¹ under (z, w, u), with π : X → Spec K and
ρ_X : X → Q = P¹×P¹ the projection to (z, w).

- X is projective (closed in a product of projective lines).
- X is geometrically integral: K[Z,W][U]/(U² − f(Z)g(W)) ⊗_K E is a domain for every field
  E ⊇ K, because f(Z)g(W) is not a square in E[Z,W] (f is separable of positive degree).
- X° → X is an open immersion with dense image, and over the finite points of Q with f(z)g(w) ≠ 0
  the closure adds nothing: X° is finite over the affine plane.

Assume X is of general type (Section 3). OpenAI's theorem gives a subset E ⊂ X, closed and not
all of X, such that only finitely many K-points of X lie outside E. A proper closed subset of X
meets X° in the zero set of a nonzero ideal; if h = a + b·u ≠ 0 lies in it (a, b ∈ K[Z, W]), then
its norm a² − b² f g is a nonzero polynomial in (Z, W) vanishing at every solution whose point
lies in E. Multiplying by ∏ (Z − z_i) over the finitely many solutions outside E gives G.
(`Surface.lean`, `Chain.lean`.)

## 3. X is of general type

Work over the algebraic closure k of K; B' ⊂ Q is the union of the twelve lines z = z_j, w = w_j.
In OpenAI's definitions, general type means: on some projective resolution of X_k the canonical
bundle is big, and a line bundle is big when a positive power has a section whose non-vanishing
locus is a non-empty affine open set.

1. **Resolution.** OpenAI's library proves that X_k has a projective birational resolution
   r : V → X_k with V smooth and r⁻¹(ρ_X⁻¹ B') a simple normal crossings divisor D_V, which is an
   isomorphism over the smooth locus of X_k away from ρ_X⁻¹ B'. Put ρ = ρ_X ∘ r : V → Q.
2. **Logarithmic ramification** (the library's `canonicalSpec.discrepancy`, valid for any
   morphism to a smooth variety with normal crossings boundary): there is a regular section of
   (K_V + D_V) − ρ*(K_Q + B'), invertible wherever ρ is étale. ρ is étale over
   {f(z)g(w) ≠ 0}, since there X° is the standard étale cover U² = f g (2U is a unit).
3. **Branch condition.** ρ*O(B') − 2 D_V is effective. At a point y of V the local equation of B'
   pulls back to a unit times a square in the function field: u² = f(z)g(w) at finite points,
   and (u/z³)² = g(w) · f*(1/z) near z = ∞, where f* is the reversed polynomial and f*(0) ≠ 0
   (this uses that deg f is even), symmetrically for w. V is normal, so the square root is a
   regular germ; it vanishes on D_V, whose ideal is radical and principal.
4. **Algebra.** 2 K_V = ρ*( 2(K_Q + B') − B' ) + 2·[(K_V + D_V) − ρ*(K_Q + B')] + [ρ*B' − 2D_V],
   and the last two terms are effective.
5. **Bigness on Q.** M = 2(K_Q + B') − B' is the external product of the bundles
   2(K_{P¹} + D_f) − D_f and 2(K_{P¹} + D_g) − D_g on the two factors. On P¹, for a separable p of
   degree d ≥ 5, the quadratic differential (dt)²/p(t) is a regular section of 2(K + D_p) − D_p,
   invertible on the affine line and vanishing to order d − 4 at infinity; so the bundle is big,
   and so is the external product.
6. **Conclusion.** ρ is dominant and ρ⁻¹{finite points with f g ≠ 0} is affine (it is the étale
   part of X°, and r is an isomorphism over it), so ρ*M is big; adding effective bundles keeps it
   big; hence 2K_V, and so K_V, is big.

(`Boundary.lean`, `Branch.lean`, `Chain.lean`, and the seven `Leaf*.lean` files.)

## What the Lean check covers

`lake build JSP196.Main` prints
`'JSP196.erdos_212_neg' depends on axioms: [propext, Classical.choice, Quot.sound]`.
A walk over all 155,709 constants the theorem depends on finds no other axiom and no `sorryAx`.
The abc statement of the OpenAI library (`OAI.NumberTheory.ABC.Conjecture`) is not among them;
OpenAI's own proof of `strong_bombieri_lang` does use about 1,800 auxiliary declarations stored
under the `OAI.NumberTheory.ABC` directory.
