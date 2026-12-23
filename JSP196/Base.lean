module

-- Ported to the Lean 4.35 module system.

public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import OAI.NumberTheory.Vojta.Main
public import OAI.NumberTheory.Vojta.Comparison.GeneralType
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.AffineChart
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big
public import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
public import OAI.NumberTheory.Vojta.Geometry.Birational.BigPullback
public import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
public import OAI.NumberTheory.Vojta.Geometry.Scheme.GeometricIntegrality
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
public import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension

@[expose] public section

/-!
# JSP-000196 (Erdős 212): the geometric half

Target of this development (the interface `JSP196.InterfaceI` of `Elementary.lean`): `JSP196.interfaceI_of_bombieriLang`.
For a field `K` of characteristic zero, finitely generated over `ℚ`, and monic separable sextics
`f`, `g`, there is a nonzero `G ∈ K[Z, W]` vanishing at `(z, w)` for every `K`-solution of
`u ^ 2 = f(z) g(w)`. It is deduced from `OAI.NumberTheory.Vojta.strong_bombieri_lang` (part (i),
`D = ∅`, `K' = K`) and `OAI.NumberTheory.Vojta.geometric_and_arithmetic_setup`.

The abc statement of the OAI library (`OAI.NumberTheory.ABC.Conjecture`) is not used: it is not
among the constants on which `interfaceI_of_bombieriLang` depends, and no declaration of this file
refers to any module under `OAI.NumberTheory.ABC`. (OpenAI's own proof of `strong_bombieri_lang`
does use auxiliary modules stored in that directory; see `README.md`.)

## Objects

* `SurfRing f g = k[Z, W][U] / (U ^ 2 - f(Z) g(W))`, as `AdjoinRoot` over `MvPolynomial (Fin 2) k`;
  `Aff f g = Spec (SurfRing f g)` is the affine surface.
* `Q k = P¹ ×ₖ P¹`, as `pullback` of two copies of `ProjectiveLine (Sp k)` (the OAI projective
  line `Sp k ⨯ PSpace (Fin 2)`); `Q.bdry f g` is the boundary `B'` (the lines `z = zᵢ`, `w = wⱼ`),
  `Q.good f g` the open set of finite points with `f(z) g(w) ≠ 0`.
* `Surf f g`: the projective surface `X`, defined as the scheme-theoretic image (closure) of
  `(z, w, u) : Aff f g ⟶ Amb K = ProjectiveLine (Q K) = P¹ × P¹ × P¹`; `Surf.π` is its structure
  map, `Surf.ρ : Surf f g ⟶ Q K` the projection `ρ_X` (defined over `K`), `Surf.chart` the affine
  chart and `Surf.pt z w u h` the `K`-point attached to a solution.
* Over the algebraic closure everything is obtained by base change (`Geometry.geom`,
  `Geometry.geomProj`, `Geometry.geomπ`); `Surf.ρbar` is `ρ_X` over `K̄`.

## Files

The development is the chain `Base → LeafImmersion → Surface → LeafP1SNC → LeafP1Big → Boundary →
LeafDominant → LeafChart → Affine → LeafEtale → Branch → LeafBranch → Chain → Main`; see `README.md`
and `PROOF.md`. There is no `sorry` in any of them.
-/

namespace JSP196

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta
open scoped TensorProduct

noncomputable section

/-! ## 1. Algebra of the affine surface `u ^ 2 = f(z) g(w)` -/

section Algebra

open Polynomial

variable {k : Type} [Field k]

/-- The polynomial `f(Z) * g(W)` in `k[Z, W] = MvPolynomial (Fin 2) k`. -/
def surfPoly (f g : Polynomial k) : MvPolynomial (Fin 2) k :=
  Polynomial.aeval (MvPolynomial.X 0) f * Polynomial.aeval (MvPolynomial.X 1) g

theorem eval_aeval_X (p : Polynomial k) (v : Fin 2 → k) (i : Fin 2) :
    MvPolynomial.eval v (Polynomial.aeval (MvPolynomial.X i) p) = p.eval (v i) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, MvPolynomial.eval_X]
  have : (MvPolynomial.eval v).comp (algebraMap k (MvPolynomial (Fin 2) k)) = RingHom.id k := by
    ext a; simp
  rw [this, Polynomial.eval₂_id]

@[simp]
theorem eval_surfPoly (f g : Polynomial k) (z w : k) :
    MvPolynomial.eval ![z, w] (surfPoly f g) = f.eval z * g.eval w := by
  simp [surfPoly, eval_aeval_X]

/-- The defining equation `U ^ 2 - f(Z) g(W)`, a monic polynomial in `U` over `k[Z, W]`. -/
def surfEq (f g : Polynomial k) : (MvPolynomial (Fin 2) k)[X] :=
  X ^ 2 - C (surfPoly f g)

theorem surfEq_monic (f g : Polynomial k) : (surfEq f g).Monic :=
  monic_X_pow_sub_C _ two_ne_zero

theorem surfEq_natDegree (f g : Polynomial k) : (surfEq f g).natDegree = 2 :=
  natDegree_X_pow_sub_C

/-- The coordinate ring `k[Z, W, U] / (U ^ 2 - f(Z) g(W))` of the affine surface. -/
abbrev SurfRing (f g : Polynomial k) : Type := AdjoinRoot (surfEq f g)

namespace SurfRing

variable (f g : Polynomial k)

/-- The coordinate functions `z`, `w`, `u` on the affine surface. -/
def z : SurfRing f g := AdjoinRoot.of _ (MvPolynomial.X 0)
def w : SurfRing f g := AdjoinRoot.of _ (MvPolynomial.X 1)
def u : SurfRing f g := AdjoinRoot.root _

theorem u_sq : u f g ^ 2 = AdjoinRoot.of _ (surfPoly f g) := by
  have h := AdjoinRoot.eval₂_root (surfEq f g)
  rw [show eval₂ (AdjoinRoot.of (surfEq f g)) (AdjoinRoot.root (surfEq f g)) (surfEq f g) =
    eval₂ (AdjoinRoot.of (surfEq f g)) (AdjoinRoot.root (surfEq f g))
      (X ^ 2 - C (surfPoly f g)) from rfl, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C,
    sub_eq_zero] at h
  exact h

variable {f g}

/-- Evaluation at a solution `(z, w, u)` of `u ^ 2 = f(z) g(w)`. -/
def evalHom (z w u : k) (h : u ^ 2 = f.eval z * g.eval w) : SurfRing f g →+* k :=
  AdjoinRoot.lift (MvPolynomial.eval ![z, w]) u (by simp [surfEq, h])

@[simp] theorem evalHom_of (z w u : k) (h : u ^ 2 = f.eval z * g.eval w)
    (G : MvPolynomial (Fin 2) k) :
    evalHom z w u h (AdjoinRoot.of _ G) = MvPolynomial.eval ![z, w] G :=
  AdjoinRoot.lift_of _

@[simp] theorem evalHom_u (z w u : k) (h : u ^ 2 = f.eval z * g.eval w) :
    evalHom z w u h (SurfRing.u f g) = u :=
  AdjoinRoot.lift_root _

@[simp] theorem evalHom_z (z w u : k) (h : u ^ 2 = f.eval z * g.eval w) :
    evalHom z w u h (SurfRing.z f g) = z := by
  simp [SurfRing.z]

@[simp] theorem evalHom_w (z w u : k) (h : u ^ 2 = f.eval z * g.eval w) :
    evalHom z w u h (SurfRing.w f g) = w := by
  simp [SurfRing.w]

theorem evalHom_algebraMap (z w u : k) (h : u ^ 2 = f.eval z * g.eval w) (a : k) :
    evalHom z w u h (algebraMap k (SurfRing f g) a) = a := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k) (SurfRing f g)]
  erw [evalHom_of]
  simp

theorem evalHom_injective {z w u z' w' u' : k} {h : u ^ 2 = f.eval z * g.eval w}
    {h' : u' ^ 2 = f.eval z' * g.eval w'} (e : evalHom z w u h = evalHom z' w' u' h') :
    z = z' ∧ w = w' ∧ u = u' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrArg (fun φ => φ (SurfRing.z f g)) e
  · simpa using congrArg (fun φ => φ (SurfRing.w f g)) e
  · simpa using congrArg (fun φ => φ (SurfRing.u f g)) e

/-- Every element of the coordinate ring is `a + b u` with `a, b ∈ k[Z, W]`. -/
theorem exists_eq_add_mul_u (h : SurfRing f g) :
    ∃ a b : MvPolynomial (Fin 2) k, h = AdjoinRoot.of _ a + AdjoinRoot.of _ b * u f g := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective h
  have hm := surfEq_monic f g
  have hd : (p %ₘ surfEq f g).natDegree ≤ 1 := by
    have := Polynomial.natDegree_modByMonic_lt p hm (by
      intro h1
      have := surfEq_natDegree f g
      rw [h1, natDegree_one] at this
      omega)
    rw [surfEq_natDegree] at this
    omega
  have e : AdjoinRoot.mk (surfEq f g) p = AdjoinRoot.mk (surfEq f g) (p %ₘ surfEq f g) := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨p /ₘ surfEq f g, by
      rw [sub_eq_iff_eq_add, add_comm]
      exact (Polynomial.modByMonic_add_div p (surfEq f g)).symm⟩
  refine ⟨(p %ₘ surfEq f g).coeff 0, (p %ₘ surfEq f g).coeff 1, ?_⟩
  rw [e]
  conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hd]
  rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X, add_comm]
  rfl

theorem add_mul_u_eq_zero {a b : MvPolynomial (Fin 2) k}
    (h : AdjoinRoot.of (surfEq f g) a + AdjoinRoot.of _ b * u f g = 0) : a = 0 ∧ b = 0 := by
  have e : AdjoinRoot.mk (surfEq f g) (C a + C b * X) = 0 := by
    rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    exact h
  rw [AdjoinRoot.mk_eq_zero] at e
  have h0 : C a + C b * X = 0 := by
    by_contra hne
    refine (surfEq_monic f g).not_dvd_of_natDegree_lt hne ?_ e
    rw [surfEq_natDegree]
    have : (C a + C b * X).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    omega
  have h1 := congrArg (fun q => q.coeff 0) h0
  have h2 := congrArg (fun q => q.coeff 1) h0
  simp at h1 h2
  exact ⟨h1, h2⟩

/-- Elimination of `u`: a nonzero function on the affine surface divides a nonzero polynomial
in `Z, W` (its norm `a ^ 2 - b ^ 2 f(Z) g(W)`). -/
theorem exists_norm [IsDomain (SurfRing f g)] (h : SurfRing f g) (hh : h ≠ 0) :
    ∃ G : MvPolynomial (Fin 2) k, G ≠ 0 ∧ h ∣ AdjoinRoot.of (surfEq f g) G := by
  obtain ⟨a, b, rfl⟩ := exists_eq_add_mul_u h
  have key : AdjoinRoot.of (surfEq f g) (a ^ 2 - b ^ 2 * surfPoly f g) =
      (AdjoinRoot.of _ a + AdjoinRoot.of _ b * u f g) *
        (AdjoinRoot.of _ a + AdjoinRoot.of _ (-b) * u f g) := by
    rw [map_sub, map_mul, map_pow, map_pow, ← u_sq, map_neg]
    ring
  refine ⟨a ^ 2 - b ^ 2 * surfPoly f g, fun h0 => ?_, ⟨_, key⟩⟩
  rw [h0, map_zero] at key
  rcases mul_eq_zero.mp key.symm with h1 | h1
  · exact hh h1
  · obtain ⟨ha, hb⟩ := add_mul_u_eq_zero h1
    rw [neg_eq_zero] at hb
    exact hh (by rw [ha, hb]; simp)

end SurfRing


/-- `f(Z) g(W)` is not a square in `k[Z, W]` when `f` is separable of positive degree and
`g ≠ 0`: its image in `k(W)[Z]` is a unit times the squarefree polynomial `f`. -/
theorem surfPoly_ne_sq {f g : k[X]} (hf : f.Separable) (hf0 : f.natDegree ≠ 0) (hg : g ≠ 0)
    (r : MvPolynomial (Fin 2) k) : r ^ 2 ≠ surfPoly f g := by
  intro h
  let φ : MvPolynomial (Fin 2) k →+* (RatFunc k)[X] :=
    MvPolynomial.eval₂Hom (C.comp (algebraMap k (RatFunc k))) ![X, C RatFunc.X]
  have hφC : φ.comp (algebraMap k (MvPolynomial (Fin 2) k)) = C.comp (algebraMap k (RatFunc k)) := by
    ext a
    simp [φ]
  have h1 : φ (Polynomial.aeval (MvPolynomial.X 0) f) = f.map (algebraMap k (RatFunc k)) := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hφC]
    have hX : φ (MvPolynomial.X 0) = X := by simp [φ]
    rw [hX]
    rfl
  have h2 : φ (Polynomial.aeval (MvPolynomial.X 1) g) = C (algebraMap k[X] (RatFunc k) g) := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hφC, ← RatFunc.aeval_X_left_eq_algebraMap,
      Polynomial.aeval_def, Polynomial.hom_eval₂]
    simp [φ]
  have hc : algebraMap k[X] (RatFunc k) g ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective k)]
  have h3 := congrArg φ h
  rw [map_pow, surfPoly, map_mul, h1, h2] at h3
  have hsq : Squarefree (f.map (algebraMap k (RatFunc k))) := hf.map.squarefree
  have hdvd : φ r * φ r ∣ f.map (algebraMap k (RatFunc k)) := by
    refine ⟨C (algebraMap k[X] (RatFunc k) g)⁻¹, ?_⟩
    rw [← pow_two, h3, mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, mul_one]
  have hu := hsq _ hdvd
  have hu2 : IsUnit (f.map (algebraMap k (RatFunc k))) := by
    have : f.map (algebraMap k (RatFunc k)) = φ r ^ 2 * C (algebraMap k[X] (RatFunc k) g)⁻¹ := by
      rw [h3, mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, mul_one]
    rw [this]
    exact (hu.pow 2).mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hc)))
  have := natDegree_eq_zero_of_isUnit hu2
  rw [natDegree_map] at this
  exact hf0 this

/-- The coordinate ring `k[Z, W, U] / (U ^ 2 - f(Z) g(W))` is a domain as soon as `f` is
separable of positive degree and `g ≠ 0` (any field, any characteristic): the monic quadratic
`U ^ 2 - f(Z) g(W)` has no root in `k[Z, W]`, hence is irreducible, hence prime. -/
theorem SurfRing.isDomain {f g : Polynomial k} (hf : f.Separable) (hf0 : f.natDegree ≠ 0)
    (hg : g ≠ 0) : IsDomain (SurfRing f g) := by
  refine AdjoinRoot.isDomain_of_prime ?_
  have hirr : Irreducible (surfEq f g) := by
    rw [(surfEq_monic f g).irreducible_iff_roots_eq_zero_of_degree_le_three
      (by rw [surfEq_natDegree]) (by rw [surfEq_natDegree]; norm_num),
      Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots (surfEq_monic f g).ne_zero, IsRoot, surfEq, eval_sub, eval_pow, eval_X, eval_C,
      sub_eq_zero] at hr
    exact surfPoly_ne_sq hf hf0 hg r hr
  exact hirr.prime

theorem map_surfPoly (f g : k[X]) {E : Type} [Field E] (i : k →+* E) :
    MvPolynomial.map i (surfPoly f g) = surfPoly (f.map i) (g.map i) := by
  have h : ∀ (p : k[X]) (j : Fin 2), MvPolynomial.map i (Polynomial.aeval (MvPolynomial.X j) p) =
      Polynomial.aeval (MvPolynomial.X j) (p.map i) := by
    intro p j
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map,
      MvPolynomial.map_X]
    congr 1
    ext a
    simp
  rw [surfPoly, map_mul, h, h, surfPoly]

/-- Base change of the coordinate ring along a field extension `E / k`:
`(k[Z, W, U] / (U ^ 2 - f g)) ⊗[k] E ≃ E[Z, W, U] / (U ^ 2 - f_E g_E)` (as rings). -/
theorem SurfRing.exists_tensor_equiv (f g : Polynomial k) (E : Type) [Field E] [Algebra k E] :
    Nonempty (SurfRing f g ⊗[k] E ≃+*
      SurfRing (f.map (algebraMap k E)) (g.map (algebraMap k E))) := by
  let e₁ := (Algebra.TensorProduct.comm k (SurfRing f g) E).toRingEquiv
  let q : (E ⊗[k] MvPolynomial (Fin 2) k)[X] :=
    (surfEq f g).map Algebra.TensorProduct.includeRight.toRingHom
  let e₂ := (AdjoinRoot.tensorAlgEquiv (R := k) (T := E) (surfEq f g) q rfl).toRingEquiv
  let e := (MvPolynomial.algebraTensorAlgEquiv k E (σ := Fin 2)).toRingEquiv
  have hq : Associated (q.map (e : E ⊗[k] MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) E))
      (surfEq (f.map (algebraMap k E)) (g.map (algebraMap k E))) := by
    have : q.map (e : E ⊗[k] MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) E) =
        surfEq (f.map (algebraMap k E)) (g.map (algebraMap k E)) := by
      simp only [q, surfEq, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C]
      congr 2
      simp [e, map_surfPoly]
    rw [this]
  exact ⟨e₁.trans (e₂.trans (AdjoinRoot.mapRingEquiv e q _ hq))⟩

theorem SurfRing.isDomain_tensor {f g : Polynomial k} (hf : f.Separable) (hf0 : f.natDegree ≠ 0)
    (hg : g ≠ 0) (E : Type) [Field E] [Algebra k E] : IsDomain (SurfRing f g ⊗[k] E) := by
  obtain ⟨e⟩ := SurfRing.exists_tensor_equiv f g E
  have := SurfRing.isDomain (f := f.map (algebraMap k E)) (g := g.map (algebraMap k E))
    hf.map (by rwa [Polynomial.natDegree_map]) (by rwa [Ne, Polynomial.map_eq_zero])
  exact e.toMulEquiv.isDomain _

/-- A proper closed subset of the spectrum of a domain is contained in the zero locus of a
nonzero element. -/
theorem exists_mem_asIdeal_of_isClosed {A : Type} [CommRing A] [IsDomain A]
    (S : Set (PrimeSpectrum A)) (hS : IsClosed S) (hne : S ≠ Set.univ) :
    ∃ a : A, a ≠ 0 ∧ ∀ x ∈ S, a ∈ x.asIdeal := by
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hS
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  rw [PrimeSpectrum.mem_zeroLocus, Set.not_subset] at hx
  obtain ⟨a, haI, hax⟩ := hx
  exact ⟨a, fun h0 => hax (h0 ▸ x.asIdeal.zero_mem), fun y hy => hy haI⟩

end Algebra

section Surface

variable {K : Type} [Field K] (f g : Polynomial K)

instance (S : Scheme.{0}) : GeometricallyIrreducible (ProjectiveLine.π S) :=
  inferInstanceAs (GeometricallyIrreducible (prod.fst : S ⨯ PSpace (Fin 2) ⟶ S))

abbrev Q (k : Type) [Field k] : Scheme.{0} :=
  pullback (ProjectiveLine.π (Sp k)) (ProjectiveLine.π (Sp k))
abbrev Q.π (k : Type) [Field k] : Q k ⟶ Sp k := pullback.fst _ _ ≫ ProjectiveLine.π (Sp k)

/-- The affine surface `u ^ 2 = f(z) g(w)`. -/
abbrev Aff : Scheme.{0} := Sp (SurfRing f g)

/-- Structure map of the affine surface. -/
def Aff.π : Aff f g ⟶ Sp K := Sp.map (algebraMap K (SurfRing f g))

/-- The projection `(z, w)` from the affine surface to `Q`. -/
def Aff.toQ : Aff f g ⟶ Q K :=
  pullback.lift (ProjectiveLine.mk 0 (Aff.π f g) (Sp.global (SurfRing.z f g)))
    (ProjectiveLine.mk 0 (Aff.π f g) (Sp.global (SurfRing.w f g))) (by simp)

/-- The ambient projective variety `P¹ × P¹ × P¹`, as the projective line over `Q`. -/
abbrev Amb (K : Type) [Field K] : Scheme.{0} := ProjectiveLine (Q K)

/-- The locally closed embedding `(z, w, u)` of the affine surface into `P¹ × P¹ × P¹`. -/
def Aff.toAmb : Aff f g ⟶ Amb K :=
  ProjectiveLine.mk 0 (Aff.toQ f g) (Sp.global (SurfRing.u f g))

/-- The projective surface: the scheme-theoretic closure of the affine surface
in `P¹ × P¹ × P¹`. -/
def Surf : Scheme.{0} := (Aff.toAmb f g).image

/-- Closed embedding in the ambient space. -/
def Surf.ι : Surf f g ⟶ Amb K := (Aff.toAmb f g).imageι

/-- The projection `ρ_X` to `Q = P¹ × P¹`. -/
def Surf.ρ : Surf f g ⟶ Q K := Surf.ι f g ≫ ProjectiveLine.π (Q K)

/-- Structure map. -/
def Surf.π : Surf f g ⟶ sp K := Surf.ρ f g ≫ Q.π K

/-- The affine chart. -/
def Surf.chart : Aff f g ⟶ Surf f g := (Aff.toAmb f g).toImage

instance : IsClosedImmersion (Surf.ι f g) :=
  inferInstanceAs (IsClosedImmersion (Aff.toAmb f g).imageι)

instance : IsDominant (Surf.chart f g) :=
  inferInstanceAs (IsDominant (Aff.toAmb f g).toImage)

instance : QuasiCompact (Surf.chart f g) :=
  inferInstanceAs (QuasiCompact (Aff.toAmb f g).toImage)

@[reassoc (attr := simp)]
theorem Surf.chart_ι : Surf.chart f g ≫ Surf.ι f g = Aff.toAmb f g :=
  Scheme.Hom.toImage_imageι _

@[reassoc (attr := simp)]
theorem Surf.chart_ρ : Surf.chart f g ≫ Surf.ρ f g = Aff.toQ f g := by
  rw [Surf.ρ, Surf.chart_ι_assoc, Aff.toAmb, ProjectiveLine.mk_π]

@[reassoc (attr := simp)]
theorem Aff.toQ_π : Aff.toQ f g ≫ Q.π K = Aff.π f g := by
  rw [Aff.toQ, pullback.lift_fst_assoc, ProjectiveLine.mk_π]

@[reassoc (attr := simp)]
theorem Surf.chart_π : Surf.chart f g ≫ Surf.π f g = Aff.π f g := by
  rw [Surf.π, Surf.chart_ρ_assoc, Aff.toQ_π]

instance : IsProjective (Q.π K) := by infer_instance

instance : IsProjective (Surf.π f g) := by
  have := IsProjective.of_isClosedImmersion (Surf.ι f g)
  unfold Surf.π Surf.ρ
  infer_instance

theorem Surf.projective : OAI.NumberTheory.Vojta.Projective (Surf.π f g) :=
  (Comparison.projective_iff _).mpr inferInstance

end Surface

end
end JSP196
