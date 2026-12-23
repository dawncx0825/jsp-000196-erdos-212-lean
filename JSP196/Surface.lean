module

-- Ported to the Lean 4.35 module system.

public import JSP196.LeafImmersion

@[expose] public section

namespace JSP196

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta
open scoped TensorProduct

noncomputable section

section Surface

variable {K : Type} [Field K] (f g : Polynomial K)


/-- The affine surface is an open subscheme of the projective surface. -/
instance Surf.isOpenImmersion_chart : IsOpenImmersion (Surf.chart f g) := by
  have := Aff.isImmersion_toAmb f g
  exact inferInstanceAs (IsOpenImmersion (Aff.toAmb f g).toImage)

theorem Surf.isIntegral [IsDomain (SurfRing f g)] : IsIntegral (Surf f g) :=
  Geometry.isIntegral_image (Aff.toAmb f g)

theorem Aff.geometricallyIntegral
    (h : ∀ (E : Type) [Field E] [Algebra K E], IsDomain (SurfRing f g ⊗[K] E)) :
    GeometricallyIntegral (Aff.π f g) := by
  refine ⟨geometrically_iff_of_commRing.mpr ?_⟩
  intro E _ _ Y fst snd hp
  have := h E
  let e := hp.isoPullback ≪≫ pullbackSpecIso K (SurfRing f g) E
  have : Nonempty Y := ⟨e.inv (Classical.arbitrary _)⟩
  exact isIntegral_of_isOpenImmersion e.hom

theorem Surf.geometricallyIntegral [IsDomain (SurfRing f g)]
    (h : ∀ (E : Type) [Field E] [Algebra K E], IsDomain (SurfRing f g ⊗[K] E)) :
    GeometricallyIntegral (Surf.π f g) := by
  have := Surf.isIntegral f g
  refine Geometry.geom_integral_of_dominant (Surf.π f g) (Surf.chart f g) ?_
  rw [Surf.chart_π]
  exact Aff.geometricallyIntegral f g h

/-! ### Rational points -/

variable {f g}

/-- The `K`-point of the projective surface attached to a solution `(z, w, u)`. -/
def Surf.pt (z w u : K) (h : u ^ 2 = f.eval z * g.eval w) : sp K ⟶ Surf f g :=
  Sp.map (SurfRing.evalHom z w u h) ≫ Surf.chart f g

theorem Surf.pt_π (z w u : K) (h : u ^ 2 = f.eval z * g.eval w) :
    Surf.pt z w u h ≫ Surf.π f g = spMap (algebraMap K K) := by
  rw [Surf.pt, Category.assoc, Surf.chart_π, Aff.π, ← Sp.map_comp]
  congr 1
  ext a
  exact SurfRing.evalHom_algebraMap z w u h a

/-- The point attached to a solution lies in the affine chart. -/
theorem Surf.pt_mem_chart (z w u : K) (h : u ^ 2 = f.eval z * g.eval w) :
    Set.range (Surf.pt z w u h) ⊆ Set.range (Surf.chart f g) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, rfl⟩

theorem Surf.pt_injective {z w u z' w' u' : K} {h : u ^ 2 = f.eval z * g.eval w}
    {h' : u' ^ 2 = f.eval z' * g.eval w'} (e : Surf.pt z w u h = Surf.pt z' w' u' h') :
    z = z' ∧ w = w' ∧ u = u' := by
  rw [Surf.pt, Surf.pt, cancel_mono] at e
  have e' := congrArg Sp.pre e
  rw [Sp.pre_map, Sp.pre_map] at e'
  exact SurfRing.evalHom_injective e'

/-- Elimination: a proper closed subset of the surface imposes a nonzero polynomial
relation in `(z, w)` on the solutions it contains. -/
theorem Surf.elimination [IsDomain (SurfRing f g)] (Z : Set (Surf f g)) (hZ : IsClosed Z)
    (hne : Z ≠ Set.univ) :
    ∃ G : MvPolynomial (Fin 2) K, G ≠ 0 ∧
      ∀ (z w u : K) (h : u ^ 2 = f.eval z * g.eval w),
        supp (Surf.pt z w u h) ∈ Z → MvPolynomial.eval ![z, w] G = 0 := by
  have hc : IsClosed (Surf.chart f g ⁻¹' Z) := hZ.preimage (Surf.chart f g).continuous
  have hne' : Surf.chart f g ⁻¹' Z ≠ Set.univ := by
    intro h
    apply hne
    rw [Set.eq_univ_iff_forall] at h ⊢
    have hr : Set.range (Surf.chart f g) ⊆ Z := by
      rintro _ ⟨x, rfl⟩
      exact h x
    have := (Surf.chart f g).denseRange.closure_eq
    rw [Set.eq_univ_iff_forall] at this
    exact fun x => hZ.closure_subset_iff.mpr hr (this x)
  obtain ⟨a, ha0, ha⟩ := exists_mem_asIdeal_of_isClosed (A := SurfRing f g)
    (Surf.chart f g ⁻¹' Z) hc hne'
  obtain ⟨G, hG, hdvd⟩ := SurfRing.exists_norm a ha0
  refine ⟨G, hG, fun z w u h hmem => ?_⟩
  have h1 : SurfRing.evalHom z w u h a = 0 := by
    have hm : a ∈ (PrimeSpectrum.comap (SurfRing.evalHom z w u h)
        (IsLocalRing.closedPoint K)).asIdeal := ha _ hmem
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at hm
    simpa [IsLocalRing.closedPoint, IsLocalRing.maximalIdeal_eq_bot] using hm
  obtain ⟨b, hb⟩ := hdvd
  have h2 := congrArg (SurfRing.evalHom z w u h) hb
  rw [SurfRing.evalHom_of, map_mul, h1, zero_mul] at h2
  exact h2

/-- Finite-set variant of elimination: if only finitely many `K`-points of the surface lie
outside `Z`, then only finitely many solutions `(z, w, u)` have their point outside `Z`. -/
theorem Surf.finite_solutions (Z : Set (Surf f g))
    (hfin : {x : sp K ⟶ Surf f g | x ≫ Surf.π f g = spMap (algebraMap K K) ∧
      Set.range x ⊆ Zᶜ}.Finite) :
    {p : K × K × K | ∃ h : p.2.2 ^ 2 = f.eval p.1 * g.eval p.2.1,
      supp (Surf.pt p.1 p.2.1 p.2.2 h) ∉ Z}.Finite := by
  let Sol := {p : K × K × K // p.2.2 ^ 2 = f.eval p.1 * g.eval p.2.1}
  let ψ : Sol → (sp K ⟶ Surf f g) := fun q => Surf.pt q.1.1 q.1.2.1 q.1.2.2 q.2
  have hψ : Function.Injective ψ := by
    intro q q' e
    obtain ⟨h1, h2, h3⟩ := Surf.pt_injective e
    exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
  have h1 : {q : Sol | supp (ψ q) ∉ Z}.Finite := by
    refine (hfin.preimage hψ.injOn).subset fun q hq => ⟨Surf.pt_π _ _ _ q.2, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint K)]
    exact hq
  refine (h1.image Subtype.val).subset ?_
  rintro p ⟨h, hp⟩
  exact ⟨⟨p, h⟩, hp, rfl⟩

end Surface

/-! ## 3. The boundary on `Q = P¹ × P¹` -/

section Boundary

open Geometry

variable {k : Type} [Field k]

/-- The open subset of `P¹` consisting of the finite points where `p` does not vanish. -/
def P1.nonzeros (p : Polynomial k) : (ProjectiveLine (Sp k)).Opens :=
  ProjectiveLine.ofPoly k 0 ''ᵁ (Sp (Polynomial k)).basicOpen (Sp.global p)

/-- The zero set of `p` in the affine chart of `P¹` (the point at infinity is not included). -/
def P1.zeros (p : Polynomial k) : Set (ProjectiveLine (Sp k)) :=
  ProjectiveLine.ofPoly k 0 ''
    ((Sp (Polynomial k)).basicOpen (Sp.global p) : Set (Sp (Polynomial k)))ᶜ

/-- The boundary `B'`: the lines `z = zᵢ` (roots of `f`) and `w = wⱼ` (roots of `g`). -/
def Q.bdry (f g : Polynomial k) : Set (Q k) :=
  (pullback.fst _ _ : Q k ⟶ ProjectiveLine (Sp k)) ⁻¹' P1.zeros f ∪
    (pullback.snd _ _ : Q k ⟶ ProjectiveLine (Sp k)) ⁻¹' P1.zeros g

/-- The open subset of `Q` of finite points `(z, w)` with `f(z) g(w) ≠ 0`. -/
def Q.good (f g : Polynomial k) : (Q k).Opens :=
  (pullback.fst _ _ : Q k ⟶ ProjectiveLine (Sp k)) ⁻¹ᵁ P1.nonzeros f ⊓
    (pullback.snd _ _ : Q k ⟶ ProjectiveLine (Sp k)) ⁻¹ᵁ P1.nonzeros g

theorem P1.disjoint (p : Polynomial k) :
    Disjoint (P1.nonzeros p : Set (ProjectiveLine (Sp k))) (P1.zeros p) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
  exact hb ((ProjectiveLine.ofPoly k 0).isOpenEmbedding.injective e ▸ ha)

theorem Q.disjoint (f g : Polynomial k) :
    Disjoint (Q.good f g : Set (Q k)) (Q.bdry f g) := by
  rw [Set.disjoint_left]
  rintro x ⟨h1, h2⟩ (h | h)
  · exact Set.disjoint_left.mp (P1.disjoint f) h1 h
  · exact Set.disjoint_left.mp (P1.disjoint g) h2 h

end Boundary

end
end JSP196
