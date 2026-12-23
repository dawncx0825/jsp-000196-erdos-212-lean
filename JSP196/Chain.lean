module

-- Ported to the Lean 4.35 module system.

public import JSP196.LeafBranch

@[expose] public section

namespace JSP196

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta
open scoped TensorProduct

noncomputable section

section Pair

open Geometry Scheme.IdealSheafData

variable {K : Type} [Field K] (f g : Polynomial K)


theorem Surf.branch_stalk_square [CharZero K] (hf6 : f.natDegree = 6) (hg6 : g.natDegree = 6)
    (hfs : f.Separable) (hgs : g.Separable) {V : Scheme.{0}}
    (r : V ⟶ Geometry.geom (Surf.π f g)) [IsIntegral V] [IsDominant r]
    (hsm : Smooth (r ≫ geomπ (Surf.π f g))) (y : V) :
    ∃ a : V.Os y, Associated
      ((r ≫ Surf.ρbar f g).rawMap
        (boundarySection (geomProj (Q.π K) ⁻¹' Q.bdry f g)) y) (a ^ 2) := by
  obtain ⟨c, h, hc⟩ := Surf.branch_fn_square f g hf6 hg6 hfs hgs r y
  obtain ⟨a, ha⟩ := exists_sq_of_fn_sq (r ≫ geomπ (Surf.π f g)) y _ h hc
  exact ⟨a, c, by rw [← ha, mul_comm]⟩

/-- Bigness on `Q` over the algebraic closure. -/
theorem Q.big_geom [CharZero K] {f g : Polynomial K} (hfs : f.Separable) (hgs : g.Separable)
    (hf5 : 5 ≤ f.natDegree) (hg5 : 5 ≤ g.natDegree) :
    Geometry.Big (logCanonical (geomπ (Q.π K)) (geomProj (Q.π K) ⁻¹' Q.bdry f g) ^ 2 /
      boundaryLine (geomProj (Q.π K) ⁻¹' Q.bdry f g)) := by
  have hs := Q.snc_bdry hfs hgs
  have sq : IsPullback (geomProj (Q.π K)) (geomπ (Q.π K)) (Q.π K) (geomBase K) :=
    .of_hasPullback _ _
  have e1 := canonicalSpec.logCanonical_baseChange sq hs.nc (constRdim (Q.π K))
  have e2 := hs.boundaryLine_baseChange sq
  have e : (logCanonical (geomπ (Q.π K)) (geomProj (Q.π K) ⁻¹' Q.bdry f g) ^ 2 /
      boundaryLine (geomProj (Q.π K) ⁻¹' Q.bdry f g)).Isomorphic
      ((geomProj (Q.π K)).lineMap
        (logCanonical (Q.π K) (Q.bdry f g) ^ 2 / boundaryLine (Q.bdry f g))) := by
    rw [map_div, map_pow, div_eq_mul_inv, div_eq_mul_inv]
    exact (e1.pow 2).mul e2.inv
  have := isAffineHom_geomProj (Q.π K)
  exact e.big_iff.mpr ((Q.big hfs hgs hf5 hg5).pull_affine (geomProj (Q.π K)))

/-- The branch condition on a resolution. -/
theorem Surf.branch_condition [CharZero K] (hf6 : f.natDegree = 6) (hg6 : g.natDegree = 6)
    (hfs : f.Separable) (hgs : g.Separable) {V : Scheme.{0}}
    (r : V ⟶ Geometry.geom (Surf.π f g)) [IsIntegral V] [IsDominant r]
    (hs : SNC ((r ≫ Surf.ρbar f g) ≫ geomπ (Q.π K))
      ((r ≫ Surf.ρbar f g) ⁻¹' (geomProj (Q.π K) ⁻¹' Q.bdry f g))) :
    Geometry.Eff ((r ≫ Surf.ρbar f g).lineMap (boundaryLine (geomProj (Q.π K) ⁻¹' Q.bdry f g)) /
      boundaryLine ((r ≫ Surf.ρbar f g) ⁻¹' (geomProj (Q.π K) ⁻¹' Q.bdry f g)) ^ 2) := by
  have sq : IsPullback (geomProj (Q.π K)) (geomπ (Q.π K)) (Q.π K) (geomBase K) :=
    .of_hasPullback _ _
  have hsm : Smooth (r ≫ geomπ (Surf.π f g)) := by
    have := hs.smooth
    rwa [Category.assoc, Surf.ρbar_π] at this
  exact eff_branch_of_stalk_square _ _ ((Q.snc_bdry hfs hgs).nc.baseChange sq) hs
    (Surf.branch_stalk_square f g hf6 hg6 hfs hgs r hsm)

/-- The surface is of general type: `Pair π ∅`. -/
theorem Surf.pair [CharZero K] {f g : Polynomial K}
    (hf6 : f.natDegree = 6) (hg6 : g.natDegree = 6) (hfs : f.Separable) (hgs : g.Separable) :
    Pair (Surf.π f g) ∅ := by
  have hf0 : f.natDegree ≠ 0 := by omega
  have hdom : IsDomain (SurfRing f g) := SurfRing.isDomain hfs hf0 hgs.ne_zero
  have hgi : GeometricallyIntegral (Surf.π f g) :=
    Surf.geometricallyIntegral f g fun E _ _ => SurfRing.isDomain_tensor hfs hf0 hgs.ne_zero E
  rw [Comparison.logGeneralTypePair_iff _ isClosed_empty]
  -- the surface and `Q` over the algebraic closure
  have hXint : IsIntegral (Geometry.geom (Surf.π f g)) :=
    pullback_of_geometrically hgi.geometrically_isIntegral _ _
  have hQint := Q.isIntegral_geom K
  have sqQ : IsPullback (geomProj (Q.π K)) (geomπ (Q.π K)) (Q.π K) (geomBase K) :=
    .of_hasPullback _ _
  have hsncK := Q.snc_bdry hfs hgs
  have hNC : NC (geomπ (Q.π K)) (geomProj (Q.π K) ⁻¹' Q.bdry f g) := hsncK.nc.baseChange sqQ
  -- the good open subset
  let U : (Geometry.geom (Q.π K)).Opens := geomProj (Q.π K) ⁻¹ᵁ Q.good f g
  have hUne : ∃ q, q ∈ U := by
    obtain ⟨q, hq⟩ := Q.good_nonempty (k := K) hfs.ne_zero hgs.ne_zero
    obtain ⟨q', rfl⟩ := (geomProj (Q.π K)).surjective q
    exact ⟨q', hq⟩
  have hUgen : genericPoint (Geometry.geom (Q.π K)) ∈ U := by
    obtain ⟨q, hq⟩ := hUne
    exact ((genericPoint_spec _).mem_open_set_iff U.isOpen).mpr ⟨q, trivial, hq⟩
  have hUB : Disjoint (U : Set (Geometry.geom (Q.π K))) (geomProj (Q.π K) ⁻¹' Q.bdry f g) :=
    (Q.disjoint f g).preimage _
  -- the projection over the algebraic closure
  have hsurj : Surjective (Surf.ρbar f g) :=
    MorphismProperty.of_isPullback (P := @Surjective) (Surf.isPullback_ρbar f g)
      (Surf.surjective_ρ f g)
  let D : Set (Geometry.geom (Surf.π f g)) :=
    Surf.ρbar f g ⁻¹' (geomProj (Q.π K) ⁻¹' Q.bdry f g)
  have hDc : IsClosed D :=
    (hsncK.isClosed.preimage (geomProj (Q.π K)).continuous).preimage (Surf.ρbar f g).continuous
  let O : (Geometry.geom (Surf.π f g)).Opens := Surf.ρbar f g ⁻¹ᵁ U
  have hOne : ∃ x, x ∈ O := by
    obtain ⟨q, hq⟩ := hUne
    obtain ⟨x, rfl⟩ := (Surf.ρbar f g).surjective q
    exact ⟨x, hq⟩
  have hDne : D ≠ Set.univ := by
    obtain ⟨x, hx⟩ := hOne
    intro h
    exact Set.disjoint_left.mp hUB hx (h ▸ Set.mem_univ x : x ∈ D)
  have hOet : ∀ x ∈ O, (Surf.ρbar f g).EtaleAt x := fun x hx =>
    Scheme.Hom.EtaleAt.baseChange (Surf.isPullback_ρbar f g) (Surf.etaleAt_ρ f g _ (by
      have e : (geomProj (Q.π K)) ((Surf.ρbar f g) x) =
          (Surf.ρ f g) ((geomProj (Surf.π f g)) x) :=
        congrArg (fun φ => φ x) (Surf.ρbar_proj f g)
      change (Surf.ρ f g) ((geomProj (Surf.π f g)) x) ∈ Q.good f g
      rw [← e]
      exact hx))
  have hOaff : IsAffineOpen O := by
    have := isAffineHom_geomProj (Surf.π f g)
    have e : O = geomProj (Surf.π f g) ⁻¹ᵁ (Surf.ρ f g ⁻¹ᵁ Q.good f g) := by
      rw [← Scheme.Hom.comp_preimage, ← Surf.ρbar_proj, Scheme.Hom.comp_preimage]
    rw [e]
    exact (Surf.isAffineOpen_preimage_good f g).preimage _
  have hXproper := IsProjective.isProper (geomπ (Surf.π f g))
  have hOle : O ≤ (geomπ (Surf.π f g)).smoothLocus ⊓ ⟨Dᶜ, hDc.isOpen_compl⟩ := by
    intro x hx
    refine ⟨?_, fun hxD => Set.disjoint_left.mp hUB hx hxD⟩
    have h1 := (hOet x hx).smoothAt.comp (Scheme.Hom.smoothAt (geomπ (Q.π K)) _)
    rw [Surf.ρbar_π] at h1
    exact Scheme.Hom.mem_smoothLocus.mpr h1.formal
  -- the resolution
  obtain ⟨V, r, hr, hiso⟩ := exists_resolves_projective (geomπ (Surf.π f g)) hDc hDne
  have := hr.integral
  have hrdom := hr.birat.isDominant
  have hrsm : Smooth (r ≫ geomπ (Surf.π f g)) := hr.snc.smooth
  refine ⟨V, r, ⟨hr.integral, hr.projective, hr.birat, by
    simpa using snc_empty (r ≫ geomπ (Surf.π f g))⟩, ?_⟩
  have hisoO : IsIso (r ∣_ O) := isIso_restrict_iff.mpr (hOle.trans (isIso_restrict_iff.mp hiso))
  have hWaff : IsAffineOpen (r ⁻¹ᵁ O) := by
    have : IsAffine (O : Scheme) := hOaff
    exact IsAffine.of_isIso (r ∣_ O)
  have hret : ∀ y ∈ r ⁻¹ᵁ O, r.EtaleAt y := by
    intro y hy
    have e : (r ⁻¹ᵁ O).ι ≫ r = r ∣_ O ≫ O.ι := (morphismRestrict_ι r O).symm
    have : Etale ((r ⁻¹ᵁ O).ι ≫ r) := by rw [e]; infer_instance
    exact Scheme.Hom.EtaleAt.of_open (f := (r ⁻¹ᵁ O).ι)
      (Scheme.Hom.etaleAt ((r ⁻¹ᵁ O).ι ≫ r) ⟨y, hy⟩)
  have het : ∃ y, (r ≫ Surf.ρbar f g).EtaleAt y := by
    obtain ⟨x, hx⟩ := hOne
    obtain ⟨y, hy⟩ := r.denseRange.exists_mem_open O.isOpen ⟨x, hx⟩
    exact ⟨y, (hret y hy).comp (hOet _ hy)⟩
  have hcomp : (r ≫ Surf.ρbar f g) ≫ geomπ (Q.π K) = r ≫ geomπ (Surf.π f g) := by
    rw [Category.assoc, Surf.ρbar_π]
  have hSNC : SNC ((r ≫ Surf.ρbar f g) ≫ geomπ (Q.π K))
      ((r ≫ Surf.ρbar f g) ⁻¹' (geomProj (Q.π K) ⁻¹' Q.bdry f g)) := by
    rw [hcomp]
    exact hr.snc
  have hbranch := Surf.branch_condition f g hf6 hg6 hfs hgs r hSNC
  have hbigQ := Q.big_geom hfs hgs (by omega) (by omega)
  have hbig := big_canonical_of_branched (q := geomπ (Q.π K)) (r ≫ Surf.ρbar f g) hNC hSNC het
    hbranch hbigQ hUgen hWaff (le_refl _)
  rw [hcomp] at hbig
  have e : (logCanonical (r ≫ geomπ (Surf.π f g))
      (r ⁻¹' (geomProj (Surf.π f g) ⁻¹' ∅))).Isomorphic (canonical (r ≫ geomπ (Surf.π f g))) := by
    have h := (OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.refl
      (canonical (r ≫ geomπ (Surf.π f g)))).mul (boundaryLine_empty (X := V))
    rwa [mul_one] at h
  exact e.big_iff.mpr hbig

end Pair

/-! ## 5. The top statement -/

theorem interfaceI_of_bombieriLang
    (K : Type) [Field K] [CharZero K] (hK : (⊤ : IntermediateField ℚ K).FG)
    (f g : Polynomial K) (hf : f.Monic) (hg : g.Monic)
    (hf6 : f.natDegree = 6) (hg6 : g.natDegree = 6)
    (hfs : f.Separable) (hgs : g.Separable) :
    ∃ G : MvPolynomial (Fin 2) K, G ≠ 0 ∧
      ∀ z w u : K, u ^ 2 = f.eval z * g.eval w → MvPolynomial.eval ![z, w] G = 0 := by
  have _hf := hf
  have hf0 : f.natDegree ≠ 0 := by omega
  have hdom : IsDomain (SurfRing f g) := SurfRing.isDomain hfs hf0 hg.ne_zero
  have hgi : GeometricallyIntegral (Surf.π f g) :=
    Surf.geometricallyIntegral f g fun E _ _ => SurfRing.isDomain_tensor hfs hf0 hg.ne_zero E
  have hint := Surf.isIntegral f g
  have hproj := Surf.projective f g
  have hpair : Pair (Surf.π f g) ∅ := Surf.pair hf6 hg6 hfs hgs
  have hne : (∅ : Set (Surf f g)) ≠ Set.univ := Set.empty_ne_univ
  have facts := ((geometric_and_arithmetic_setup.projective (Surf.π f g) hproj).geometric ∅
    isClosed_empty hne).pair hpair
  have hK' : (⊤ : IntermediateField K K).FG := by
    refine ⟨∅, ?_⟩
    rw [Finset.coe_empty, IntermediateField.adjoin_empty]
    ext x
    simp [IntermediateField.mem_bot]
  have hfin := (strong_bombieri_lang hK (Surf.π f g) hproj ∅ isClosed_empty hne hpair hK').1 rfl
  obtain ⟨G₀, hG₀, hG₀'⟩ := Surf.elimination (E (Surf.π f g) ∅) facts.closed facts.ne_univ
  have hS := Surf.finite_solutions (E (Surf.π f g) ∅) hfin
  refine ⟨G₀ * ∏ p ∈ hS.toFinset, (MvPolynomial.X 0 - MvPolynomial.C p.1), ?_, ?_⟩
  · refine mul_ne_zero hG₀ (Finset.prod_ne_zero_iff.mpr fun p _ h0 => ?_)
    have := congrArg (MvPolynomial.eval ![p.1 + 1, 0]) h0
    simp at this
  · intro z w u h
    rw [map_mul, map_prod]
    by_cases hm : supp (Surf.pt z w u h) ∈ E (Surf.π f g) ∅
    · rw [hG₀' z w u h hm, zero_mul]
    · have hmem : (z, w, u) ∈ hS.toFinset := hS.mem_toFinset.mpr ⟨h, hm⟩
      rw [Finset.prod_eq_zero hmem (by simp), mul_zero]

end
end JSP196
