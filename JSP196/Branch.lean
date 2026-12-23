module

-- Ported to the Lean 4.35 module system.

public import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs
public import JSP196.LeafEtale

@[expose] public section

namespace JSP196

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta
open scoped TensorProduct

noncomputable section

section Pair

open Geometry Scheme.IdealSheafData

variable {K : Type} [Field K] (f g : Polynomial K)


/-- The projection `ρ_X` to `Q` is surjective. -/
theorem Surf.surjective_ρ : Surjective (Surf.ρ f g) := by
  have : IsProper (Surf.ρ f g ≫ Q.π K) := IsProjective.isProper (Surf.π f g)
  have : IsSeparated (Q.π K) := (IsProjective.isProper (Q.π K)).toIsSeparated
  have : IsProper (Surf.ρ f g) := IsProper.of_comp _ (Q.π K)
  have hd : IsDominant (Surf.ρ f g) := by
    have h := Aff.isDominant_toQ f g
    rw [← Surf.chart_ρ] at h
    exact .of_comp (Surf.chart f g) _
  constructor
  rw [← Set.range_eq_univ, ← (Surf.ρ f g).isClosedMap.isClosed_range.closure_eq]
  exact hd.denseRange.closure_eq

theorem Surf.preimage_good_eq :
    Surf.ρ f g ⁻¹ᵁ Q.good f g = Surf.chart f g ''ᵁ (Aff.toQ f g ⁻¹ᵁ Q.good f g) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := Surf.preimage_good_subset_chart f g hx
    refine ⟨a, ?_, rfl⟩
    have e : (Aff.toQ f g) a = (Surf.ρ f g) ((Surf.chart f g) a) :=
      congrArg (fun φ => φ a) (Surf.chart_ρ f g).symm
    change (Aff.toQ f g) a ∈ Q.good f g
    rw [e]
    exact hx
  · rintro ⟨a, ha, rfl⟩
    have e : (Aff.toQ f g) a = (Surf.ρ f g) ((Surf.chart f g) a) :=
      congrArg (fun φ => φ a) (Surf.chart_ρ f g).symm
    change (Surf.ρ f g) ((Surf.chart f g) a) ∈ Q.good f g
    rw [← e]
    exact ha

/-- The part of the surface over `{f(z) g(w) ≠ 0}` is affine. -/
theorem Surf.isAffineOpen_preimage_good : IsAffineOpen (Surf.ρ f g ⁻¹ᵁ Q.good f g) := by
  rw [Surf.preimage_good_eq]
  exact (Aff.isAffineOpen_preimage_good f g).image_of_isOpenImmersion _

/-- The projection `ρ_X` is étale over `{f(z) g(w) ≠ 0}`. -/
theorem Surf.etaleAt_ρ [CharZero K] (x : Surf f g) (hx : x ∈ Surf.ρ f g ⁻¹ᵁ Q.good f g) :
    (Surf.ρ f g).EtaleAt x := by
  rw [Surf.preimage_good_eq] at hx
  obtain ⟨a, ha, e⟩ := hx
  have h := Aff.etaleAt_toQ f g a ha
  rw [← Surf.chart_ρ] at h
  have h' : (Surf.ρ f g).EtaleAt ((Surf.chart f g) a) :=
    Scheme.Hom.EtaleAt.of_open (f := Surf.chart f g) h
  exact e ▸ h'

/-! ### Facts about `Q` over the algebraic closure -/

theorem Q.geometricallyIrreducible (k : Type) [Field k] : GeometricallyIrreducible (Q.π k) :=
  GeometricallyIrreducible.comp _ _

theorem isAffineHom_geomProj {X : Scheme.{0}} (π : X ⟶ Sp K) : IsAffineHom (geomProj π) := by
  have : IsAffineHom (geomBase K) := inferInstanceAs (IsAffineHom (Spec.map _))
  exact MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback π (geomBase K)).flip this

theorem Q.isIntegral_geom (K : Type) [Field K] : IsIntegral (Geometry.geom (Q.π K)) := by
  have : IrreducibleSpace (Geometry.geom (Q.π K)) :=
    pullback_of_geometrically (Q.geometricallyIrreducible K).geometrically_irreducibleSpace _ _
  have : IsReduced (Geometry.geom (Q.π K)) := Smooth.isReduced (geomπ (Q.π K))
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-! ### Abstract lemmas (Section 3 of `PROOF.md`) -/

/-- The abstract bigness lemma (steps 2–6 of Section 3 of `PROOF.md`).

Let `ρ : V ⟶ Q` be a dominant morphism of integral schemes over a field, `q : Q ⟶ Sp k` smooth,
`B ⊆ Q` a normal crossings boundary whose preimage is simple normal crossings on `V`, and assume
* `ρ` is étale at some point;
* `(K_Q + B)^2 - B` is big on `Q`;
* the branch condition: `ρ^* O(B) - 2 O(ρ⁻¹ B)` is effective;
* `ρ⁻¹ U` is contained in an affine open `W` of `V` for some nonempty open `U ⊆ Q`.
Then `K_V` is big.

Proof: the discrepancy section (`Geometry.canonicalSpec.discrepancy`) makes
`(K_V + D) - ρ^*(K_Q + B)` effective; `Geometry.Big.pull_small` pulls back bigness; then
`K_V^2 = ρ^*((K_Q + B)^2 - B) · (ρ^* O(B) - 2 D) · ((K_V + D) - ρ^*(K_Q + B))^2`,
`Geometry.Big.mul_eff` and `Geometry.Big.of_pow`. -/
theorem big_canonical_of_branched {k : Type} [Field k] {Q V : Scheme.{0}}
    {q : Q ⟶ Sp k} (ρ : V ⟶ Q) [Smooth q]
    [IrreducibleSpace Q] [CompactSpace Q] [QuasiSeparatedSpace Q] [IrreducibleSpace V]
    [IsDominant ρ] {B : Set Q}
    (hB : NC q B) (hV : SNC (ρ ≫ q) (ρ ⁻¹' B)) (het : ∃ y : V, ρ.EtaleAt y)
    (hbranch : Geometry.Eff (ρ.lineMap (boundaryLine B) / boundaryLine (ρ ⁻¹' B) ^ 2))
    (hbig : Geometry.Big (logCanonical q B ^ 2 / boundaryLine B))
    {U : Q.Opens} {W : V.Opens} (hU : genericPoint Q ∈ U) (hW : IsAffineOpen W)
    (hle : ρ ⁻¹ᵁ U ≤ W) :
    Geometry.Big (canonical (ρ ≫ q)) := by
  have hsm : Smooth (ρ ≫ q) := hV.smooth
  obtain ⟨s, hs, hu⟩ := canonicalSpec.discrepancy ρ hB hV (constRdim q) (constRdim (ρ ≫ q))
  obtain ⟨y, hy⟩ := het
  have heff : Geometry.Eff (logCanonical (ρ ≫ q) (ρ ⁻¹' B) / ρ.lineMap (logCanonical q B)) :=
    ⟨s, hs, y, hu y hy⟩
  have hpull : Geometry.Big (ρ.lineMap (logCanonical q B ^ 2 / boundaryLine B)) :=
    hbig.pull_small ρ hU hW hle
  have h3 := (hpull.mul_eff hbranch).mul_eff (heff.pow 2)
  have key : ρ.lineMap (logCanonical q B ^ 2 / boundaryLine B) *
      (ρ.lineMap (boundaryLine B) / boundaryLine (ρ ⁻¹' B) ^ 2) *
      (logCanonical (ρ ≫ q) (ρ ⁻¹' B) / ρ.lineMap (logCanonical q B)) ^ 2 =
      canonical (ρ ≫ q) ^ 2 := by
    simp only [logCanonical, map_pow, map_mul, map_inv, div_eq_mul_inv]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_pow]
    abel
  rw [key] at h3
  exact h3.of_pow two_pos

/-- The branch condition from a stalkwise statement: if at every point of `V` the pulled-back
local equation of `B` is a unit times a square, then `ρ^* O(B) - 2 O(ρ⁻¹ B)` is effective.

Proof: the stalks of the ideal of the reduced preimage are radical, so the square root lies in
that ideal, which is principal; `Geometry.Cuts.exists_quotient` then produces the section, a unit
off `ρ⁻¹ B`. -/
theorem eff_branch_of_stalk_square {k : Type} [Field k] {V Q : Scheme.{0}}
    (ρ : V ⟶ Q) (q : Q ⟶ Sp k) [Nonempty V] {B : Set Q}
    (hB : NC q B) (hD : SNC (ρ ≫ q) (ρ ⁻¹' B))
    (hsq : ∀ y : V, ∃ a : V.Os y, Associated (ρ.rawMap (boundarySection B) y) (a ^ 2)) :
    Geometry.Eff (ρ.lineMap (boundaryLine B) / boundaryLine (ρ ⁻¹' B) ^ 2) := by
  have hcB := hB.isCartier
  have hcD := hD.isCartier
  have cB := (cuts_boundary hcB).comap ρ
  have cD := (cuts_boundary hcD).pow 2
  have hrad : ∀ y, ((boundaryIdeal (ρ ⁻¹' B)).stalk y).IsRadical := by
    intro y
    have e : boundaryIdeal (ρ ⁻¹' B) = (boundaryIdeal (ρ ⁻¹' B)).radical := by
      rw [boundaryIdeal_of_isClosed hD.isClosed, ← vanishingIdeal_support]
      exact ((gc (X := V)).u_l_u_eq_u _).symm
    rw [e, stalk_radical]
    exact Ideal.radical_isRadical _
  have hle1 : (boundaryIdeal B).comap ρ ≤ boundaryIdeal (ρ ⁻¹' B) :=
    le_boundaryIdeal_iff.mpr fun y hy => (mem_support_comap _ _ _).mpr
      ((mem_support_boundaryIdeal hB.isClosed).mpr hy)
  have hle : (boundaryIdeal B).comap ρ ≤ boundaryIdeal (ρ ⁻¹' B) ^ 2 := by
    rw [le_iff_stalk]
    intro y
    rw [cB.stalk, stalk_pow, Ideal.span_singleton_le_iff_mem]
    obtain ⟨a, u, hu⟩ := hsq y
    have h1 : ρ.rawMap (boundarySection B) y ∈ (boundaryIdeal (ρ ⁻¹' B)).stalk y :=
      stalk_mono hle1 y (cB.stalk y ▸ Ideal.mem_span_singleton_self _)
    have h2 : a ^ 2 ∈ (boundaryIdeal (ρ ⁻¹' B)).stalk y := hu ▸ Ideal.mul_mem_right _ _ h1
    have h3 : a ∈ (boundaryIdeal (ρ ⁻¹' B)).stalk y := hrad y ⟨2, h2⟩
    have h4 : ρ.rawMap (boundarySection B) y = a ^ 2 * ↑u⁻¹ := by
      rw [← hu, Units.mul_inv_cancel_right]
    rw [h4]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h3 2)
  obtain ⟨t, hr, -, ht⟩ := cD.exists_quotient cB (hcD.pow 2) hle
  obtain ⟨y, hy⟩ := hD.dense_compl.nonempty
  refine ⟨t, hr, y, (ht y).mpr ?_⟩
  have e1 : (boundaryIdeal (ρ ⁻¹' B)).stalk y = ⊤ := by
    by_contra h
    exact hy ((mem_support_boundaryIdeal hD.isClosed).mp ((mem_support_iff_stalk_ne_top _).mpr h))
  have e2 : ((boundaryIdeal B).comap ρ).stalk y = ⊤ := by
    by_contra h
    exact hy ((mem_support_boundaryIdeal hB.isClosed).mp
      ((mem_support_comap _ _ _).mp ((mem_support_iff_stalk_ne_top _).mpr h)))
  rw [e2, stalk_pow, e1, Ideal.top_pow]

/-- Normality of a smooth variety: an element of a local ring that is a square in the
function field is a square in the local ring. -/
theorem exists_sq_of_fn_sq {k : Type} [Field k] {V : Scheme.{0}} (π : V ⟶ Sp k) [Smooth π]
    [IsIntegral V] (y : V) (b : V.Os y) (h : V.Fn) (hb : V.toFn y b = h ^ 2) :
    ∃ a : V.Os y, b = a ^ 2 := by
  have := normal_of_smooth π y
  have hint : IsIntegral (V.Os y) h := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C b, Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      Scheme.algebraMap_fn, hb, sub_self]
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨a, V.toFn_injective y ?_⟩
  rw [map_pow, hb, ← ha, Scheme.algebraMap_fn]

end Pair

end
end JSP196
