module

-- Ported to the Lean 4.35 module system.

public import JSP196.Boundary

@[expose] public section

namespace JSP196

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta
open scoped TensorProduct

noncomputable section

/-! ## Helpers for `Aff.isDominant_toQ`: the affine plane chart of `Q`

Public declarations (all in `namespace JSP196.LeafDominant`): `plane`, `isOpenImmersion_plane`,
`range_plane`, `isDominant_plane`, `toQ_eq_map_plane`, `surjective_toPlane`. -/

namespace LeafDominant

section Plane

variable (k : Type) [Field k]

/-- The affine plane chart `(Z, W) : Sp k[Z, W] ⟶ Q = P¹ × P¹`. -/
def plane : Sp (MvPolynomial (Fin 2) k) ⟶ Q k :=
  pullback.lift
    (ProjectiveLine.mk 0 (Sp.map (MvPolynomial.C : k →+* MvPolynomial (Fin 2) k))
      (Sp.global (MvPolynomial.X 0)))
    (ProjectiveLine.mk 0 (Sp.map (MvPolynomial.C : k →+* MvPolynomial (Fin 2) k))
      (Sp.global (MvPolynomial.X 1))) (by simp)

/-- The product of two affine lines over `k`. -/
abbrev PP : Scheme.{0} :=
  pullback (Sp.map (Polynomial.C : k →+* Polynomial k)) (Sp.map (Polynomial.C : k →+* Polynomial k))

/-- `Sp k[Z, W] ⟶ Sp k[t] ×ₖ Sp k[t]`. -/
def toPP : Sp (MvPolynomial (Fin 2) k) ⟶ PP k :=
  pullback.lift
    (Sp.homPoly (Sp.map (MvPolynomial.C : k →+* MvPolynomial (Fin 2) k))
      (Sp.global (MvPolynomial.X 0)))
    (Sp.homPoly (Sp.map (MvPolynomial.C : k →+* MvPolynomial (Fin 2) k))
      (Sp.global (MvPolynomial.X 1))) (by simp)

/-- The inverse `Sp k[t] ×ₖ Sp k[t] ⟶ Sp k[Z, W]`. -/
def ofPP : PP k ⟶ Sp (MvPolynomial (Fin 2) k) :=
  Sp.adj.symm (MvPolynomial.eval₂Hom
    (Sp.adj (pullback.fst _ _ ≫ Sp.map (Polynomial.C : k →+* Polynomial k)))
    ![(pullback.fst _ _ : PP k ⟶ _).appTop (Sp.global Polynomial.X),
      (pullback.snd _ _ : PP k ⟶ _).appTop (Sp.global Polynomial.X)])

theorem ofPP_C : ofPP k ≫ Sp.map (MvPolynomial.C : k →+* MvPolynomial (Fin 2) k) =
    pullback.fst _ _ ≫ Sp.map (Polynomial.C : k →+* Polynomial k) := by
  apply Sp.adj.injective
  ext a
  rw [Sp.adj_comp_map, ofPP, Equiv.apply_symm_apply]
  exact MvPolynomial.eval₂_C ..

theorem ofPP_X (i : Fin 2) : (ofPP k).appTop (Sp.global (MvPolynomial.X i)) =
    ![(pullback.fst _ _ : PP k ⟶ _).appTop (Sp.global Polynomial.X),
      (pullback.snd _ _ : PP k ⟶ _).appTop (Sp.global Polynomial.X)] i := by
  rw [ofPP, Sp.adj_symm_appTop]
  exact MvPolynomial.eval₂_X ..

theorem toPP_ofPP : toPP k ≫ ofPP k = 𝟙 _ := by
  apply Sp.adj.injective
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · rw [← Sp.adj_comp_map, Category.assoc, ofPP_C, toPP, pullback.lift_fst_assoc, Sp.homPoly_C,
      Sp.adj_map, Sp.adj_id]
  · rw [Sp.adj_apply, Scheme.Hom.comp_appTop_apply, ofPP_X, Sp.adj_id]
    fin_cases i
    · change (toPP k).appTop ((pullback.fst _ _ : PP k ⟶ _).appTop _) = _
      rw [← Scheme.Hom.comp_appTop_apply, toPP, pullback.lift_fst, Sp.homPoly_appTop_X]
      rfl
    · change (toPP k).appTop ((pullback.snd _ _ : PP k ⟶ _).appTop _) = _
      rw [← Scheme.Hom.comp_appTop_apply, toPP, pullback.lift_snd, Sp.homPoly_appTop_X]
      rfl

theorem ofPP_toPP : ofPP k ≫ toPP k = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, toPP, pullback.lift_fst, Category.id_comp]
    apply Sp.hom_poly_ext
    · rw [Category.assoc, Sp.homPoly_C, ofPP_C]
    · rw [Scheme.Hom.comp_appTop_apply, Sp.homPoly_appTop_X, ofPP_X]
      rfl
  · rw [Category.assoc, toPP, pullback.lift_snd, Category.id_comp]
    apply Sp.hom_poly_ext
    · rw [Category.assoc, Sp.homPoly_C, ofPP_C, pullback.condition]
    · rw [Scheme.Hom.comp_appTop_apply, Sp.homPoly_appTop_X, ofPP_X]
      rfl

instance : IsIso (toPP k) := ⟨ofPP k, toPP_ofPP k, ofPP_toPP k⟩

/-- The open immersion `Sp k[t] ×ₖ Sp k[t] ⟶ P¹ ×ₖ P¹`. -/
def ppToQ : PP k ⟶ Q k :=
  pullback.map _ _ _ _ (ProjectiveLine.ofPoly k 0) (ProjectiveLine.ofPoly k 0) (𝟙 (Sp k))
    (by simp) (by simp)

instance : IsOpenImmersion (ppToQ k) := by unfold ppToQ; infer_instance

theorem plane_eq : plane k = toPP k ≫ ppToQ k := by
  apply pullback.hom_ext
  · rw [plane, pullback.lift_fst, Category.assoc, ppToQ, pullback.lift_fst, toPP,
      pullback.lift_fst_assoc, ProjectiveLine.homPoly_ofPoly]
  · rw [plane, pullback.lift_snd, Category.assoc, ppToQ, pullback.lift_snd, toPP,
      pullback.lift_snd_assoc, ProjectiveLine.homPoly_ofPoly]

/-- The affine plane `Sp k[Z, W]` is an open subscheme of `Q = P¹ × P¹`. -/
instance isOpenImmersion_plane : IsOpenImmersion (plane k) := by
  rw [plane_eq]; infer_instance

/-- The image of the affine plane in `Q` is the locus where both coordinates are finite. -/
theorem range_plane : Set.range (plane k) =
    (pullback.fst _ _ : Q k ⟶ ProjectiveLine (Sp k)) ⁻¹' (ProjectiveLine.chart (Sp k) 0) ∩
      (pullback.snd _ _ : Q k ⟶ ProjectiveLine (Sp k)) ⁻¹' (ProjectiveLine.chart (Sp k) 0) := by
  rw [plane_eq, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp, Set.range_eq_univ.mpr (toPP k).surjective, Set.image_univ,
    ppToQ, Scheme.Pullback.range_map, ProjectiveLine.range_ofPoly]

/-- The affine plane is dense in `Q` (`Q` is irreducible). -/
instance isDominant_plane : IsDominant (plane k) := by
  refine ⟨(IsOpen.dense (plane k).isOpenEmbedding.isOpen_range ?_)⟩
  exact Set.range_nonempty _

end Plane

section Pair

variable {K : Type} [Field K] (f g : Polynomial K)

/-- The projection `(z, w)` of the affine surface factors through the affine plane chart of `Q`:
it is `Spec` of the inclusion `k[Z, W] → k[Z, W][U] / (U ^ 2 - f(Z) g(W))` followed by the open
immersion `LeafDominant.plane`. -/
theorem toQ_eq_map_plane :
    Aff.toQ f g = Sp.map (AdjoinRoot.of (surfEq f g)) ≫ plane K := by
  have h : Sp.map (AdjoinRoot.of (surfEq f g)) ≫
      Sp.map (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) = Aff.π f g := by
    rw [← Sp.map_comp]; rfl
  apply pullback.hom_ext
  · rw [Aff.toQ, pullback.lift_fst, Category.assoc, plane, pullback.lift_fst,
      ProjectiveLine.comp_mk, h, Sp.appTop_map_global]
    rfl
  · rw [Aff.toQ, pullback.lift_snd, Category.assoc, plane, pullback.lift_snd,
      ProjectiveLine.comp_mk, h, Sp.appTop_map_global]
    rfl

/-- `Spec A ⟶ Spec k[Z, W]` is surjective: `A` is integral over `k[Z, W]` and contains it. -/
instance surjective_toPlane : Surjective (Sp.map (AdjoinRoot.of (surfEq f g))) := by
  have := (surfEq_monic f g).finite_adjoinRoot
  have hinj : Function.Injective (AdjoinRoot.of (surfEq f g)) :=
    AdjoinRoot.of.injective_of_degree_ne_zero (by
      rw [Polynomial.degree_eq_natDegree (surfEq_monic f g).ne_zero, surfEq_natDegree]; norm_num)
  have : FaithfulSMul (MvPolynomial (Fin 2) K) (SurfRing f g) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  exact ⟨Algebra.IsIntegral.comap_surjective (MvPolynomial (Fin 2) K) (SurfRing f g)⟩

end Pair

end LeafDominant

section Pair

open Geometry Scheme.IdealSheafData

variable {K : Type} [Field K] (f g : Polynomial K)

/-- The projection `(z, w)` from the affine surface to `Q` has dense
image (no hypothesis on `f`, `g`).

Meaning: `Spec A ⟶ Spec k[Z, W]` is surjective because `A` is finite free of rank two over
`k[Z, W]`, and the affine plane is dense in `P¹ × P¹`.

Outline (the Lean proof below may differ in detail): `Aff.toQ` factors as `Spec A ⟶ Sp k[Z, W] ≅ Sp k[t] ×ₖ Sp k[t] ⟶ Q`
(`ProjectiveLine.homPoly_ofPoly`, `ProjectiveLine.ofPoly`, `pullbackSpecIso`); the first map is
surjective (`AdjoinRoot.powerBasis'`, `Polynomial.Monic.finite_adjoinRoot`,
`Algebra.IsIntegral.comap_surjective` for an injective integral ring map), the last is an open
immersion (`Scheme.pullback_map_isOpenImmersion`) with dense range since `Q K` is irreducible
(instance from `OAI/NumberTheory/Transcendence/Geo/Proj/Dimension.lean` and
`GeometricallyIrreducible`), and its range is nonempty. -/
theorem Aff.isDominant_toQ : IsDominant (Aff.toQ f g) := by
  rw [LeafDominant.toQ_eq_map_plane]
  infer_instance

end Pair

end
end JSP196
