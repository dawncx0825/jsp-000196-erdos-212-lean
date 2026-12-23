module

-- Ported to the Lean 4.35 module system.

public import JSP196.LeafDominant

@[expose] public section

namespace JSP196

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta
open scoped TensorProduct

noncomputable section

/-! ### Helpers for `Surf.preimage_good_subset_chart`: the affine plane inside `Q` -/

namespace LeafChart

variable {K : Type} [Field K] (f g : Polynomial K)

/-- The affine plane `𝔸¹ ×ₖ 𝔸¹`, as the fibre product of two copies of `Sp K[t]`. -/
abbrev Plane (K : Type) [Field K] : Scheme.{0} :=
  pullback (Sp.map (Polynomial.C : K →+* Polynomial K))
    (Sp.map (Polynomial.C : K →+* Polynomial K))

/-- The open immersion of the affine plane in `Q = P¹ × P¹` (product of the two charts
`ProjectiveLine.ofPoly K 0`). -/
def planeι (K : Type) [Field K] : Plane K ⟶ Q K :=
  pullback.map _ _ _ _ (ProjectiveLine.ofPoly K 0) (ProjectiveLine.ofPoly K 0) (𝟙 _)
    (by simp) (by simp)

instance isOpenImmersion_planeι : IsOpenImmersion (planeι K) := by
  unfold planeι
  infer_instance

/-- The finite points with `f(z) g(w) ≠ 0` lie in the affine plane. -/
theorem good_subset_range_planeι : (Q.good f g : Set (Q K)) ⊆ Set.range (planeι K) := by
  rw [planeι, Scheme.Pullback.range_map]
  rintro x ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨a, -, ha⟩ := h1
    exact ⟨a, ha⟩
  · obtain ⟨a, -, ha⟩ := h2
    exact ⟨a, ha⟩

/-- The projection `(z, w)` from the affine surface to the affine plane. -/
def toPlane : Aff f g ⟶ Plane K :=
  pullback.lift (Sp.homPoly (Aff.π f g) (Sp.global (SurfRing.z f g)))
    (Sp.homPoly (Aff.π f g) (Sp.global (SurfRing.w f g))) (by simp)

theorem toPlane_planeι : toPlane f g ≫ planeι K = Aff.toQ f g := by
  apply pullback.hom_ext
  · rw [toPlane, planeι, Aff.toQ, Category.assoc, pullback.lift_fst, pullback.lift_fst,
      pullback.lift_fst_assoc, ProjectiveLine.homPoly_ofPoly]
  · rw [toPlane, planeι, Aff.toQ, Category.assoc, pullback.lift_snd, pullback.lift_snd,
      pullback.lift_snd_assoc, ProjectiveLine.homPoly_ofPoly]

/-- The ring map `K[Z, W] → Γ(𝔸¹ ×ₖ 𝔸¹)` sending `Z`, `W` to the two coordinates. -/
def planeHom (K : Type) [Field K] : MvPolynomial (Fin 2) K →+* Γ(Plane K, ⊤) :=
  MvPolynomial.eval₂Hom
    (Sp.adj (pullback.fst _ _ ≫ Sp.map (Polynomial.C : K →+* Polynomial K) : Plane K ⟶ Sp K))
    ![(pullback.fst _ _ : Plane K ⟶ _).appTop (Sp.global Polynomial.X),
      (pullback.snd _ _ : Plane K ⟶ _).appTop (Sp.global Polynomial.X)]

/-- On global sections, `toPlane` restricted to `K[Z, W]` is the structure map
`K[Z, W] → SurfRing f g`. -/
theorem toPlane_appTop_comp :
    (toPlane f g).appTop.hom.comp (planeHom K) =
      (Sp.global : SurfRing f g ≃+* _).toRingHom.comp (AdjoinRoot.of (surfEq f g)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, RingHom.comp_apply, planeHom, MvPolynomial.eval₂Hom_C]
    change (toPlane f g).appTop (Sp.adj _ c) = _
    rw [← Sp.adj_comp, toPlane, pullback.lift_fst_assoc, Sp.homPoly_C, Aff.π, Sp.adj_map]
    rfl
  · intro i
    rw [RingHom.comp_apply, RingHom.comp_apply, planeHom, MvPolynomial.eval₂Hom_X']
    change (toPlane f g).appTop _ = _
    fin_cases i
    · change (toPlane f g).appTop ((pullback.fst _ _ : Plane K ⟶ _).appTop _) = _
      rw [← Scheme.Hom.comp_appTop_apply, toPlane, pullback.lift_fst, Sp.homPoly_appTop_X]
      rfl
    · change (toPlane f g).appTop ((pullback.snd _ _ : Plane K ⟶ _).appTop _) = _
      rw [← Scheme.Hom.comp_appTop_apply, toPlane, pullback.lift_snd, Sp.homPoly_appTop_X]
      rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- The affine surface is finite over the affine plane: `SurfRing f g` is a finite module over
`K[Z, W]` because `U ^ 2 - f(Z) g(W)` is monic. -/
instance isFinite_toPlane : IsFinite (toPlane f g) := by
  rw [HasAffineProperty.iff_of_isAffine (P := @IsFinite)]
  refine ⟨inferInstance, RingHom.Finite.of_comp_finite (f := planeHom K) ?_⟩
  rw [toPlane_appTop_comp]
  have := (surfEq_monic f g).finite_adjoinRoot
  exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ Sp.global.surjective)
    (RingHom.finite_algebraMap.mpr this)

end LeafChart

section Pair

open Geometry Scheme.IdealSheafData

variable {K : Type} [Field K] (f g : Polynomial K)

/-- Over the finite points `(z, w)` with `f(z) g(w) ≠ 0` the projective
surface has no points outside the affine chart (no hypothesis on `f`, `g`; the same holds over
the whole affine plane).

Meaning: the affine surface is finite over the affine plane, hence closed in `𝔸² × P¹`, so the
closure in `P¹ × P¹ × P¹` adds no point over `𝔸²` (nothing at `u = ∞`).

Proof: let `W = Surf ×_Q 𝔸²` (fibre product along `Surf.ρ` and the open immersion
`LeafChart.planeι` of the affine plane), an open subscheme of `Surf` that is separated over
`𝔸²`. The chart lifts to `c : Aff ⟶ W`, a morphism over the affine plane from a scheme finite
over it (`Polynomial.Monic.finite_adjoinRoot`), hence finite (`IsFinite.of_comp`) with closed
range; the range is dense (`IsDominant (Surf.chart f g)`), so `c` is surjective. Does not use
`Aff.isImmersion_toAmb`. -/
theorem Surf.preimage_good_subset_chart :
    (Surf.ρ f g ⁻¹ᵁ Q.good f g : Set (Surf f g)) ⊆ Set.range (Surf.chart f g) := by
  have hsep : IsSeparated (Surf.ρ f g) := by
    unfold Surf.ρ
    infer_instance
  let c : Aff f g ⟶ pullback (Surf.ρ f g) (LeafChart.planeι K) :=
    pullback.lift (Surf.chart f g) (LeafChart.toPlane f g)
      (by rw [Surf.chart_ρ, LeafChart.toPlane_planeι])
  have hc1 : c ≫ pullback.fst _ _ = Surf.chart f g := pullback.lift_fst _ _ _
  have hc2 : c ≫ pullback.snd _ _ = LeafChart.toPlane f g := pullback.lift_snd _ _ _
  have : IsFinite (c ≫ pullback.snd (Surf.ρ f g) (LeafChart.planeι K)) := by
    rw [hc2]; infer_instance
  have : IsFinite c := IsFinite.of_comp c (pullback.snd (Surf.ρ f g) (LeafChart.planeι K))
  have : IsDominant (c ≫ pullback.fst (Surf.ρ f g) (LeafChart.planeι K)) := by
    rw [hc1]; infer_instance
  have : IsDominant c :=
    IsDominant.of_comp_of_isOpenImmersion c (pullback.fst (Surf.ρ f g) (LeafChart.planeι K))
  have := surjective_of_isDominant_of_isClosed_range c c.isClosedMap.isClosed_range
  intro x hx
  have hx' : x ∈ Set.range (pullback.fst (Surf.ρ f g) (LeafChart.planeι K)) := by
    rw [Scheme.Pullback.range_fst]
    exact LeafChart.good_subset_range_planeι f g hx
  obtain ⟨p, rfl⟩ := hx'
  obtain ⟨y, rfl⟩ := c.surjective p
  exact ⟨y, by rw [← hc1]; rfl⟩

end Pair

end
end JSP196
