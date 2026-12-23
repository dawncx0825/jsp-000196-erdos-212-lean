module

-- Ported to the Lean 4.35 module system.

public import Mathlib.RingTheory.Etale.StandardEtale
public import JSP196.Affine

@[expose] public section

namespace JSP196

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta
open scoped TensorProduct

noncomputable section

/-! ### Helpers for `Aff.etaleAt_toQ`

`Aff.toQ` factors as `Spec A ⟶ Sp K[Z, W] ⟶ Q`, where the second map `planeToQ` is an open
immersion (the affine plane is the fibre product of two affine lines, and each affine line is
a chart of `P¹`); the preimage of `Q.good` is the basic open set of `P = f(Z) g(W)`, and
`A[1/P]` is a standard étale algebra over `K[Z, W]`. -/

namespace LeafEtale

variable (K : Type) [Field K]

/-- The `i`-th coordinate projection of the affine plane. -/
def planeCoord (i : Fin 2) : Sp (MvPolynomial (Fin 2) K) ⟶ Sp (Polynomial K) :=
  Sp.map (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i))

theorem planeCoord_C (i : Fin 2) :
    planeCoord K i ≫ Sp.map Polynomial.C = Sp.map MvPolynomial.C := by
  rw [planeCoord, ← Sp.map_comp]
  congr 1
  ext a
  simp

theorem planeCoord_appTop_X (i : Fin 2) :
    (planeCoord K i).appTop (Sp.global Polynomial.X) = Sp.global (MvPolynomial.X i) := by
  rw [planeCoord, Sp.appTop_map_global]
  simp

/-- The fibre product of two affine lines. -/
abbrev LineProd : Scheme.{0} :=
  pullback (Sp.map (Polynomial.C : K →+* Polynomial K))
    (Sp.map (Polynomial.C : K →+* Polynomial K))

abbrev LineProd.fst : LineProd K ⟶ Sp (Polynomial K) := pullback.fst _ _
abbrev LineProd.snd : LineProd K ⟶ Sp (Polynomial K) := pullback.snd _ _

/-- The affine plane as the fibre product of two affine lines. -/
def planeToProd : Sp (MvPolynomial (Fin 2) K) ⟶ LineProd K :=
  pullback.lift (planeCoord K 0) (planeCoord K 1) (by rw [planeCoord_C, planeCoord_C])

/-- Inverse of `planeToProd`. -/
def prodToPlane : LineProd K ⟶ Sp (MvPolynomial (Fin 2) K) :=
  Sp.adj.symm (MvPolynomial.eval₂Hom (Sp.adj (LineProd.fst K ≫ Sp.map Polynomial.C))
    ![(LineProd.fst K).appTop (Sp.global Polynomial.X),
      (LineProd.snd K).appTop (Sp.global Polynomial.X)])

theorem prodToPlane_C :
    prodToPlane K ≫ Sp.map MvPolynomial.C = LineProd.fst K ≫ Sp.map Polynomial.C := by
  apply Sp.adj.injective
  ext r
  rw [Sp.adj_comp_map, prodToPlane, Equiv.apply_symm_apply]
  simp

theorem prodToPlane_appTop_X (i : Fin 2) :
    (prodToPlane K).appTop (Sp.global (MvPolynomial.X i)) =
      ![(LineProd.fst K).appTop (Sp.global Polynomial.X),
      (LineProd.snd K).appTop (Sp.global Polynomial.X)] i := by
  rw [prodToPlane, Sp.adj_symm_appTop]
  simp

@[reassoc (attr := simp)]
theorem planeToProd_fst : planeToProd K ≫ pullback.fst _ _ = planeCoord K 0 :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem planeToProd_snd : planeToProd K ≫ pullback.snd _ _ = planeCoord K 1 :=
  pullback.lift_snd _ _ _

instance : IsIso (planeToProd K) := by
  refine ⟨prodToPlane K, ?_, ?_⟩
  · apply Sp.adj.injective
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · rw [Sp.adj_comp, ← Sp.adj_comp_map, prodToPlane_C, ← Sp.adj_comp,
        planeToProd_fst_assoc, planeCoord_C, Sp.adj_map, Sp.adj_id]
    · rw [Sp.adj_comp, Sp.adj_apply, prodToPlane_appTop_X, Sp.adj_id]
      fin_cases i
      · change (planeToProd K).appTop ((LineProd.fst K).appTop _) = _
        rw [← Scheme.Hom.comp_appTop_apply, planeToProd_fst, planeCoord_appTop_X]
        rfl
      · change (planeToProd K).appTop ((LineProd.snd K).appTop _) = _
        rw [← Scheme.Hom.comp_appTop_apply, planeToProd_snd, planeCoord_appTop_X]
        rfl
  · apply pullback.hom_ext
    · apply Sp.hom_poly_ext
      · rw [Category.assoc, Category.assoc, planeToProd_fst_assoc, planeCoord_C,
          prodToPlane_C, Category.id_comp]
      · rw [Category.assoc, planeToProd_fst, Scheme.Hom.comp_appTop_apply,
          planeCoord_appTop_X, prodToPlane_appTop_X, Category.id_comp]
        rfl
    · apply Sp.hom_poly_ext
      · rw [Category.assoc, Category.assoc, planeToProd_snd_assoc, planeCoord_C,
          prodToPlane_C, Category.id_comp, pullback.condition]
      · rw [Category.assoc, planeToProd_snd, Scheme.Hom.comp_appTop_apply,
          planeCoord_appTop_X, prodToPlane_appTop_X, Category.id_comp]
        rfl

/-- The affine plane as an open subscheme of `P¹ × P¹`. -/
def planeToQ : Sp (MvPolynomial (Fin 2) K) ⟶ Q K :=
  planeToProd K ≫ pullback.map _ _ _ _ (ProjectiveLine.ofPoly K 0) (ProjectiveLine.ofPoly K 0)
    (𝟙 _) (by simp) (by simp)

instance : IsOpenImmersion (planeToQ K) := by
  unfold planeToQ
  infer_instance

@[reassoc (attr := simp)]
theorem planeToQ_fst :
    planeToQ K ≫ pullback.fst _ _ = planeCoord K 0 ≫ ProjectiveLine.ofPoly K 0 := by
  rw [planeToQ, Category.assoc, pullback.lift_fst, planeToProd_fst_assoc]

@[reassoc (attr := simp)]
theorem planeToQ_snd :
    planeToQ K ≫ pullback.snd _ _ = planeCoord K 1 ≫ ProjectiveLine.ofPoly K 0 := by
  rw [planeToQ, Category.assoc, pullback.lift_snd, planeToProd_snd_assoc]

variable {K}

/-- `Aff.toQ` factors through the affine plane. -/
theorem toQ_eq (f g : Polynomial K) :
    Aff.toQ f g = Sp.map (AdjoinRoot.of (surfEq f g)) ≫ planeToQ K := by
  have key : ∀ i : Fin 2, Sp.map (AdjoinRoot.of (surfEq f g)) ≫ planeCoord K i ≫
      ProjectiveLine.ofPoly K 0 =
        ProjectiveLine.mk 0 (Aff.π f g) (Sp.global (AdjoinRoot.of _ (MvPolynomial.X i))) := by
    intro i
    rw [planeCoord, ← Sp.map_comp_assoc, ProjectiveLine.map_comp_ofPoly, Aff.π]
    congr 2
    · ext a
      simp only [RingHom.coe_comp, Polynomial.coe_eval₂RingHom, Function.comp_apply,
        Polynomial.eval₂_C]
      rfl
    · simp only [RingHom.coe_comp, Polynomial.coe_eval₂RingHom, Function.comp_apply,
        Polynomial.eval₂_X]
  unfold Aff.toQ
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, planeToQ_fst, key]
    rfl
  · rw [pullback.lift_snd, Category.assoc, planeToQ_snd, key]
    rfl

/-- The preimage of `Q.good` in the affine surface is the basic open set of
`P = f(Z) g(W)`. -/
theorem preimage_good (f g : Polynomial K) :
    Aff.toQ f g ⁻¹ᵁ Q.good f g =
      (Aff f g).basicOpen (Sp.global (AdjoinRoot.of (surfEq f g) (surfPoly f g))) := by
  have key : ∀ (p : Polynomial K) (i : Fin 2),
      (Sp.map (AdjoinRoot.of (surfEq f g)) ≫ planeCoord K i ≫ ProjectiveLine.ofPoly K 0) ⁻¹ᵁ
          P1.nonzeros p =
        (Aff f g).basicOpen (Sp.global (AdjoinRoot.of (surfEq f g)
          (Polynomial.aeval (MvPolynomial.X i) p))) := by
    intro p i
    rw [← Category.assoc, Scheme.Hom.comp_preimage, P1.nonzeros, Scheme.Hom.preimage_image_eq,
      Scheme.Hom.preimage_basicOpen_top, Scheme.Hom.comp_appTop_apply, planeCoord,
      Sp.appTop_map_global, Sp.appTop_map_global]
    rfl
  rw [surfPoly, map_mul, map_mul, Scheme.basicOpen_mul, ← key, ← key, Q.good,
    Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, toQ_eq,
    Category.assoc, Category.assoc, planeToQ_fst, planeToQ_snd]

variable (f g : Polynomial K)

/-- The standard étale pair `(U ^ 2 - P, P)`: the derivative `2 U` is invertible where `P` is,
because `2 U * (U / 2) - (U ^ 2 - P) = P` (this is where the characteristic enters). -/
def stdPair [CharZero K] : StandardEtalePair (MvPolynomial (Fin 2) K) where
  f := surfEq f g
  monic_f := surfEq_monic f g
  g := Polynomial.C (surfPoly f g)
  cond := by
    refine ⟨Polynomial.C (MvPolynomial.C (2⁻¹ : K)) * Polynomial.X, -1, 1, ?_⟩
    have h2 : Polynomial.C (2 : MvPolynomial (Fin 2) K) *
        Polynomial.C (MvPolynomial.C (2⁻¹ : K)) = 1 := by
      rw [← Polynomial.C_mul, show (2 : MvPolynomial (Fin 2) K) = MvPolynomial.C 2 from
        (map_ofNat MvPolynomial.C 2).symm, ← MvPolynomial.C_mul, mul_inv_cancel₀ two_ne_zero,
        MvPolynomial.C_1, Polynomial.C_1]
    simp only [surfEq, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_C]
    push_cast
    linear_combination (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 2) K)) * h2

/-- `A[1/P]` is étale over `K[Z, W]`. -/
theorem etale_away [CharZero K] :
    Algebra.Etale (MvPolynomial (Fin 2) K)
      (Localization.Away (AdjoinRoot.of (surfEq f g) (surfPoly f g))) :=
  Algebra.Etale.of_equiv (stdPair f g).equivAwayAdjoinRoot

/-- The basic open set of `P` in the affine surface. -/
abbrev awayMap : Sp (Localization.Away (AdjoinRoot.of (surfEq f g) (surfPoly f g))) ⟶ Aff f g :=
  Sp.map (algebraMap _ _)

instance : IsOpenImmersion (awayMap f g) :=
  inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (SurfRing f g)
    (Localization.Away (AdjoinRoot.of (surfEq f g) (surfPoly f g)))))))

theorem etale_awayMap_toQ [CharZero K] :
    AlgebraicGeometry.Etale (awayMap f g ≫ Aff.toQ f g) := by
  have h1 : awayMap f g ≫ Sp.map (AdjoinRoot.of (surfEq f g)) =
      Sp.map (algebraMap (MvPolynomial (Fin 2) K)
        (Localization.Away (AdjoinRoot.of (surfEq f g) (surfPoly f g)))) := by
    rw [awayMap, ← Sp.map_comp]
    rfl
  have h2 : AlgebraicGeometry.Etale (Sp.map (algebraMap (MvPolynomial (Fin 2) K)
        (Localization.Away (AdjoinRoot.of (surfEq f g) (surfPoly f g))))) :=
    (Sp.etale_map_iff _).mpr (RingHom.etale_algebraMap.mpr (etale_away f g))
  rw [toQ_eq, ← Category.assoc, h1]
  infer_instance

theorem opensRange_awayMap :
    (awayMap f g).opensRange =
      (Aff f g).basicOpen (Sp.global (AdjoinRoot.of (surfEq f g) (surfPoly f g))) :=
  (Scheme.Hom.opensRange_localizationAway (R := .of (SurfRing f g))
    (AdjoinRoot.of (surfEq f g) (surfPoly f g))).trans (basicOpen_eq_of_affine _).symm

end LeafEtale

section Pair

open Geometry Scheme.IdealSheafData

variable {K : Type} [Field K] (f g : Polynomial K)

/-- The projection `(z, w)` from the affine surface to `Q` is étale where
`f(z) g(w) ≠ 0` (characteristic different from two).

Meaning: `A[1/P] = k[Z, W][1/P][U] / (U ^ 2 - P)` with `P = f(Z) g(W)` is standard étale over
`k[Z, W][1/P]`, because the derivative `2 U` is a unit (`U ^ 2 = P` is a unit).

Outline (the Lean proof below may differ in detail): factor `Aff.toQ` through the open immersion `Sp k[Z, W] ⟶ Q` as in
`Aff.isDominant_toQ` (`Scheme.Hom.EtaleAt.comp`, `Scheme.Hom.etaleAt` for open immersions,
`OAI/NumberTheory/Transcendence/Geo/Smooth/Basic.lean`), then use
`Scheme.Hom.etale_iff_forall_etaleAt` / `HasRingHomProperty.Spec_iff` and mathlib's standard
étale algebras (`Algebra.IsStandardEtale` / `Algebra.Etale` for
`AdjoinRoot` with invertible derivative, `Mathlib/RingTheory/Etale/StandardEtale.lean`) on the
basic open set of `P`. -/
theorem Aff.etaleAt_toQ [CharZero K] (a : Aff f g) (ha : a ∈ Aff.toQ f g ⁻¹ᵁ Q.good f g) :
    (Aff.toQ f g).EtaleAt a := by
  rw [LeafEtale.preimage_good, ← LeafEtale.opensRange_awayMap] at ha
  obtain ⟨x, rfl⟩ := ha
  have := LeafEtale.etale_awayMap_toQ f g
  exact ((LeafEtale.awayMap f g ≫ Aff.toQ f g).etaleAt x).of_open

end Pair

end
end JSP196
