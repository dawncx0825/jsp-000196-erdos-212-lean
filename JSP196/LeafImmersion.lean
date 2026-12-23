module

-- Ported to the Lean 4.35 module system.

public import JSP196.Base

@[expose] public section

namespace JSP196

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta
open scoped TensorProduct

noncomputable section

/-! Helper declarations for `Aff.isImmersion_toAmb`: the factorization
`Aff ⟶ 𝔸¹ × 𝔸¹ × 𝔸¹ ⟶ P¹ × P¹ × P¹` (closed immersion, then open immersion). -/
namespace LeafImmersion

variable {K : Type} [Field K] (f g : Polynomial K)

/-- `K[X] → SurfRing`, `X ↦ z`. -/
def ζ : Polynomial K →+* SurfRing f g :=
  (Polynomial.aeval (SurfRing.z f g) : Polynomial K →ₐ[K] SurfRing f g).toRingHom

/-- `K[X] → SurfRing`, `X ↦ w`. -/
def ω : Polynomial K →+* SurfRing f g :=
  (Polynomial.aeval (SurfRing.w f g) : Polynomial K →ₐ[K] SurfRing f g).toRingHom

theorem ζ_comp_C : (ζ f g).comp Polynomial.C = algebraMap K (SurfRing f g) := by
  ext a
  simp [ζ]

theorem ω_comp_C : (ω f g).comp Polynomial.C = algebraMap K (SurfRing f g) := by
  ext a
  simp [ω]

theorem ζ_X : ζ f g Polynomial.X = SurfRing.z f g := by simp [ζ]
theorem ω_X : ω f g Polynomial.X = SurfRing.w f g := by simp [ω]

/-- `𝔸¹ ×ₖ 𝔸¹`. -/
abbrev W (K : Type) [Field K] : Scheme.{0} :=
  pullback (Sp.map (Polynomial.C : K →+* Polynomial K)) (Sp.map (Polynomial.C : K →+* Polynomial K))

/-- The open immersion `𝔸¹ × 𝔸¹ ⟶ P¹ × P¹`. -/
def m (K : Type) [Field K] : W K ⟶ Q K :=
  pullback.map _ _ _ _ (ProjectiveLine.ofPoly K 0) (ProjectiveLine.ofPoly K 0) (𝟙 _)
    (by simp) (by simp)

theorem isOpenImmersion_m (K : Type) [Field K] : IsOpenImmersion (m K) := by
  unfold m; infer_instance

/-- `(z, w) : Aff ⟶ 𝔸¹ × 𝔸¹`. -/
def c0 : Aff f g ⟶ W K :=
  pullback.lift (Sp.map (ζ f g)) (Sp.map (ω f g)) (by
    rw [← Sp.map_comp, ← Sp.map_comp, ζ_comp_C, ω_comp_C])

theorem c0_m : c0 f g ≫ m K = Aff.toQ f g := by
  apply pullback.hom_ext
  · rw [Category.assoc, m, pullback.map, pullback.lift_fst, c0, pullback.lift_fst_assoc, Aff.toQ,
      pullback.lift_fst, ProjectiveLine.map_comp_ofPoly, ζ_comp_C, ζ_X]
    rfl
  · rw [Category.assoc, m, pullback.map, pullback.lift_snd, c0, pullback.lift_snd_assoc, Aff.toQ,
      pullback.lift_snd, ProjectiveLine.map_comp_ofPoly, ω_comp_C, ω_X]
    rfl

theorem isOpenImmersion_map_m (K : Type) [Field K] :
    IsOpenImmersion (ProjectiveLine.map (m K)) :=
  have := isOpenImmersion_m K
  MorphismProperty.of_isPullback (ProjectiveLine.isPullback_map (m K)).flip inferInstance

/-- `(z, w, u) : Aff ⟶ 𝔸¹ × 𝔸¹ × 𝔸¹`. -/
def hv : Aff f g ⟶ 𝔸(Unit; W K) :=
  AffineSpace.homOfVector (c0 f g) (fun _ => Sp.global (SurfRing.u f g))

theorem toAmb_eq :
    Aff.toAmb f g = hv f g ≫ ProjectiveLine.ofAffine (W K) 0 ≫ ProjectiveLine.map (m K) := by
  rw [Aff.toAmb, ← c0_m, ← ProjectiveLine.mk_map, ProjectiveLine.mk, hv, Category.assoc]

/-- The elements of `SurfRing` that are pulled back from `𝔸¹ × 𝔸¹ × 𝔸¹`. -/
def Lifts (a : SurfRing f g) : Prop :=
  ∃ s : Γ(𝔸(Unit; W K), ⊤), (hv f g).appTop s = Sp.global a

variable {f g} in
theorem Lifts.add {a b : SurfRing f g} (ha : Lifts f g a) (hb : Lifts f g b) :
    Lifts f g (a + b) := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  exact ⟨s + t, by rw [map_add, map_add, hs, ht]⟩

variable {f g} in
theorem Lifts.mul {a b : SurfRing f g} (ha : Lifts f g a) (hb : Lifts f g b) :
    Lifts f g (a * b) := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  exact ⟨s * t, by rw [map_mul, map_mul, hs, ht]⟩

theorem lifts_u : Lifts f g (SurfRing.u f g) :=
  ⟨AffineSpace.coord (W K) (), AffineSpace.homOfVector_appTop_coord _ _ _⟩

theorem lifts_of_c0 (s : Γ(W K, ⊤)) (a : SurfRing f g)
    (h : (c0 f g).appTop s = Sp.global a) : Lifts f g a := by
  refine ⟨(𝔸(Unit; W K) ↘ W K).appTop s, ?_⟩
  rw [← h, ← Scheme.Hom.comp_appTop_apply, hv, AffineSpace.homOfVector_over]

theorem lifts_ζ (p : Polynomial K) : Lifts f g (ζ f g p) := by
  refine lifts_of_c0 f g ((pullback.fst _ _ : W K ⟶ _).appTop (Sp.global p)) _ ?_
  rw [← Scheme.Hom.comp_appTop_apply, c0, pullback.lift_fst, Sp.appTop_map_global]

theorem lifts_ω (p : Polynomial K) : Lifts f g (ω f g p) := by
  refine lifts_of_c0 f g ((pullback.snd _ _ : W K ⟶ _).appTop (Sp.global p)) _ ?_
  rw [← Scheme.Hom.comp_appTop_apply, c0, pullback.lift_snd, Sp.appTop_map_global]

theorem lifts_of (a : MvPolynomial (Fin 2) K) : Lifts f g (AdjoinRoot.of (surfEq f g) a) := by
  induction a using MvPolynomial.induction_on with
  | C a =>
    have := lifts_ζ f g (Polynomial.C a)
    rwa [← RingHom.comp_apply, ζ_comp_C] at this
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul]
    refine hp.mul ?_
    fin_cases i
    · have := lifts_ζ f g Polynomial.X
      rwa [ζ_X] at this
    · have := lifts_ω f g Polynomial.X
      rwa [ω_X] at this

theorem isClosedImmersion_hv : IsClosedImmersion (hv f g) := by
  refine IsClosedImmersion.of_surjective_of_isAffine _ fun t => ?_
  obtain ⟨a, rfl⟩ := (Sp.global : SurfRing f g ≃+* _).surjective t
  obtain ⟨p, q, rfl⟩ := SurfRing.exists_eq_add_mul_u a
  exact (lifts_of f g p).add ((lifts_of f g q).mul (lifts_u f g))

end LeafImmersion

section Surface

variable {K : Type} [Field K] (f g : Polynomial K)

/-- `(z, w, u)` is a locally closed embedding of the affine surface into
`P¹ × P¹ × P¹` (no hypothesis on `f`, `g`).

Meaning: `Aff.toAmb` is the composite of the closed immersion
`Spec A ⟶ 𝔸¹ × 𝔸¹ × 𝔸¹` (the three coordinates generate `A = SurfRing f g`) with the open
immersion of the product of the three standard charts.

Outline (the Lean proof below may differ in detail): by definition
`ProjectiveLine.mk 0 t x = AffineSpace.homOfVector t (fun _ => x) ≫ ProjectiveLine.ofAffine _ 0`
(`OAI/NumberTheory/Transcendence/Deep/ProjectiveLine/Line.lean`), and `ofAffine` is an open
immersion, so it suffices that `homOfVector (Aff.toQ f g) (fun _ => u) : Aff ⟶ 𝔸(Unit; Q K)` is an
immersion. It factors through the open subscheme over the chart `chart 0 ×ₖ chart 0` of `Q`
(`ProjectiveLine.lands_mk`, `ProjectiveLine.opensRange_ofPoly`, `Scheme.Pullback.range_map`),
which is affine, and there it is a morphism of affine schemes given by a surjective ring map
(`IsClosedImmersion.spec_of_surjective`, `AlgebraicGeometry.pullbackSpecIso`,
`AffineSpace.isoOfIsAffine`). Then `IsImmersion` is stable under composition
(`Mathlib/AlgebraicGeometry/Morphisms/Immersion.lean`). -/
theorem Aff.isImmersion_toAmb : IsImmersion (Aff.toAmb f g) := by
  rw [LeafImmersion.toAmb_eq]
  have := LeafImmersion.isClosedImmersion_hv f g
  have := LeafImmersion.isOpenImmersion_map_m K
  infer_instance

end Surface

end
end JSP196
