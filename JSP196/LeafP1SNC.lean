module

-- Ported to the Lean 4.35 module system.

public import OAI.NumberTheory.Transcendence.Geo.Ideal.HasGenerator
public import JSP196.Surface

@[expose] public section

namespace JSP196

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta
open scoped TensorProduct

noncomputable section

namespace LeafP1SNC

/-! ### Copies of OAI lemmas from modules that are not compiled in this workspace

`OAI/NumberTheory/Transcendence/Geo/Smooth/Polynomial.lean` and
`OAI/NumberTheory/Transcendence/Geo/Ideal/Vanishing.lean` have no `.olean` here, so the few
statements needed are reproduced (proofs as in the library). -/

section Copies

open Polynomial

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]

private lemma poly_shift {p : B →+* A} (hp : RingHom.ker p ^ 2 = ⊥)
    {a b : R[X] →+* B} (h : p.comp a = p.comp b) (hc : a.comp C = b.comp C)
    (f : R[X]) :
    b f = a f + a (derivative f) * (b X - a X) := by
  have hm : b X - a X ∈ RingHom.ker p :=
    RingHom.mem_ker.mpr (by rw [map_sub, sub_eq_zero]; exact DFunLike.congr_fun h.symm _)
  have h2 : (b X - a X)^2 = 0 := by simpa [hp] using Ideal.pow_mem_pow hm 2
  have hev (c : R[X] →+* B) (g : R[X]) : (g.map (c.comp C)).eval (c X) = c g := by
    rw [← eval₂_eq_eval_map, ← coe_eval₂RingHom]
    have : eval₂RingHom (c.comp C) (c X) = c := by ext <;> simp
    rw [this]
  have he := eval_add_of_sq_eq_zero (f.map (a.comp C)) (a X) _ h2
  rw [add_sub_cancel, hev, derivative_map, hev, hc, hev] at he
  exact he

/-- Copy of `RingHom.FormallyEtale.formalChart_polynomial`. -/
lemma formalChart_polynomial {a : R[X] →+* A} (ha : a.FormallyEtale)
    (f : R[X]) (hu : IsUnit (a (derivative f))) :
    (a.comp C).FormalChart (fun _ : Unit => a f) := by
  rw [RingHom.formalChart_iff]
  constructor
  · refine .of_lift ?_
    intro D _ p surj hp r hr v hv
    obtain ⟨x, hx⟩ := surj (a X)
    have lift (y : D) (hy : p y = a X) :
        ∃ b : A →+* D, p.comp b = RingHom.id A ∧ b.comp (a.comp C) = r ∧ b (a X) = y := by
      have h : p.comp (eval₂RingHom r y) = a := by
        ext t
        · simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_C]
          exact DFunLike.congr_fun hr t
        · simpa using hy
      obtain ⟨b, hb, hbo⟩ := ha.formallySmooth.lift (a := RingHom.id A) surj ⟨2, hp⟩
        (r := eval₂RingHom r y) (by simpa using h)
      refine ⟨b, hb, ?_, ?_⟩
      · rw [← RingHom.comp_assoc, hbo]; ext; simp
      · simpa using DFunLike.congr_fun hbo X
    obtain ⟨b, hb, hbr, hbx⟩ := lift x hx
    obtain ⟨u, hu⟩ := (hu.map b).exists_right_inv
    have he : p (b (a f)) = a f := DFunLike.congr_fun hb _
    obtain ⟨c, hc, hcr, hcx⟩ := lift (x + u * (v () - b (a f)))
      (by simp only [map_add, hx, map_mul, map_sub, hv, he, sub_self, mul_zero, add_zero])
    refine ⟨c, hc, hcr, fun _ => ?_⟩
    have h := poly_shift hp (a := b.comp a) (b := c.comp a)
      (by simp only [← RingHom.comp_assoc, hb, hc]) (by simp only [RingHom.comp_assoc, hbr, hcr]) f
    simp only [RingHom.coe_comp, Function.comp_apply] at h
    rw [h, hbx, hcx, add_sub_cancel_left, ← mul_assoc, hu, one_mul, add_sub_cancel]
  · refine .of_ext ?_
    intro D _ p hp b c hb hc hbc he
    refine ha.formallyUnramified.ext ⟨2, hp⟩ (hb.trans hc.symm) ?_
    have hcc : (b.comp a).comp C = (c.comp a).comp C := by simpa [RingHom.comp_assoc] using hbc
    ext t
    · exact DFunLike.congr_fun hcc t
    · have h := poly_shift hp (by simp only [← RingHom.comp_assoc, hb, hc]) hcc f
      simp only [RingHom.coe_comp, Function.comp_apply] at h
      rw [he ()] at h
      have hz := add_left_cancel (h.symm.trans (add_zero _).symm)
      exact (sub_eq_zero.mp ((hu.map b).mul_right_eq_zero.mp hz)).symm

end Copies

section CopiesSp

open Polynomial Scheme.Hom Sp

variable {R : Type} [CommRing R]

/-- Copy of `Sp.chart_polynomial_of_derivative`. -/
lemma chart_polynomial_of_derivative (f : R[X]) (x : Sp R[X])
    (hd : derivative f ∉ x.asIdeal) :
    (Sp.map C).Chart x (fun _ : Unit => Sp.raw f x) := by
  have : LocallyOfFinitePresentation (Sp.map (algebraMap R R[X])) :=
    (fp_map_iff _).mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  refine chart_iff.mpr ⟨Scheme.Hom.fpAt (Sp.map (algebraMap R R[X])) x, ?_⟩
  rw [map_pt, toRingHom_pt]
  refine formalChart_polynomial (formallyEtale_ptOs x) f ?_
  rw [← Scheme.pt.support_ptOs x, ← pt_toRingHom ((Sp _).ptOs x)] at hd
  exact IsLocalRing.notMem_maximalIdeal.mp hd

/-- Copy of `Sp.chart_polynomial`. -/
lemma chart_polynomial (x : Sp R[X]) :
    (Sp.map C).Chart x (fun _ : Unit => Sp.raw X x) :=
  chart_polynomial_of_derivative X x (by simpa [Ideal.eq_top_iff_one] using x.isPrime.ne_top)

/-- Copy of `Sp.snc_polynomial`. -/
lemma snc_polynomial (f : R[X]) (sep : f.Separable) :
    (Sp.map C).SNC (fun _ : Unit => Sp.ideal (Ideal.span {f})) := by
  refine snc_iff.mpr fun x => ?_
  by_cases hf : f ∈ x.asIdeal
  · have hd : derivative f ∉ x.asIdeal := by
      obtain ⟨a, b, h⟩ := sep
      intro hd
      apply x.isPrime.ne_top
      rw [Ideal.eq_top_iff_one, ← h]
      exact add_mem (Ideal.mul_mem_left _ _ hf) (Ideal.mul_mem_left _ _ hd)
    refine SNCAt.of_raw (fun _ : Unit => Sp.raw f) (chart_polynomial_of_derivative f x hd).coord
      (fun _ => regAt_raw ..) Subtype.val_injective (fun _ => Filter.Eventually.of_forall fun y => ?_)
    rw [stalk_ideal, Ideal.map_span, Set.image_singleton, raw_apply]
  · refine SNCAt.of_inactive (fun _ => ?_) (chart_polynomial x).smoothAt
    rwa [mem_support_ideal, Ideal.span_singleton_le_iff_mem]

end CopiesSp

section CopiesVanishing

open Scheme.IdealSheafData TopologicalSpace

variable {X Y : Scheme.{0}}

lemma comap_radical_of_open (f : X ⟶ Y) [IsOpenImmersion f]
    (I : Y.IdealSheafData) :
    I.radical.comap f = (I.comap f).radical := by
  ext U : 2
  rw [ideal_comap_of_isOpenImmersion, radical_ideal, radical_ideal,
    ideal_comap_of_isOpenImmersion]
  exact Ideal.comap_radical ..

lemma comap_vanishingIdeal_of_open (f : X ⟶ Y) [IsOpenImmersion f]
    (Z : Closeds Y) :
    (vanishingIdeal Z).comap f = vanishingIdeal (Z.preimage f.continuous) := by
  have h := comap_radical_of_open f (vanishingIdeal Z)
  rw [← vanishingIdeal_support, ← vanishingIdeal_support, support_comap] at h
  exact h

lemma vanishingIdeal_eq_ideal {R : Type} [CommRing R] (Z : Closeds (Sp R)) :
    vanishingIdeal Z = Sp.ideal (PrimeSpectrum.vanishingIdeal (Z : Set (Sp R))) := by
  apply eq_of_forall_le_iff
  intro J
  obtain ⟨I, rfl⟩ := Sp.ideal_surjective J
  rw [Sp.ideal_le_ideal, ← le_support_iff_le_vanishingIdeal]
  change (Z : Set (Sp R)) ⊆ _ ↔ _
  rw [Sp.coe_support_ideal]
  exact PrimeSpectrum.subset_zeroLocus_iff_le_vanishingIdeal ..

end CopiesVanishing

end LeafP1SNC

section Boundary

open Geometry

variable {k : Type} [Field k]

/-- The complement of the basic open set of `p` in `Sp k[t]` is the zero locus of `p`. -/
theorem P1.compl_basicOpen (p : Polynomial k) :
    ((Sp (Polynomial k)).basicOpen (Sp.global p) : Set (Sp (Polynomial k)))ᶜ =
      PrimeSpectrum.zeroLocus {p} := by
  have h : (Sp (Polynomial k)).basicOpen (Sp.global p) = PrimeSpectrum.basicOpen p :=
    basicOpen_eq_of_affine (R := .of (Polynomial k)) p
  ext x
  rw [Set.mem_compl_iff, SetLike.mem_coe, h]
  change ¬ (p ∉ x.asIdeal) ↔ ({p} : Set (Polynomial k)) ⊆ x.asIdeal
  rw [not_not, Set.singleton_subset_iff]
  rfl

/-- The zero set of `p` is the image of the closed subscheme `Spec k[t]/(p)` of the chart. -/
theorem P1.zeros_eq_range (p : Polynomial k) :
    P1.zeros p = Set.range (Sp.map (AdjoinRoot.mk p) ≫ ProjectiveLine.ofPoly k 0) := by
  have h : Set.range (Sp.map (AdjoinRoot.mk p)) = PrimeSpectrum.zeroLocus {p} := by
    have hk : RingHom.ker (AdjoinRoot.mk p) = Ideal.span {p} := by
      ext q
      rw [RingHom.mem_ker, AdjoinRoot.mk_eq_zero, Ideal.mem_span_singleton]
    have := range_comap_of_surjective _ (AdjoinRoot.mk p) AdjoinRoot.mk_surjective
    rw [hk, PrimeSpectrum.zeroLocus_span] at this
    exact this
  rw [P1.zeros, P1.compl_basicOpen, ← h, ← Set.range_comp]
  rfl

/-- The zero set of a nonzero polynomial is closed in `P¹` (it does not accumulate at
infinity). -/
theorem P1.isClosed_zeros {p : Polynomial k} (hp : p ≠ 0) : IsClosed (P1.zeros p) := by
  have hfin : IsFinite (Sp.map ((AdjoinRoot.mk p).comp Polynomial.C)) := by
    refine (IsFinite.SpecMap_iff _).mpr ?_
    have : Module.Finite k (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
    exact RingHom.finite_algebraMap.mpr this
  have : IsProper ((Sp.map (AdjoinRoot.mk p) ≫ ProjectiveLine.ofPoly k 0) ≫
      ProjectiveLine.π (Sp k)) := by
    rw [Category.assoc, ProjectiveLine.ofPoly_π, ← Sp.map_comp]
    infer_instance
  have := IsProper.of_comp (Sp.map (AdjoinRoot.mk p) ≫ ProjectiveLine.ofPoly k 0)
    (ProjectiveLine.π (Sp k))
  rw [P1.zeros_eq_range]
  exact (Sp.map (AdjoinRoot.mk p) ≫ ProjectiveLine.ofPoly k 0).isClosedMap.isClosed_range

/-- **Local description of the boundary ideal, affine chart.** On the chart
`ProjectiveLine.ofPoly k 0 : Sp k[t] ⟶ P¹` the reduced ideal of the zero set of a squarefree
polynomial `p` is the ideal generated by `p`. -/
theorem P1.boundaryIdeal_zeros_comap {p : Polynomial k} (hp : Squarefree p) :
    (boundaryIdeal (P1.zeros p)).comap (ProjectiveLine.ofPoly k 0) =
      Sp.ideal (Ideal.span {p}) := by
  rw [boundaryIdeal_of_isClosed (P1.isClosed_zeros hp.ne_zero),
    LeafP1SNC.comap_vanishingIdeal_of_open, LeafP1SNC.vanishingIdeal_eq_ideal]
  congr 1
  have h : ((TopologicalSpace.Closeds.preimage ⟨P1.zeros p, P1.isClosed_zeros hp.ne_zero⟩
      (ProjectiveLine.ofPoly k 0).continuous : TopologicalSpace.Closeds _) :
        Set (Sp (Polynomial k))) = PrimeSpectrum.zeroLocus {p} := by
    rw [← P1.compl_basicOpen]
    exact Set.preimage_image_eq _ (ProjectiveLine.ofPoly k 0).isOpenEmbedding.injective
  rw [h, ← PrimeSpectrum.zeroLocus_span, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  exact (isRadical_iff_span_singleton.mp hp.isRadical).radical

/-- **Local description of the boundary ideal, stalks on the affine chart.** At a point `y` of
the chart `Sp k[t]`, the stalk of the reduced ideal of `P1.zeros p` (transported along the
stalk map of the open immersion `ProjectiveLine.ofPoly k 0`) is generated by `p`. -/
theorem P1.stalk_boundaryIdeal_zeros {p : Polynomial k} (hp : Squarefree p)
    (y : Sp (Polynomial k)) :
    ((boundaryIdeal (P1.zeros p)).stalk (ProjectiveLine.ofPoly k 0 y)).map
        ((ProjectiveLine.ofPoly k 0).mapOs y) = Ideal.span {Sp.raw p y} := by
  rw [← Scheme.IdealSheafData.stalk_comap, P1.boundaryIdeal_zeros_comap hp, Sp.stalk_ideal,
    Ideal.map_span, Set.image_singleton, Sp.raw_apply]

/-- **Local description of the boundary ideal, affine chart, generator form.** On the chart
`ProjectiveLine.ofPoly k 0` the reduced ideal of `P1.zeros p` is generated by the global
section `p` (`p` squarefree). -/
theorem P1.hasGenerator_boundaryIdeal_zeros {p : Polynomial k} (hp : Squarefree p) :
    ((boundaryIdeal (P1.zeros p)).comap (ProjectiveLine.ofPoly k 0)).HasGenerator
      (Sp.global p) := by
  intro y
  rw [P1.boundaryIdeal_zeros_comap hp, Sp.stalk_ideal, Ideal.map_span, Set.image_singleton,
    ← Sp.raw_apply, Sp.raw_eq_germ]

/-- **Local description of the boundary ideal, away from the zeros.** Outside the zero set
(in particular at every point not in the affine chart, i.e. at infinity) the reduced ideal of
`P1.zeros p` is the unit ideal. -/
theorem P1.stalk_boundaryIdeal_zeros_eq_top {p : Polynomial k} (hp : p ≠ 0)
    {x : ProjectiveLine (Sp k)} (hx : x ∉ P1.zeros p) :
    (boundaryIdeal (P1.zeros p)).stalk x = ⊤ := by
  rw [← mem_support_boundaryIdeal (P1.isClosed_zeros hp),
    Scheme.IdealSheafData.mem_support_iff_stalk_ne_top, not_ne_iff] at hx
  exact hx

/-- Points outside the affine chart (the point at infinity) are not zeros. -/
theorem P1.notMem_zeros_of_notMem_range (p : Polynomial k) {x : ProjectiveLine (Sp k)}
    (hx : x ∉ Set.range (ProjectiveLine.ofPoly k 0)) : x ∉ P1.zeros p :=
  fun h => hx (Set.image_subset_range _ _ h)

/-- The zero set of a separable polynomial `p` (a finite set of closed
points of the affine chart) is a simple normal crossings divisor on `P¹`, over any field.

Meaning (`Geometry.SNC`, `OAI/NumberTheory/Vojta/Geometry/Logarithmic/NormalCrossings.lean`;
`Scheme.Hom.SNC`, `OAI/NumberTheory/Transcendence/Geo/Smooth/SNCDefs.lean`): one label, the ideal
of the reduced zero scheme of `p`; at each zero the function `p` itself is a relative coordinate
because `p'` is a unit there (separability).

Proof: the single label is `Geometry.boundaryIdeal (P1.zeros p)`. The condition is pointwise
(`Scheme.Hom.snc_iff`). At a point of the chart `ProjectiveLine.ofPoly k 0 : Sp k[t] ⟶ P¹` it
may be checked after pulling back along the open immersion (`Scheme.Hom.SNCAt.of_open`), where
the label becomes the ideal generated by `p` (`P1.boundaryIdeal_zeros_comap`) and the statement
is `Sp.snc_polynomial` (reproduced as `LeafP1SNC.snc_polynomial`). At a point outside the chart
the label is inactive, because the zero set is closed in `P¹` (`P1.isClosed_zeros`) and
contained in the chart, and `π` is smooth. -/
theorem P1.snc_zeros {p : Polynomial k} (hp : p.Separable) :
    SNC (ProjectiveLine.π (Sp k)) (P1.zeros p) := by
  have hc : IsClosed (P1.zeros p) := P1.isClosed_zeros hp.ne_zero
  refine ⟨Unit, fun _ => boundaryIdeal (P1.zeros p), ?_, fun x => ?_⟩
  · refine Scheme.Hom.snc_iff.mpr fun x => ?_
    by_cases hx : x ∈ Set.range (ProjectiveLine.ofPoly k 0)
    · obtain ⟨y, rfl⟩ := hx
      refine Scheme.Hom.SNCAt.of_open ?_
      rw [ProjectiveLine.ofPoly_π, P1.boundaryIdeal_zeros_comap hp.squarefree]
      exact (LeafP1SNC.snc_polynomial p hp).sncAt y
    · refine .of_inactive (fun _ => ?_) ((ProjectiveLine.π (Sp k)).smoothAt x)
      rw [mem_support_boundaryIdeal hc]
      exact P1.notMem_zeros_of_notMem_range p hx
  · exact ⟨fun h => ⟨(), (mem_support_boundaryIdeal hc).mpr h⟩,
      fun ⟨_, h⟩ => (mem_support_boundaryIdeal hc).mp h⟩

end Boundary

end
end JSP196
