module

-- Ported to the Lean 4.35 module system.

public import JSP196.LeafChart

@[expose] public section

namespace JSP196

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta
open scoped TensorProduct

noncomputable section

section Pair

open Geometry Scheme.IdealSheafData

variable {K : Type} [Field K] (f g : Polynomial K)


/-- The locus `f(z) g(w) ≠ 0` of the affine surface is an affine open subset: it is the basic
open set of `f(z) g(w)`. -/
theorem Aff.isAffineOpen_preimage_good : IsAffineOpen (Aff.toQ f g ⁻¹ᵁ Q.good f g) := by
  have key : ∀ (p : Polynomial K) (x : Γ(Aff f g, ⊤)),
      ProjectiveLine.mk 0 (Aff.π f g) x ⁻¹ᵁ P1.nonzeros p =
        (Aff f g).basicOpen ((Sp.homPoly (Aff.π f g) x).appTop (Sp.global p)) := by
    intro p x
    rw [← ProjectiveLine.homPoly_ofPoly, Scheme.Hom.comp_preimage, P1.nonzeros,
      Scheme.Hom.preimage_image_eq, Scheme.Hom.preimage_basicOpen_top]
  have e : Aff.toQ f g ⁻¹ᵁ Q.good f g =
      (Aff f g).basicOpen
        ((Sp.homPoly (Aff.π f g) (Sp.global (SurfRing.z f g))).appTop (Sp.global f) *
          (Sp.homPoly (Aff.π f g) (Sp.global (SurfRing.w f g))).appTop (Sp.global g)) := by
    rw [Scheme.basicOpen_mul, ← key, ← key, Q.good, Scheme.Hom.preimage_inf,
      ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, Aff.toQ, pullback.lift_fst,
      pullback.lift_snd]
  rw [e]
  exact (isAffineOpen_top (Aff f g)).basicOpen _

end Pair

end
end JSP196
