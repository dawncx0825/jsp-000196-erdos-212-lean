module

-- Ported to the Lean 4.35 module system.

public import JSP196.LeafP1Big

@[expose] public section

namespace JSP196

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta
open scoped TensorProduct

noncomputable section

section Boundary

open Geometry

variable {k : Type} [Field k]


theorem P1.nonzeros_nonempty {p : Polynomial k} (hp : p ≠ 0) : ∃ x, x ∈ P1.nonzeros p := by
  have h : (Sp (Polynomial k)).basicOpen (Sp.global p) ≠ ⊥ := by
    rw [Ne, basicOpen_eq_bot_iff]
    exact fun h0 => hp (Sp.global.map_eq_zero_iff.mp h0)
  obtain ⟨a, ha⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp h
  exact ⟨_, a, ha, rfl⟩

/-- Finite points with `f(z) g(w) ≠ 0` exist. -/
theorem Q.good_nonempty {f g : Polynomial k} (hf : f ≠ 0) (hg : g ≠ 0) :
    (Q.good f g : Set (Q k)).Nonempty := by
  obtain ⟨x, hx⟩ := P1.nonzeros_nonempty hf
  obtain ⟨y, hy⟩ := P1.nonzeros_nonempty hg
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := ProjectiveLine.π (Sp k)) (g := ProjectiveLine.π (Sp k)) x y (Subsingleton.elim _ _)
  exact ⟨z, by rw [← hz1] at hx; exact hx, by rw [← hz2] at hy; exact hy⟩

/-- The twelve lines form a simple normal crossings divisor on `Q`. -/
theorem Q.snc_bdry {f g : Polynomial k} (hf : f.Separable) (hg : g.Separable) :
    SNC (Q.π k) (Q.bdry f g) := by
  have sq : IsPullback (pullback.snd _ _ : Q k ⟶ ProjectiveLine (Sp k)) (pullback.fst _ _)
      (ProjectiveLine.π (Sp k)) (ProjectiveLine.π (Sp k)) := (IsPullback.of_hasPullback _ _).flip
  have h := ((P1.snc_zeros hg).baseChange sq).comp (P1.snc_zeros hf)
  rwa [Set.union_comm] at h

/-- The external product of big line bundles is big (over a field): if `s`, `t` are sections of
powers of `L`, `M` with nonempty affine nonvanishing loci `U`, `W`, then a product of powers of
their pullbacks is a section of a power of `L ⊠ M` with nonvanishing locus `U ×ₖ W`. -/
theorem big_boxProduct {X Y : Scheme.{0}} (a : X ⟶ Sp k) (b : Y ⟶ Sp k)
    {L : X.Line} {M : Y.Line} (hL : Geometry.Big L) (hM : Geometry.Big M) :
    Geometry.Big ((pullback.fst a b).lineMap L * (pullback.snd a b).lineMap M) := by
  obtain ⟨n, hn, s, hs, ⟨x, hx⟩, has⟩ := hL
  obtain ⟨m, hm, t, ht, ⟨y, hy⟩, hat⟩ := hM
  refine ⟨n * m, Nat.mul_pos hn hm,
    (pullback.fst a b).rawMap s ^ m * (pullback.snd a b).rawMap t ^ n, ?_, ?_, ?_⟩
  · have h1 := ((hs.pull (pullback.fst a b)).pow m).mul ((ht.pull (pullback.snd a b)).pow n)
    rwa [map_pow, map_pow, ← pow_mul, ← pow_mul, mul_comm m n, ← mul_pow] at h1
  · obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := b) x y
      (Subsingleton.elim _ _)
    refine ⟨z, ?_⟩
    rw [Pi.mul_apply, Pi.pow_apply, Pi.pow_apply]
    refine IsUnit.mul (IsUnit.pow _ ?_) (IsUnit.pow _ ?_)
    · rw [Scheme.Hom.isUnit_rawMap, hz1]; exact hx
    · rw [Scheme.Hom.isUnit_rawMap, hz2]; exact hy
  · rw [Scheme.unitOpen_mul, Scheme.unitOpen_pow _ _ hm.ne', Scheme.unitOpen_pow _ _ hn.ne',
      ← hs.preimage_unitOpen, ← ht.preimage_unitOpen]
    have : IsAffine (X.unitOpen s : Scheme) := has
    have : IsAffine (Y.unitOpen t : Scheme) := hat
    let j := pullback.map ((X.unitOpen s).ι ≫ a) ((Y.unitOpen t).ι ≫ b) a b
      (X.unitOpen s).ι (Y.unitOpen t).ι (𝟙 _) (by simp) (by simp)
    have hj : j.opensRange = pullback.fst a b ⁻¹ᵁ X.unitOpen s ⊓
        pullback.snd a b ⁻¹ᵁ Y.unitOpen t := by
      apply TopologicalSpace.Opens.ext
      rw [Scheme.Hom.coe_opensRange, Scheme.Pullback.range_map]
      simp
    rw [← hj]
    exact isAffineOpen_opensRange j

/-- Bigness of `(K_Q + B')^2 - B'` on `Q`. -/
theorem Q.big {f g : Polynomial k} (hf : f.Separable) (hg : g.Separable)
    (hf5 : 5 ≤ f.natDegree) (hg5 : 5 ≤ g.natDegree) :
    Geometry.Big (logCanonical (Q.π k) (Q.bdry f g) ^ 2 / boundaryLine (Q.bdry f g)) := by
  have sq : IsPullback (pullback.snd _ _ : Q k ⟶ ProjectiveLine (Sp k)) (pullback.fst _ _)
      (ProjectiveLine.π (Sp k)) (ProjectiveLine.π (Sp k)) := (IsPullback.of_hasPullback _ _).flip
  have := Smooth.isReduced (ProjectiveLine.π (Sp k))
  have hsf := P1.snc_zeros hf
  have hsg := P1.snc_zeros hg
  have hsg' := hsg.baseChange sq
  have cπ := constRdim (ProjectiveLine.π (Sp k))
  have cfst := constRdim (pullback.fst _ _ : Q k ⟶ ProjectiveLine (Sp k))
  have e1 := canonicalSpec.logCanonical_comp hsg' hsf cfst cπ
  have e2 := canonicalSpec.logCanonical_baseChange sq hsg.nc cπ
  have e3 := hsg'.boundaryLine_comp hsf
  have e4 := hsg.boundaryLine_baseChange sq
  have e : (logCanonical (Q.π k) (Q.bdry f g) ^ 2 / boundaryLine (Q.bdry f g)).Isomorphic
      ((pullback.fst _ _ : Q k ⟶ ProjectiveLine (Sp k)).lineMap
          (logCanonical (ProjectiveLine.π (Sp k)) (P1.zeros f) ^ 2 / boundaryLine (P1.zeros f)) *
        (pullback.snd _ _ : Q k ⟶ ProjectiveLine (Sp k)).lineMap
          (logCanonical (ProjectiveLine.π (Sp k)) (P1.zeros g) ^ 2 /
            boundaryLine (P1.zeros g))) := by
    have h1 := ((e1.trans (e2.mul (.refl _))).pow 2).mul (e3.trans (e4.mul (.refl _))).inv
    rw [Set.union_comm] at h1
    rw [div_eq_mul_inv]
    refine h1.trans ?_
    simp only [map_div, map_pow]
    rw [mul_pow, mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_mul_mul_comm, mul_comm]
  exact e.big_iff.mpr (big_boxProduct _ _ (P1.big hf hf5) (P1.big hg hg5))

end Boundary

/-! ## 4. General type -/

section Pair

open Geometry Scheme.IdealSheafData

variable {K : Type} [Field K] (f g : Polynomial K)

/-- `ρ_X` over the algebraic closure. -/
def Surf.ρbar : Geometry.geom (Surf.π f g) ⟶ Geometry.geom (Q.π K) :=
  pullback.map _ _ _ _ (Surf.ρ f g) (𝟙 _) (𝟙 _) (by rw [Category.comp_id]; rfl) (by simp)

@[reassoc]
theorem Surf.ρbar_π : Surf.ρbar f g ≫ geomπ (Q.π K) = geomπ (Surf.π f g) :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

@[reassoc]
theorem Surf.ρbar_proj :
    Surf.ρbar f g ≫ geomProj (Q.π K) = geomProj (Surf.π f g) ≫ Surf.ρ f g :=
  pullback.lift_fst _ _ _

theorem Surf.isPullback_ρbar :
    IsPullback (geomProj (Surf.π f g)) (Surf.ρbar f g) (Surf.ρ f g) (geomProj (Q.π K)) := by
  refine IsPullback.of_bot ?_ (Surf.ρbar_proj f g).symm
    (IsPullback.of_hasPullback (Q.π K) (geomBase K))
  rw [Surf.ρbar_π]
  exact IsPullback.of_hasPullback (Surf.π f g) (geomBase K)

end Pair

end
end JSP196
