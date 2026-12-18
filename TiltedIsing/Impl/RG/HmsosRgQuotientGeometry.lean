-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgTorusShape
public import TiltedIsing.Impl.RG.HmsosRgVerifiedCore

/-! # Identifying the physical and generic quotient geometries

The periods in §3.1.3 [`sec:periodic-hmsos`] and the quotient convention at §4 [`sec:model-grassmann`]
are identical. The following bridges preserve all sets, including
nonmeasurable exceptional remainders and winding ball unions.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge
noncomputable section
local instance hmsosRgGeometryVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _
local instance hmsosRgGeometryTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The identity on the covering plane induces the physical quotient equivalence. -/
def hmsosRgPlaneEquiv (n Θ₁ Θ₂ : ℕ+) :
    RGTorusPlane (hmsosRgTorusShape n Θ₁ Θ₂) ≃ FlatDiagonalTorus n Θ₁ Θ₂ :=
  Equiv.cast (congrArg (fun L : AddSubgroup HexCoord =>
    DiagonalPoint ⧸ L.map realHexHom) (hmsosRgPeriodBasis_lattice n Θ₁ Θ₂))

@[simp] theorem hmsosRgPlaneEquiv_projection (n Θ₁ Θ₂ : ℕ+) (x : DiagonalPoint) :
    hmsosRgPlaneEquiv n Θ₁ Θ₂ (rgTorusProjection (hmsosRgTorusShape n Θ₁ Θ₂) x) =
      flatTorusProjection n Θ₁ Θ₂ x := by
  have hcast {L L' : AddSubgroup HexCoord} (h : L = L') (x : DiagonalPoint) :
      (Equiv.cast (congrArg (fun J : AddSubgroup HexCoord =>
        DiagonalPoint ⧸ J.map realHexHom) h)) (QuotientAddGroup.mk x) =
          (QuotientAddGroup.mk x : DiagonalPoint ⧸ L'.map realHexHom) := by
    cases h
    rfl
  exact hcast (hmsosRgPeriodBasis_lattice n Θ₁ Θ₂) x

/-- Quotient balls agree without an injectivity-radius restriction (§4 [`sec:model-grassmann`]). -/
theorem hmsosRgPlaneEquiv_ball (n Θ₁ Θ₂ : ℕ+)
    (c : RGTorusPlane (hmsosRgTorusShape n Θ₁ Θ₂)) (r : ℝ) :
    hmsosRgPlaneEquiv n Θ₁ Θ₂ '' rgTorusBall (hmsosRgTorusShape n Θ₁ Θ₂) c r =
      flatTorusBall n Θ₁ Θ₂ (hmsosRgPlaneEquiv n Θ₁ Θ₂ c) r := by
  ext x
  constructor
  · rintro ⟨y,⟨p,q,hp,hq,hd⟩,rfl⟩
    exact ⟨p,q,by rw [← hmsosRgPlaneEquiv_projection,hp],
      by rw [← hmsosRgPlaneEquiv_projection,hq],hd⟩
  · rintro ⟨p,q,hp,hq,hd⟩
    refine ⟨rgTorusProjection _ p,⟨p,q,rfl,?_,hd⟩,?_⟩
    · apply (hmsosRgPlaneEquiv n Θ₁ Θ₂).injective
      rwa [hmsosRgPlaneEquiv_projection]
    · rwa [hmsosRgPlaneEquiv_projection]

/-- Ball unions commute with the quotient identification, for arbitrary centers. -/
theorem hmsosRgPlaneEquiv_ballUnion (n Θ₁ Θ₂ : ℕ+)
    (C : Set (RGTorusPlane (hmsosRgTorusShape n Θ₁ Θ₂))) (r : ℝ) :
    hmsosRgPlaneEquiv n Θ₁ Θ₂ '' rgTorusBallUnion (hmsosRgTorusShape n Θ₁ Θ₂) C r =
      flatTorusBallUnion n Θ₁ Θ₂ (hmsosRgPlaneEquiv n Θ₁ Θ₂ '' C) r := by
  simp only [rgTorusBallUnion,flatTorusBallUnion,Set.image_iUnion]
  ext x
  simp only [Set.mem_iUnion,Set.mem_image]
  constructor
  · rintro ⟨c,hc,hx⟩
    exact ⟨_,⟨c,hc,rfl⟩,by rwa [← hmsosRgPlaneEquiv_ball]⟩
  · rintro ⟨_,⟨c,hc,rfl⟩,hx⟩
    exact ⟨c,hc,by rwa [← hmsosRgPlaneEquiv_ball] at hx⟩

/-- Exact quotient area identity, on every set (§4 [`sec:model-grassmann`]). -/
theorem hmsosRgPlaneEquiv_area (n Θ₁ Θ₂ : ℕ+)
    (W : Set (RGTorusPlane (hmsosRgTorusShape n Θ₁ Θ₂))) :
    flatTorusArea n Θ₁ Θ₂ (hmsosRgPlaneEquiv n Θ₁ Θ₂ '' W) =
      rgTorusArea (hmsosRgTorusShape n Θ₁ Θ₂) W := by
  unfold flatTorusArea rgTorusArea
  have hpre : (flatTorusProjection n Θ₁ Θ₂) ⁻¹'
      (hmsosRgPlaneEquiv n Θ₁ Θ₂ '' W) = (rgTorusProjection (hmsosRgTorusShape n Θ₁ Θ₂)) ⁻¹' W := by
    ext x
    rw [Set.mem_preimage,← hmsosRgPlaneEquiv_projection,
      Set.mem_image_equiv,Equiv.symm_apply_apply]
    rfl
  rw [hpre]
  congr 2 <;> simp [diagonalPeriods_apply,hmsosRgTorusShape,hmsosRgPeriodBasis]

/-- Physical and generic fatness have exactly the same parameters (§4 [`sec:model-grassmann`]). -/
theorem hmsosRgPlaneEquiv_fat (n Θ₁ Θ₂ : ℕ+)
    (W : Set (RGTorusPlane (hmsosRgTorusShape n Θ₁ Θ₂)))
    (ε r : {x : ℝ // 0 < x}) :
    rgIsFatTorus (hmsosRgTorusShape n Θ₁ Θ₂) W ε r ↔
      IsFatTorus n Θ₁ Θ₂ (hmsosRgPlaneEquiv n Θ₁ Θ₂ '' W) ε r := by
  let e := hmsosRgPlaneEquiv n Θ₁ Θ₂
  constructor
  · rintro ⟨A,B,hW,⟨C,hC⟩,ha⟩
    refine ⟨e '' A,e '' B,by rw [hW,Set.image_union],
      ⟨e '' C,by rw [hC,hmsosRgPlaneEquiv_ballUnion]⟩,?_⟩
    simpa only [e,hmsosRgPlaneEquiv_area] using ha
  · rintro ⟨A,B,hW,⟨C,hC⟩,ha⟩
    refine ⟨e ⁻¹' A,e ⁻¹' B,?_,⟨e ⁻¹' C,?_⟩,?_⟩
    · apply (Set.image_injective.mpr e.injective)
      simpa only [Set.image_union,Set.image_preimage_eq _ e.surjective] using hW
    · apply (Set.image_injective.mpr e.injective)
      rw [hmsosRgPlaneEquiv_ballUnion]
      simpa only [e,Set.image_preimage_eq _ (hmsosRgPlaneEquiv n Θ₁ Θ₂).surjective] using hC
    · have hA := hmsosRgPlaneEquiv_area n Θ₁ Θ₂ (e ⁻¹' B)
      rw [Set.image_preimage_eq _ e.surjective] at hA
      rwa [hA,hmsosRgPlaneEquiv_area] at ha

/-- Discrete quotient identification fixes every lifted triangle. -/
theorem hmsosRgVertex_mk {L L' : AddSubgroup HexCoord} (h : L = L')
    (v : HexVertex) : rgQuotientVertexEquiv h (quotientHex L v) = quotientHex L' v := by
  cases h
  rfl

/-- The generic closed rhombi give exactly the physical closed triangle region.
No containing tiling or injectivity radius is required (§4 [`sec:model-grassmann`]). -/
theorem hmsosRgPlaneEquiv_coveredRegion (n Θ₁ Θ₂ : ℕ+)
    (P : RGTorusPattern (hmsosRgTorusShape n Θ₁ Θ₂)) :
    hmsosRgPlaneEquiv n Θ₁ Θ₂ '' rgTorusCoveredRegion (hmsosRgTorusShape n Θ₁ Θ₂) P =
      torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂
        (hmsosRgPattern (hmsosRgTorusShape n Θ₁ Θ₂) n Θ₁ Θ₂ (hmsosRgPeriodBasis_lattice n Θ₁ Θ₂) P.1) : Set _) := by
  classical
  let T := hmsosRgTorusShape n Θ₁ Θ₂
  let hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂ :=
    hmsosRgPeriodBasis_lattice n Θ₁ Θ₂
  let V := rgQuotientVertexEquiv hL
  rw [torusCoveredRegion_eq_supportRegion _ _ _ _
    (hmsosRgPattern_matching T n Θ₁ Θ₂ hL P.1 P.2.2.1).1,
    periodicTilePattern_support]
  change _ = periodicCoveredSupportRegion n Θ₁ Θ₂
    (periodicPatternSupport n Θ₁ Θ₂ (hmsosRgPattern T n Θ₁ Θ₂ hL P.1))
  rw [hmsosRgPattern_support T n Θ₁ Θ₂ hL P.1]
  have hblack (e : RGTorusEdgeOrbit T) :
      ∃ p : HexCoord, quotientHex (rgPeriodLattice T.basis) (blackVertex p) = e.1.1 := by
    obtain ⟨v,hv⟩ := quotientHex_surjective (rgPeriodLattice T.basis) e.1.1
    refine ⟨v.1,?_⟩
    have hc : v.2 = true := (congrArg Prod.snd hv).trans e.1.2
    convert hv using 1
    exact Prod.ext rfl hc.symm
  have hnbr (p : HexCoord) (i : Fin 3) :
      quotientHex (rgPeriodLattice T.basis) (lozengeNeighbor (blackVertex p) i) =
        quotientNeighbor (rgPeriodLattice T.basis)
          (quotientHex (rgPeriodLattice T.basis) (blackVertex p)) i :=
    (quotientNeighbor_mk _ _ _).symm
  ext x
  constructor
  · rintro ⟨y,⟨e,he,p,hp,z,hz,rfl⟩,rfl⟩
    rw [hmsosRgPlaneEquiv_projection]
    rcases hz with hz | hz
    · apply Set.mem_iUnion₂.mpr
      refine ⟨blackVertex p,Finset.mem_image.mpr ⟨e.1.1,
        by simp only [rgTorusEdgeFamilySupport,Finset.mem_biUnion];
           exact ⟨e,he,by simp [rgTorusEdgeOrbitSupport]⟩,?_⟩,z,hz,rfl⟩
      rw [← hp,hmsosRgVertex_mk]
    · apply Set.mem_iUnion₂.mpr
      refine ⟨lozengeNeighbor (blackVertex p) e.2,Finset.mem_image.mpr
        ⟨rgTorusEdgeWhiteEndpoint e,by
          simp only [rgTorusEdgeFamilySupport,Finset.mem_biUnion]
          exact ⟨e,he,by simp [rgTorusEdgeOrbitSupport]⟩,?_⟩,z,hz,rfl⟩
      rw [← hmsosRgVertex_mk hL,hnbr,hp]
      rfl
  · intro hx
    obtain ⟨u,hu,z,hz,rfl⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨v,hv,hvu⟩ := Finset.mem_image.mp hu
    simp only [rgTorusEdgeFamilySupport,Finset.mem_biUnion] at hv
    obtain ⟨e,he,hve⟩ := hv
    obtain ⟨p,hp⟩ := hblack e
    have hvu : V v = quotientHex (diagonalLattice n Θ₁ Θ₂) u := hvu
    simp only [rgTorusEdgeOrbitSupport,Finset.mem_insert,Finset.mem_singleton] at hve
    have hreg : flatTorusProjection n Θ₁ Θ₂ z ∈
        flatTorusProjection n Θ₁ Θ₂ '' lozengeRegion
          (blackVertex p,lozengeNeighbor (blackVertex p) e.2) := by
      rcases hve with rfl | rfl
      · have hu : quotientHex (diagonalLattice n Θ₁ Θ₂) u =
            quotientHex (diagonalLattice n Θ₁ Θ₂) (blackVertex p) := by
          rw [← hvu,← hp,hmsosRgVertex_mk]
        have hx := (triangleRegion_projection_eq n Θ₁ Θ₂ hu) ▸
          (show flatTorusProjection n Θ₁ Θ₂ z ∈
            flatTorusProjection n Θ₁ Θ₂ '' triangleRegion u from ⟨z,hz,rfl⟩)
        exact Set.image_mono Set.subset_union_left hx
      · have hu : quotientHex (diagonalLattice n Θ₁ Θ₂) u =
            quotientHex (diagonalLattice n Θ₁ Θ₂) (lozengeNeighbor (blackVertex p) e.2) := by
          rw [← hvu,← hmsosRgVertex_mk hL,hnbr,hp]
          rfl
        have hx := (triangleRegion_projection_eq n Θ₁ Θ₂ hu) ▸
          (show flatTorusProjection n Θ₁ Θ₂ z ∈
            flatTorusProjection n Θ₁ Θ₂ '' triangleRegion u from ⟨z,hz,rfl⟩)
        exact Set.image_mono Set.subset_union_right hx
    obtain ⟨w,hw,hwz⟩ := hreg
    refine ⟨rgTorusProjection T w,⟨e,he,p,hp,w,hw,rfl⟩,?_⟩
    exact (hmsosRgPlaneEquiv_projection n Θ₁ Θ₂ w).trans hwz

/-- The physical torus fat-support field transfers to the generic carrier. -/
theorem hmsosRgPlaneEquiv_fatPattern (n Θ₁ Θ₂ : ℕ+)
    (P : RGTorusPattern (hmsosRgTorusShape n Θ₁ Θ₂)) (ε r : {x : ℝ // 0 < x}) :
    rgIsFatTorusPattern (hmsosRgTorusShape n Θ₁ Θ₂) P ε r ↔
      IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂
        (hmsosRgPattern (hmsosRgTorusShape n Θ₁ Θ₂) n Θ₁ Θ₂ (hmsosRgPeriodBasis_lattice n Θ₁ Θ₂) P.1) : Set _) ε r := by
  unfold rgIsFatTorusPattern IsFatTorusPattern
  rw [hmsosRgPlaneEquiv_fat,hmsosRgPlaneEquiv_coveredRegion]

end
end TiltedIsing.Impl.RG
