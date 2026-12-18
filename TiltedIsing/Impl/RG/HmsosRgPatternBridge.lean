-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgCarrierMaps
public import TiltedIsing.Impl.RG.CanonicalPhysicalCompletion
public import TiltedIsing.Impl.RG.PeriodicMarkedFatCount

/-! # Reading physical canonical coefficients on RG edge-orbit patterns

The inverse of the carrier map, Definition 4.3 [`def:rg-admissible`].
It retains the orientation label and transports paths in the support.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical
local instance hmsosRgPatternBridgeVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _
local instance hmsosRgPatternBridgeTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Read an RG edge orbit as its physical black-anchored tile. -/
def hmsosRgTile (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (e : RGTorusEdgeOrbit T) : PeriodicTile n Θ₁ Θ₂ :=
  ((hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL).symm e).1

/-- Reading tile codes is injective, including their direction labels. -/
theorem hmsosRgTile_injective (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) :
    Function.Injective (hmsosRgTile T n Θ₁ Θ₂ hL) := by
  intro e f h
  exact (hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL).symm.injective (Subtype.ext h)

/-- The physical pattern corresponding to an RG edge family. -/
def hmsosRgPattern (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P : Finset (RGTorusEdgeOrbit T)) : Finset (PeriodicTile n Θ₁ Θ₂) :=
  P.image (hmsosRgTile T n Θ₁ Θ₂ hL)

theorem hmsosRgPattern_card (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P : Finset (RGTorusEdgeOrbit T)) :
    (hmsosRgPattern T n Θ₁ Θ₂ hL P).card = P.card :=
  Finset.card_image_of_injective _ (hmsosRgTile_injective T n Θ₁ Θ₂ hL)

theorem hmsosRgPattern_injective (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) :
    Function.Injective (hmsosRgPattern T n Θ₁ Θ₂ hL) :=
  Finset.image_injective (hmsosRgTile_injective T n Θ₁ Θ₂ hL)

theorem hmsosRgPattern_black (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P : Finset (RGTorusEdgeOrbit T)) :
    PeriodicBlackAnchored (hmsosRgPattern T n Θ₁ Θ₂ hL P) := by
  rintro q hq
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hq
  exact ((hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL).symm e).2

/-- Endpoint incidences are transported by the quotient equivalence. -/
theorem hmsosRgTile_support (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (e : RGTorusEdgeOrbit T) :
    (periodicTileEdge n Θ₁ Θ₂ (hmsosRgTile T n Θ₁ Θ₂ hL e)).toFinset =
      (rgTorusEdgeOrbitSupport e).image (rgQuotientVertexEquiv hL) := by
  simp [periodicTileEdge,hmsosRgTile,hmsosPeriodicTileCodeEquiv,
    rgTorusEdgeOrbitSupport,rgTorusEdgeWhiteEndpoint,rgQuotientVertexEquiv_neighbor, Sym2.toFinset_mk_eq]

theorem hmsosRgPattern_support (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P : Finset (RGTorusEdgeOrbit T)) :
    periodicPatternSupport n Θ₁ Θ₂ (hmsosRgPattern T n Θ₁ Θ₂ hL P) =
      (rgTorusEdgeFamilySupport P).image (rgQuotientVertexEquiv hL) := by
  have hsingle (e : RGTorusEdgeOrbit T) :
      ({(hmsosRgTile T n Θ₁ Θ₂ hL e).1,
        quotientNeighbor (diagonalLattice n Θ₁ Θ₂)
          (hmsosRgTile T n Θ₁ Θ₂ hL e).1 (hmsosRgTile T n Θ₁ Θ₂ hL e).2} : Finset _) =
      (rgTorusEdgeOrbitSupport e).image (rgQuotientVertexEquiv hL) := by
    simpa only [periodicTileEdge,Sym2.toFinset_mk_eq] using
      hmsosRgTile_support T n Θ₁ Θ₂ hL e
  ext v
  simp only [periodicPatternSupport,hmsosRgPattern,Finset.mem_biUnion,Finset.mem_image,
    rgTorusEdgeFamilySupport]
  constructor
  · rintro ⟨q,⟨e,he,rfl⟩,hv⟩
    have hh := Finset.ext_iff.mp (hsingle e) v
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh hv
    have hv := hh.mp hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨u,⟨e,he,hu⟩,rfl⟩
  · rintro ⟨u,⟨e,he,hu⟩,rfl⟩
    refine ⟨hmsosRgTile T n Θ₁ Θ₂ hL e,⟨e,he,rfl⟩,?_⟩
    have hh := Finset.ext_iff.mp (hsingle e) (rgQuotientVertexEquiv hL u)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh ⊢
    exact hh.mpr (Finset.mem_image.mpr ⟨u,hu,rfl⟩)

/-- Partial matching incidences remain disjoint under the carrier map. -/
theorem hmsosRgPattern_matching (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P : Finset (RGTorusEdgeOrbit T)) (hm : IsRGTorusEdgeMatching P) :
    TorusPatterns.IsLozengeMatching
      (periodicTilePattern n Θ₁ Θ₂ (hmsosRgPattern T n Θ₁ Θ₂ hL P)) := by
  refine ⟨?_,?_⟩
  · rintro q hq
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨t.2,rfl⟩
  · rintro q hq r hr hne
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hu
    rw [hmsosRgTile_support,hmsosRgTile_support]
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨b,hb,hab⟩ := Finset.mem_image.mp hw
    have heq := (rgQuotientVertexEquiv hL).injective hab
    exact Finset.disjoint_left.mp (hm e he f hf (by rintro rfl; exact hne rfl)) ha (heq ▸ hb)

/-- Paths stay inside the corresponding pattern support. -/
theorem hmsosRgPattern_connected (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P : RGTorusPattern T) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ (hmsosRgPattern T n Θ₁ Θ₂ hL P.1) : Set _)).Connected := by
  rw [hmsosRgPattern_support]
  let f := rgQuotientVertexEquiv hL
  let g : ((quotientHoneycomb (rgPeriodLattice T.basis)).induce
      (rgTorusEdgeFamilySupport P.1 : Set _)) →g
      ((honeycombTorus n Θ₁ Θ₂).induce
        (((rgTorusEdgeFamilySupport P.1).image f) : Set _)) :=
    { toFun := fun q => ⟨f q.1,Finset.mem_image.mpr ⟨q.1,q.2,rfl⟩⟩
      map_rel' := by
        intro q r h
        obtain ⟨i,hi⟩ := h
        refine ⟨i,?_⟩
        change f r.1 = quotientNeighbor (diagonalLattice n Θ₁ Θ₂) (f q.1) i
        rw [← rgQuotientVertexEquiv_neighbor]
        exact congrArg f hi }
  apply P.2.2.2.map g
  intro q
  obtain ⟨r,hr,he⟩ := Finset.mem_image.mp q.2
  exact ⟨⟨r,hr⟩,Subtype.ext he⟩

/-- Actual canonical full/thin/fat parts on the generic RG pattern carrier.
No auxiliary edge weight, character, or source occurs (§6.2.3 [`sec:hmsos-rooting`]). -/
def hmsosRgCoefficientParts (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T) :=
  canonicalCoefficients K hK β hR (hmsosRgPattern T n Θ₁ Θ₂ hL P.1)

end
end TiltedIsing.Impl.RG
