-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityWitnessBudget
public import TiltedIsing.Impl.Transfer.PhysicalHmsosRgMatching
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityKernel

/-! # The actual physical image reference and its original matching
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. The consistent volume-selected
root is reused from the physical-law provider, and the reference-only
event is proved to be an event of the same physical matching.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance imageReferenceVertexFintype (n Θ₁ Θ₂ : ℕ+) : Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _
local instance imageReferenceTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The monotone reference attached to the volume-selected physical
matching lift. It is the same root used in the physical fiber partition. -/
def sosPhysicalImageReference {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : PeriodicTorusSurface n Θ₁ Θ₂ :=
  ⟨rootingT1Config (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2),
    rootingT1_mem_tiltedConfigs_exists n Θ₁ Θ₂ _
      (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M.1 M.2).1⟩

/-- The physical image reference is monotone in all three source directions. -/
theorem sosPhysicalImageReference_monotone {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : IsMonotoneSurface (sosPhysicalImageReference M).1 := by
  have hm := (rootingT1_surface_conditions n Θ₁ Θ₂ _
    (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M.1 M.2).1).1
  exact ⟨TiltedIsing.Impl.Hmsos.hmsos_antitone_of_monotone3 hm 0,
    TiltedIsing.Impl.Hmsos.hmsos_antitone_of_monotone3 hm 1,
    TiltedIsing.Impl.Hmsos.hmsos_antitone_of_monotone3 hm 2⟩

private theorem footprintReference_eq_of_spin_eq {n Θ₁ Θ₂ : ℕ+}
    {F G : PeriodicFootprintReference n Θ₁ Θ₂} (h : F.spin = G.spin) : F = G := by
  cases F
  cases G
  cases h
  rfl

/-- Consistent rooting recovers exactly the original physical-sector matching. -/
theorem sosPhysicalImageReference_descend {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    (physicalFootprintReference (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M)).matching.descend = M.1 := by
  have he : physicalFootprintReference (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M) = physicalHmsosMatchingReference M :=
    footprintReference_eq_of_spin_eq rfl
  rw [he,physicalHmsosMatchingReference_descend]

/-- A tile of the actual matching decodes to one of its unordered edges. -/
theorem sosPeriodicTileEdge_mem_matching {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (t : PeriodicTile n Θ₁ Θ₂) (ht : t ∈ canonicalMatchingTiles M) :
    periodicTileEdge n Θ₁ Θ₂ t ∈ M.subgraph.edgeSet := by
  unfold periodicTileEdge
  rw [SimpleGraph.Subgraph.mem_edgeSet]
  change M.mate t.1 = quotientNeighbor _ t.1 t.2
  rw [M.orientation_spec,(canonicalMatchingTiles_spec M t ht).2]

/-- The source reference-edge predicate is the edge set of its original
quotient matching, rather than an auxiliary containing tiling. -/
theorem sosPhysicalReferenceEdgeSet_eq_matching {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) :
    sosPhysicalReferenceEdgeSet φ = (physicalFootprintReference φ hφ).matching.descend.subgraph.edgeSet := by
  let F := physicalFootprintReference φ hφ
  let M := F.matching.descend
  have fromBlack {v w : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
      (hv : v.2 = true) (hvw : M.mate v = w) : s(v,w) ∈ sosPhysicalReferenceEdgeSet φ := by
    have ht : (v,M.orientation v) ∈ canonicalMatchingTiles M :=
      Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
    obtain ⟨b,hb,hbt⟩ := canonicalMatchingTiles_subset_reference F ht
    refine ⟨b,hb,?_⟩
    have hadj := (monotoneSurface_isPerfectMatching φ.1 F.monotone F.ends).2.1 b hb
    rw [← periodicTileEdge_project n Θ₁ Θ₂ b hadj,hbt]
    change s(v,quotientNeighbor _ v (M.orientation v)) = s(v,w)
    rw [← M.orientation_spec,hvw]
  apply Set.Subset.antisymm
  · rintro e ⟨b,hb,rfl⟩
    have ht := referenceTiles_subset_canonicalMatching F (Set.mem_image_of_mem _ hb)
    have hh := sosPeriodicTileEdge_mem_matching M (projectPeriodicTile n Θ₁ Θ₂ b) ht
    rw [periodicTileEdge_project n Θ₁ Θ₂ b
      ((monotoneSurface_isPerfectMatching φ.1 F.monotone F.ends).2.1 b hb)] at hh
    exact hh
  · intro e he
    induction e using Sym2.inductionOn with
    | hf v w =>
      change M.mate v = w at he
      by_cases hv : v.2 = true
      · exact fromBlack hv he
      · have hw : w.2 = true := by
          rw [← he,M.orientation_spec]
          simp only [quotientNeighbor]
          cases hv' : v.2 <;> simp_all
        have hrev : M.mate w = v := by rw [← he,M.involutive]
        have hh := fromBlack hw hrev
        rwa [Sym2.eq_swap] at hh

/-- The reference-only locality event for the consistently rooted physical
image is literally the event under the actual image-law matching. -/
theorem sosPhysicalImageReference_edges {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    sosPhysicalReferenceEdgeSet (sosPhysicalImageReference M) = M.1.subgraph.edgeSet := by
  rw [sosPhysicalReferenceEdgeSet_eq_matching _ (sosPhysicalImageReference_monotone M),
    sosPhysicalImageReference_descend]

end
end TiltedIsing.Impl.Sos
end

/-!
## Statement

Lean statement, verbatim:

```lean
theorem sosPhysicalImageReference_edges {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    sosPhysicalReferenceEdgeSet (sosPhysicalImageReference M) = M.1.subgraph.edgeSet
```

The volume-selected reference is the consistent root of the actual physical matching. The conclusion identifies the reference-only event edge carrier with that original matching; no auxiliary containing tiling is substituted.

For the complete parent source-clause map, see `ConditionalLocalityNode.lean`.
-/
