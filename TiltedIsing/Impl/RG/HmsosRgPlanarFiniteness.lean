-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgPlanarCounts

/-! # Finiteness of rooted generic planar patterns

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]; §4 [`sec:model-grassmann`]. The connected support has at most twice the
tile count; the finite animal code contains every ordered edge set.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical

/-- Every rooted size class in the generic planar carrier is finite,
independently of the coefficient filter. -/
theorem hmsosRgPlanarRooted_finite (root : HexVertex) (s : ℕ)
    (family : RGPlanarPattern → Prop) : (rgPlanarRootedPatterns root s family).Finite := by
  apply Set.Finite.of_injOn (f := hmsosRgPlanarEdges)
    (t := (rootedHoneycombPatternCodes root (2*s) : Set _))
  · rintro P ⟨hcard,hfam,hroot⟩
    let F := hmsosRgPlanarEdges P
    have hcardF : F.card = s := (hmsosRgPlanarEdges_card P).trans hcard
    have hr : root ∈ triangleSupport F := by
      change root ∈ (triangleSupport (hmsosRgPlanarEdges P) : Set HexVertex)
      rw [hmsosRgPlanarEdges_support]
      exact hroot
    apply Finset.mem_biUnion.mpr
    refine ⟨triangleSupport F,?_,Finset.mem_powerset.mpr ?_⟩
    · apply Finset.mem_biUnion.mpr
      refine ⟨(triangleSupport F).card,Finset.mem_range.mpr ?_,?_⟩
      · have hh := card_triangleSupport_le F
        omega
      · apply (Set.Finite.mem_toFinset _).mpr
        exact ⟨rfl,hr,hmsosRgPlanarEdges_connected P⟩
    · intro e he
      apply Finset.mem_biUnion.mpr
      refine ⟨e.1,(mem_triangleSupport_iff _ _).mpr ⟨e,he,Or.inl rfl⟩,?_⟩
      apply Finset.mem_image.mpr
      exact ⟨e.2,(Set.Finite.mem_toFinset _).mpr
        (P.1.2.1 e (P.2.1.mem_toFinset.mp he)),rfl⟩
  · exact fun P _ Q _ h => hmsosRgPlanarEdges_injective h
  · exact Finset.finite_toSet _

end
end TiltedIsing.Impl.RG
