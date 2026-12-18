-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesCombinedInputs
public import TiltedIsing.Impl.RG.FirstTreesCanonicalPatchSpatial
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic

/-! # The physical connected pattern of each mixed source vertex

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. A pure edge source is a genuine one-dimer connected
pattern, so it obeys the same spatial traversal estimates as an
interaction vertex. No support geometry is assumed for the mixed family.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- The source's original single dimer as a planar RG pattern. -/
noncomputable def firstSourceFreePattern (e : FirstSourceEdge) : RGPlanarPattern := by
  let edge := (blackVertex e.1,whiteVertex (honeycombNeighborCoord e.1 e.2))
  have hadj : honeycomb.Adj edge.1 edge.2 :=
    (honeycomb_adj_black_iff _ _).mpr ⟨e.2,rfl⟩
  let P : LozengePattern := ⟨{edge}, by
    constructor
    · intro f hf
      simpa only [Set.mem_singleton_iff.mp hf] using hadj
    · intro f hf g hg _
      exact (Set.mem_singleton_iff.mp hf).trans (Set.mem_singleton_iff.mp hg).symm⟩
  refine ⟨P, Set.finite_singleton _, ?_, ?_⟩
  · intro f hf
    change f ∈ ({edge} : Set _) at hf
    rcases Set.mem_singleton_iff.mp hf with rfl
    rfl
  · have hs : rgPlanarPatternSupport P = {edge.1,edge.2} := by
      ext x
      simp [rgPlanarPatternSupport,P,eq_comm]
    rw [hs]
    exact SimpleGraph.induce_pair_connected_of_adj hadj

theorem firstSourceFreePattern_support (e : FirstSourceEdge) :
    rgPlanarPatternSupportFinset (firstSourceFreePattern e) = firstSourceFreeSupport e := by
  apply Finset.coe_injective
  rw [rgPlanarPatternSupportFinset_coe]
  ext x
  simp [firstSourceFreePattern,rgPlanarPatternSupport,firstSourceFreeSupport,eq_comm]

theorem firstSourceFreePattern_size (e : FirstSourceEdge) :
    rgPlanarPatternSize (firstSourceFreePattern e) = 1 := by
  simp [rgPlanarPatternSize,firstSourceFreePattern]

/-- The original planar support of either kind of complete vertex. -/
noncomputable def firstSourceCombinedPattern : FirstSourceCombinedInput → RGPlanarPattern
  | .inl p => p.1
  | .inr e => firstSourceFreePattern e

theorem firstSourceCombinedPattern_support (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (p : FirstSourceCombinedInput) :
    firstTreePatchSupport (firstSourceCombinedData L T p).2.2 =
      (rgPlanarPatternSupportFinset (firstSourceCombinedPattern p)).image firstTreePatchVertexEquiv := by
  cases p with
  | inl p => exact firstTreeCanonicalInputData_support L T p
  | inr e =>
    change firstTreePatchSupport (firstSourceFreePatch e) = _
    change firstTreePatchSupport (firstSourceFreePatch e) =
      (rgPlanarPatternSupportFinset (firstSourceFreePattern e)).image firstTreePatchVertexEquiv
    rw [firstSourceFreePattern_support]
    exact firstSourceFreePatch_support e

end TiltedIsing.Impl.RG
