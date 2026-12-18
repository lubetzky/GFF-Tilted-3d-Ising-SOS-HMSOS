-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedPatch
public import TiltedIsing.Impl.RG.TorusEntropyPatchesPlanarPattern
import TiltedIsing.Impl.RG.TorusFatTransformationLocality
import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
import Mathlib.Tactic

/-! # A canonical projected input in a translated cut chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

/-- If a translated cut cell contains the black centers of an embedded
planar input, the selected pattern of its quotient lift is the original
planar pattern. The canonical patch and cut-open patch constructions then
retain the same slots. This is the comparison of input lifts in
the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem lastMode_movingVacuum_cutOpenPattern_eq
    (T : RGTorusShape) (a b : ℝ) (P : RGPlanarPattern)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex))
    (hcut : ∀ e ∈ rgPlanarPatternEdges P, triangleCenter e.1 ∈ rgTorusHalfOpenCutCell T a b) :
    torusEntropyPatches_cutOpenSelectedPattern T a b (torusFirstTrees_projectPlanarPattern T P hi) =
      firstNodePattern P := by
  classical
  have hLift (e : HexVertex × HexVertex) (he : e ∈ rgPlanarPatternEdges P) :
      rgTorusCutOpenEdgeLift T a b (rgPlanarEdgeOrbit T e) = e := by
    have he' := P.2.1.mem_toFinset.mp he
    have hblack := P.blackFirst e he'
    have hproj :
        quotientHex (rgPeriodLattice T.basis)
          (rgTorusCutOpenEdgeLift T a b (rgPlanarEdgeOrbit T e)).1 =
        quotientHex (rgPeriodLattice T.basis) e.1 := by
      rw [(rgTorusCutOpenEdgeLift_spec T a b _).2.1]
      simp only [rgPlanarEdgeOrbit, hblack, ite_true]
    have hc := rgTorusProjection_injOn_halfOpenCutCell T a b
      (rgTorusCutOpenEdgeLift_spec T a b _).1 (hcut e he)
      (rgTorusProjection_triangleCenter_eq_of_quotientHex_eq T _ _ hproj)
    have hcol := (quotientHex_eq_iff _ _ _).mp hproj |>.2
    have hfst : (rgTorusCutOpenEdgeLift T a b (rgPlanarEdgeOrbit T e)).1 = e.1 := by
      apply Prod.ext _ hcol
      apply Prod.ext
      · exact_mod_cast (show (((rgTorusCutOpenEdgeLift T a b (rgPlanarEdgeOrbit T e)).1.1.1 : ℤ) : ℝ) =
            (e.1.1.1 : ℝ) by
          have h := congrArg Prod.fst hc
          simp only [triangleCenter, hcol, Prod.fst_add, latticePoint, add_right_cancel_iff] at h
          exact h)
      · exact_mod_cast (show (((rgTorusCutOpenEdgeLift T a b (rgPlanarEdgeOrbit T e)).1.1.2 : ℤ) : ℝ) =
            (e.1.1.2 : ℝ) by
          have h := congrArg Prod.snd hc
          simp only [triangleCenter, hcol, Prod.snd_add, latticePoint, add_right_cancel_iff] at h
          exact h)
    refine Prod.ext hfst ?_
    change lozengeNeighbor (rgTorusCutOpenEdgeLift T a b (rgPlanarEdgeOrbit T e)).1
      (edgeOrientation e.1 e.2) = e.2
    rw [hfst, lozengeNeighbor_edgeOrientation (P.1.2.1 e he')]
  have hEdges : rgTorusCutOpenPlanarEdges T a b (torusFirstTrees_projectPlanarPattern T P hi) =
      rgPlanarPatternEdges P := by
    rw [rgTorusCutOpenPlanarEdges, torusFirstStep_projectPlanarPattern_edges, Finset.image_image]
    calc
      _ = (rgPlanarPatternEdges P).image id := Finset.image_congr fun e he => hLift e he
      _ = _ := Finset.image_id
  have hOr (e : HexVertex × HexVertex) (he : e ∈ rgPlanarPatternEdges P) :
      (e.1.1, e.2.1) = firstNodeOrientEdge e := by
    have he' := P.2.1.mem_toFinset.mp he
    rcases firstNodeOrientEdge_endpoints (P.1.2.1 e he') with h | h
    · exact congrArg (fun z : HexVertex × HexVertex => (z.1.1, z.2.1)) h
    · have : e.1.2 = false := congrArg (fun z : HexVertex × HexVertex => z.1.2) h
      rw [P.blackFirst e he'] at this
      contradiction
  have same_edges (X Y : SelectedPatchPattern) (h : X.edges = Y.edges) : X = Y := by
    cases X
    cases Y
    cases h
    rfl
  apply same_edges
  change (rgTorusCutOpenPlanarEdges T a b (torusFirstTrees_projectPlanarPattern T P hi)).image
    (fun e => (e.1.1, e.2.1)) = (rgPlanarPatternEdges P).image firstNodeOrientEdge
  rw [hEdges]
  exact Finset.image_congr hOr

end TiltedIsing.Impl.Transfer
