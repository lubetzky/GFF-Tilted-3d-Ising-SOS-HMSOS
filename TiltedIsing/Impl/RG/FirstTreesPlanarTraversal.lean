-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatchSupport
public import TiltedIsing.Impl.RG.FirstTreesSupportTraversal
import Mathlib.Tactic

/-! # Linear-cost traversal of actual planar RG input supports

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The graph is the actual honeycomb graph on the
source pattern support. Its reflected Fourier coordinates are the
same ones used by the transformed covariance and external legs.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Original planar input vertices in the actual reflected Fourier
coordinates, retaining the two physical colors as field labels. -/
def firstTreePlanarOccurrence (x : HexVertex) : FieldOccurrence :=
  (if x.2 then 0 else 1, selectedPatchFourierCoord (-x.1))

private theorem forward_cost {x y : HexVertex} (h : honeycombForward x y) :
    occurrenceEdgeCost (firstTreePlanarOccurrence x) (firstTreePlanarOccurrence y) ≤ 2 := by
  rcases x with ⟨z,b⟩
  rcases y with ⟨w,c⟩
  obtain ⟨hb,hc,i,hi⟩ := h
  change b = true at hb
  change c = false at hc
  change w = honeycombNeighborCoord z i at hi
  subst b; subst c; subst w
  fin_cases i <;>
    norm_num [occurrenceEdgeCost,firstTreePlanarOccurrence,selectedPatchFourierCoord,
      honeycombNeighborCoord,Real.sqrt_le_iff]

/-- Every actual honeycomb support edge has uniformly bounded
stretched Euclidean length after the Fourier-coordinate reflection. -/
theorem firstTreePlanarOccurrence_edge_bound {x y : HexVertex} (h : honeycomb.Adj x y) :
    occurrenceEdgeCost (firstTreePlanarOccurrence x) (firstTreePlanarOccurrence y) ≤ 2 := by
  rcases h with h | h
  · exact forward_cost h
  · have h' := forward_cost h
    simpa only [firstTreeOccurrenceEdgeCost_eq,norm_sub_rev] using h'

/-- Every actual nonempty connected RG input has a covering traversal
with cost linear in its number of dimers. The root can be any actual
input occurrence, as required when marking an external field. -/
theorem firstTreePlanarPattern_exists_plan (P : RGPlanarPattern) (root : HexVertex)
    (hroot : root ∈ rgPlanarPatternSupportFinset P) :
    ∃ p : FirstTreeTraversalPlan,
      p.root = firstTreePlanarOccurrence root ∧
      p.support = (rgPlanarPatternSupportFinset P).image firstTreePlanarOccurrence ∧
      p.cost ≤ 4*(rgPlanarPatternSize P : ℝ) := by
  let G := honeycomb.induce (↑(rgPlanarPatternSupportFinset P) : Set HexVertex)
  have hG : G.Connected := by
    let e : (rgPlanarPatternSupport P.1) ≃
        (↑(rgPlanarPatternSupportFinset P) : Set HexVertex) :=
      { toFun := fun x => ⟨x.val, by
          rw [rgPlanarPatternSupportFinset_coe]
          exact x.property⟩
        invFun := fun x => ⟨x.val, by
          rw [← rgPlanarPatternSupportFinset_coe P]
          exact x.property⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
    let iso : honeycomb.induce (rgPlanarPatternSupport P.1) ≃g G :=
      { toEquiv := e
        map_rel_iff' := by intro x y; rfl }
    exact iso.connected_iff.mp P.property.2.2
  obtain ⟨p,hpr,hps,hpc⟩ := firstTreeSupport_exists_plan G hG
    (fun x => firstTreePlanarOccurrence x.val) 2 (by norm_num)
    (fun x y hxy => firstTreePlanarOccurrence_edge_bound hxy) ⟨root,hroot⟩
  refine ⟨p,hpr,?_,?_⟩
  · rw [hps]
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
  · have hc : Fintype.card (↑(rgPlanarPatternSupportFinset P) : Set HexVertex) =
        2*rgPlanarPatternSize P := by
      let e : (↑(rgPlanarPatternSupportFinset P) : Set HexVertex) ≃
          (rgPlanarPatternSupportFinset P) :=
        { toFun := fun x => ⟨x.val,x.property⟩
          invFun := fun x => ⟨x.val,x.property⟩
          left_inv := fun x => rfl
          right_inv := fun x => rfl }
      rw [Fintype.card_congr e,Fintype.card_coe,rgPlanarPatternSupportFinset_card]
    rw [hc,Nat.cast_mul,Nat.cast_ofNat] at hpc
    linarith

end TiltedIsing.Impl.RG
