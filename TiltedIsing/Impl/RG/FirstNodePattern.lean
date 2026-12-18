-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PropFermionInputPlanar
public import TiltedIsing.Impl.RG.SelectedPatchPatternSupport
import Mathlib.Tactic

/-! # From the admissible planar patterns to selected-patch patterns

The coefficient carrier allows either orientation of an edge. The patch
matrix carrier orients every edge black to white. These conversions
preserve the physical region and the number of occurrences.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Black-to-white coordinates of a honeycomb edge. -/
noncomputable def firstNodeOrientEdge (e : HexVertex × HexVertex) : HexCoord × HexCoord :=
  (tileBlackAnchor e, honeycombNeighborCoord (tileBlackAnchor e) (edgeOrientation e.1 e.2))

theorem firstNodeOrientEdge_endpoints {e : HexVertex × HexVertex}
    (he : honeycomb.Adj e.1 e.2) :
    e = (blackVertex (firstNodeOrientEdge e).1, whiteVertex (firstNodeOrientEdge e).2) ∨
      e = (whiteVertex (firstNodeOrientEdge e).2, blackVertex (firstNodeOrientEdge e).1) :=
  honeycomb_edge_canonical he

theorem firstNodeOrientEdge_black_mem {e : HexVertex × HexVertex}
    (he : honeycomb.Adj e.1 e.2) :
    blackVertex (firstNodeOrientEdge e).1 = e.1 ∨
      blackVertex (firstNodeOrientEdge e).1 = e.2 := by
  rcases firstNodeOrientEdge_endpoints he with h | h
  · exact Or.inl (congrArg Prod.fst h).symm
  · exact Or.inr (congrArg Prod.snd h).symm

theorem firstNodeOrientEdge_white_mem {e : HexVertex × HexVertex}
    (he : honeycomb.Adj e.1 e.2) :
    whiteVertex (firstNodeOrientEdge e).2 = e.1 ∨
      whiteVertex (firstNodeOrientEdge e).2 = e.2 := by
  rcases firstNodeOrientEdge_endpoints he with h | h
  · exact Or.inr (congrArg Prod.snd h).symm
  · exact Or.inl (congrArg Prod.fst h).symm

/-- Reorientation cannot identify two distinct edges of a partial
matching. A shared endpoint already forces equality in that carrier. -/
theorem firstNodePattern_edge_eq_of_shared (P : RGPlanarPattern)
    (e : HexVertex × HexVertex) (he : e ∈ rgPlanarPatternEdges P)
    (f : HexVertex × HexVertex) (hf : f ∈ rgPlanarPatternEdges P)
    (h : (firstNodeOrientEdge e).1 = (firstNodeOrientEdge f).1 ∨
      (firstNodeOrientEdge e).2 = (firstNodeOrientEdge f).2) : e = f := by
  have he' : e ∈ P.1.1 := P.2.1.mem_toFinset.mp he
  have hf' : f ∈ P.1.1 := P.2.1.mem_toFinset.mp hf
  apply P.1.2.2 e he' f hf'
  have hshared (v : HexVertex) (hev : v = e.1 ∨ v = e.2)
      (hfv : v = f.1 ∨ v = f.2) :
      e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 := by
    rcases hev with he | he <;> rcases hfv with hf | hf
    · exact Or.inl (he.symm.trans hf)
    · exact Or.inr (Or.inl (he.symm.trans hf))
    · exact Or.inr (Or.inr (Or.inl (he.symm.trans hf)))
    · exact Or.inr (Or.inr (Or.inr (he.symm.trans hf)))
  rcases h with h | h
  · exact hshared _ (firstNodeOrientEdge_black_mem (P.1.2.1 e he'))
      (h ▸ firstNodeOrientEdge_black_mem (P.1.2.1 f hf'))
  · exact hshared _ (firstNodeOrientEdge_white_mem (P.1.2.1 e he'))
      (h ▸ firstNodeOrientEdge_white_mem (P.1.2.1 f hf'))

/-- The actual finite matching underlying an admissible planar RG
monomial, in the matrix carrier of §5.3 [`sec:first-integration`]. -/
noncomputable def firstNodePattern (P : RGPlanarPattern) : SelectedPatchPattern where
  edges := (rgPlanarPatternEdges P).image firstNodeOrientEdge
  adjacent := by
    intro e he
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp he
    exact (honeycomb_adj_black_iff _ _).mpr ⟨edgeOrientation e.1 e.2, rfl⟩
  black_unique := by
    intro e he f hf h
    obtain ⟨e₀,he₀,heq⟩ := Finset.mem_image.mp he
    obtain ⟨f₀,hf₀,hfq⟩ := Finset.mem_image.mp hf
    subst e
    subst f
    exact congrArg firstNodeOrientEdge (firstNodePattern_edge_eq_of_shared P e₀ he₀ f₀ hf₀ (Or.inl h))
  white_unique := by
    intro e he f hf h
    obtain ⟨e₀,he₀,heq⟩ := Finset.mem_image.mp he
    obtain ⟨f₀,hf₀,hfq⟩ := Finset.mem_image.mp hf
    subst e
    subst f
    exact congrArg firstNodeOrientEdge (firstNodePattern_edge_eq_of_shared P e₀ he₀ f₀ hf₀ (Or.inr h))

theorem firstNodePattern_card (P : RGPlanarPattern) :
    (firstNodePattern P).edges.card = rgPlanarPatternSize P := by
  rw [firstNodePattern, Finset.card_image_iff.mpr]
  · exact rgPlanarPatternEdges_card P
  · intro e he f hf h
    exact firstNodePattern_edge_eq_of_shared P e he f hf (Or.inl (congrArg Prod.fst h))

theorem firstNodeOrientEdge_region {e : HexVertex × HexVertex}
    (he : honeycomb.Adj e.1 e.2) :
    lozengeRegion (blackVertex (firstNodeOrientEdge e).1,
      whiteVertex (firstNodeOrientEdge e).2) = lozengeRegion e := by
  rcases firstNodeOrientEdge_endpoints he with h | h
  · exact congrArg lozengeRegion h.symm
  · calc
      _ = lozengeRegion (whiteVertex (firstNodeOrientEdge e).2,
          blackVertex (firstNodeOrientEdge e).1) := Set.union_comm _ _
      _ = lozengeRegion e := congrArg lozengeRegion h.symm

/-- Reorientation preserves the entire covered region, including tile
boundaries. Thus the fatness condition is literally the same one. -/
theorem firstNodePattern_region (P : RGPlanarPattern) :
    coveredRegion ((firstNodePattern P).tiles : Set _) = coveredRegion P.1.1 := by
  ext x
  constructor
  · intro hx
    obtain ⟨tile,htile,hx⟩ := Set.mem_iUnion₂.mp hx
    change tile ∈ (firstNodePattern P).edges.image (fun f => (blackVertex f.1,whiteVertex f.2)) at htile
    obtain ⟨f,hf,heq⟩ := Finset.mem_image.mp htile
    rw [← heq] at hx
    change f ∈ (rgPlanarPatternEdges P).image firstNodeOrientEdge at hf
    obtain ⟨e,he,heq'⟩ := Finset.mem_image.mp hf
    rw [← heq'] at hx
    have he' := P.2.1.mem_toFinset.mp he
    exact Set.mem_iUnion₂.mpr ⟨e,he', (firstNodeOrientEdge_region (P.1.2.1 e he')) ▸ hx⟩
  · intro hx
    obtain ⟨e,he,hx⟩ := Set.mem_iUnion₂.mp hx
    apply Set.mem_iUnion₂.mpr
    refine ⟨(blackVertex (firstNodeOrientEdge e).1, whiteVertex (firstNodeOrientEdge e).2),
      Finset.mem_image.mpr ⟨firstNodeOrientEdge e,
        Finset.mem_image.mpr ⟨e,P.2.1.mem_toFinset.mpr he,rfl⟩,rfl⟩,?_⟩
    exact (firstNodeOrientEdge_region (P.1.2.1 e he)).symm ▸ hx

end TiltedIsing.Impl.RG
