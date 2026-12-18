-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchGlobalAssembly
public import TiltedIsing.Impl.RG.SelectedPatchFatCoverage
import Mathlib.Tactic

/-! # Finite physical pattern supports for the fat determinant argument

§5.1 [`sec:fat-determinant`]: a pattern is a finite set of disjoint dimers, with
one black and one white endpoint per dimer. Coordinates here orient
each edge black to white; no extendability or connectivity is assumed.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- The finite disjoint-dimer carrier used in the proof of Proposition 5.5 [`prop:fat_pattern`]. Empty and disconnected partial matchings are allowed. -/
structure SelectedPatchPattern where
  edges : Finset (HexCoord × HexCoord)
  adjacent : ∀ e ∈ edges, honeycomb.Adj (blackVertex e.1) (whiteVertex e.2)
  black_unique : ∀ e ∈ edges, ∀ f ∈ edges, e.1 = f.1 → e = f
  white_unique : ∀ e ∈ edges, ∀ f ∈ edges, e.2 = f.2 → e = f

/-- Black coordinates of the actual pattern. -/
@[expose] def SelectedPatchPattern.black (P : SelectedPatchPattern) : Finset HexCoord :=
  P.edges.image Prod.fst

/-- White coordinates of the actual pattern. -/
@[expose] def SelectedPatchPattern.white (P : SelectedPatchPattern) : Finset HexCoord :=
  P.edges.image Prod.snd

/-- Actual oriented honeycomb edges, on the triangle carrier. -/
@[expose] def SelectedPatchPattern.tiles (P : SelectedPatchPattern) : Finset (HexVertex × HexVertex) :=
  P.edges.image fun e => (blackVertex e.1,whiteVertex e.2)

theorem selectedPatchPattern_black_card (P : SelectedPatchPattern) : P.black.card = P.edges.card :=
  Finset.card_image_iff.mpr P.black_unique

theorem selectedPatchPattern_white_card (P : SelectedPatchPattern) : P.white.card = P.edges.card :=
  Finset.card_image_iff.mpr P.white_unique

theorem selectedPatchPattern_tiles_card (P : SelectedPatchPattern) : P.tiles.card = P.edges.card := by
  apply Finset.card_image_of_injective
  intro e f h
  exact Prod.ext (congrArg (fun z : HexVertex × HexVertex => z.1.1) h)
    (congrArg (fun z : HexVertex × HexVertex => z.2.1) h)

theorem selectedPatchPattern_tiles_adjacent (P : SelectedPatchPattern) :
    ∀ e ∈ P.tiles, honeycomb.Adj e.1 e.2 := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
  exact P.adjacent f hf

theorem selectedPatchPattern_tiles_disjoint (P : SelectedPatchPattern) :
    ∀ e ∈ P.tiles, ∀ f ∈ P.tiles,
      (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f := by
  intro e he f hf h
  obtain ⟨e,heE,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨f,hfE,rfl⟩ := Finset.mem_image.mp hf
  have h' : e.1 = f.1 ∨ e.2 = f.2 := by
    simpa [blackVertex,whiteVertex,Prod.ext_iff] using h
  have heq : e = f := h'.elim (P.black_unique e heE f hfE) (P.white_unique e heE f hfE)
  rw [heq]

/-- The geometric triangle support and the matrix's physical color
classes are exactly the same finite set. -/
theorem selectedPatchPattern_triangleSupport (P : SelectedPatchPattern) :
    triangleSupport P.tiles = selectedPatchAmbientVertices P.black P.white := by
  ext v
  constructor
  · intro hv
    obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨e,heE,rfl⟩ := Finset.mem_image.mp he
    have hv' : v = blackVertex e.1 ∨ v = whiteVertex e.2 := by simpa using hve
    rcases hv' with rfl | rfl
    · apply Finset.mem_union_left
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨e,heE,rfl⟩,by simp [blackVertex]⟩
    · apply Finset.mem_union_right
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨e,heE,rfl⟩,by simp [whiteVertex]⟩
  · intro hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨hv,hc⟩ := Finset.mem_product.mp hv
      obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hv
      have he' : v = blackVertex e.1 := Prod.ext heq.symm (Finset.mem_singleton.mp hc)
      apply Finset.mem_biUnion.mpr
      exact ⟨(blackVertex e.1,whiteVertex e.2),Finset.mem_image.mpr ⟨e,he,rfl⟩,by simp [he']⟩
    · obtain ⟨hv,hc⟩ := Finset.mem_product.mp hv
      obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hv
      have he' : v = whiteVertex e.2 := Prod.ext heq.symm (Finset.mem_singleton.mp hc)
      apply Finset.mem_biUnion.mpr
      exact ⟨(blackVertex e.1,whiteVertex e.2),Finset.mem_image.mpr ⟨e,he,rfl⟩,by simp [he']⟩

theorem selectedPatchPattern_triangleSupport_card (P : SelectedPatchPattern) :
    (triangleSupport P.tiles).card = 2*P.edges.card := by
  rw [selectedPatchPattern_triangleSupport,selectedPatchAmbientVertices,Finset.card_union_of_disjoint]
  · simp [selectedPatchPattern_black_card,selectedPatchPattern_white_card]
    omega
  · apply Finset.disjoint_left.mpr
    intro v hv hw
    have ht : v.2 = true := Finset.mem_singleton.mp (Finset.mem_product.mp hv).2
    have hf : v.2 = false := Finset.mem_singleton.mp (Finset.mem_product.mp hw).2
    exact Bool.noConfusion (ht.symm.trans hf)

end TiltedIsing.Impl.RG
