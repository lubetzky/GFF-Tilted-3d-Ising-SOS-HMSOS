-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedTranslation

/-! # Geometry needed for the component gas

Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]: enlarged patterns are connected; incompatible supports
have overlapping footprints, hence overlapping enlargements.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set Metric SimpleGraph TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Empty retained rows add no tube, so connectivity does not require a
positive cutoff (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
theorem stackEnlargement_connected_of_eq_any_cutoff {ι : Type*} [Fintype ι]
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (T W : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece)
    {L R : ℝ} (hR : 2 ≤ R) (hT : (T : Set _) ⊆ φ)
    (hcover : T = Finset.univ.biUnion (fun i => pieceTiles (pieces i)))
    (hconn : (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected)
    (hW : (W : Set _) = stackEnlargement φ T pieces L R) :
    (honeycomb.induce (triangleSupport W : Set HexVertex)).Connected := by
  classical
  have hTW : T ⊆ W := by
    intro e he
    rw [← Finset.mem_coe, hW]
    exact subset_stackEnlargement φ T pieces L hR hT hcover he
  have hVTW : (triangleSupport T : Set HexVertex) ⊆ triangleSupport W :=
    triangleSupport_mono hTW
  obtain ⟨root⟩ := hconn.nonempty
  apply honeycomb.induce_connected_of_patches root.val (hVTW root.property)
  intro v hv
  obtain ⟨e, he, hve⟩ := (mem_triangleSupport_iff W v).mp hv
  have heW : e ∈ stackEnlargement φ T pieces L R := by rw [← hW]; exact he
  rcases heW with heU | he₀
  · obtain ⟨j, hej⟩ := Set.mem_iUnion.mp heU
    let J := retainedRow pieces L j
    have hJpos : 0 < J.length := by
      by_contra hn
      have hz : J.length = 0 := by omega
      have ht : J.tiles = ∅ := by simp [StraightRow.tiles, hz]
      have hb : rowBallUnion J R = ∅ := by simp [rowBallUnion, triangularBallUnion, ht]
      have hpos := hej.2
      change 0 < diagonalArea (lozengeRegion e ∩ rowBallUnion J R) at hpos
      simp [hb, diagonalArea] at hpos
    let U := (straightTube_finite φ hφ J hR).toFinset
    have hU : (U : Set _) = straightTube φ J R := Set.Finite.coe_toFinset _
    have hconnU : (honeycomb.induce (triangleSupport U : Set HexVertex)).Connected :=
      straightTube_connected φ hφ J hJpos hR
    have hUW : U ⊆ W := by
      intro f hf
      rw [← Finset.mem_coe, hW]
      apply Or.inl
      apply Set.mem_iUnion.mpr
      exact ⟨j, by rwa [← hU]⟩
    have hrowT : (J.tiles : Set (HexVertex × HexVertex)) ⊆ (T : Set (HexVertex × HexVertex)) := by
      intro f hf
      exact retainedRow_tiles_subset T pieces L hcover j hf
    have he₀ : J.tile 0 ∈ J.tiles := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hJpos, rfl⟩
    have he₀T : J.tile 0 ∈ T := hrowT he₀
    have he₀U : J.tile 0 ∈ U := by
      rw [← Finset.mem_coe, hU]
      exact J.tiles_subset_straightTube φ (fun f hf => hT (hrowT hf)) hR he₀
    have hmeet : ((triangleSupport T : Set HexVertex) ∩ triangleSupport U).Nonempty :=
      ⟨(J.tile 0).1, (mem_triangleSupport_iff _ _).mpr ⟨_, he₀T, Or.inl rfl⟩,
        (mem_triangleSupport_iff _ _).mpr ⟨_, he₀U, Or.inl rfl⟩⟩
    have hc := honeycomb.induce_union_connected hconn.preconnected hconnU.preconnected hmeet
    have hsub : (triangleSupport T : Set HexVertex) ∪ triangleSupport U ⊆ triangleSupport W := by
      intro w hw
      exact hw.elim (fun hh => hVTW hh) (fun hh => triangleSupport_mono hUW hh)
    have hvU : v ∈ triangleSupport U :=
      (mem_triangleSupport_iff _ _).mpr ⟨e, by rwa [← hU] at hej, hve⟩
    exact ⟨_, hsub, Or.inl root.property, Or.inr hvU,
      hc.preconnected ⟨root.val, Or.inl root.property⟩ ⟨v, Or.inr hvU⟩⟩
  · have heT := (Finset.mem_sdiff.mp he₀).1
    have hvT : v ∈ triangleSupport T := (mem_triangleSupport_iff _ _).mpr ⟨e, heT, hve⟩
    exact ⟨_, hVTW, root.property, hvT, hconn.preconnected root ⟨v, hvT⟩⟩

/-- Each genuine defect enlargement is connected (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
theorem enlargedPattern_connected (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (D : Finset Square) (hD : IsPlanarDefectSupport D) :
    (honeycomb.induce (triangleSupport (enlargedPattern φ β hR D) : Set HexVertex)).Connected := by
  have hc := footprintStackPattern_connected φ.spin φ.monotone (φ.ends 2) D hD.1 hD.2
  by_cases hg : ((footprintStackPattern φ.spin D).card : ℝ) < historyBudget β * D.card
  · have he : enlargedPattern φ β hR D = footprintStackPattern φ.spin D := by
      unfold enlargedPattern enlargedPatternAtScales
      exact if_pos hg
    rw [he]
    exact hc
  · have he : enlargedPattern φ β hR D =
        footprintStackWitness φ.spin φ.monotone φ.ends D (historyLength β) (historyRadius β) hR := by
      unfold enlargedPattern enlargedPatternAtScales
      exact if_neg hg
    rw [he]
    exact stackEnlargement_connected_of_eq_any_cutoff φ.tiling φ.isPerfectMatching
      (footprintStackPattern φ.spin D) _ (footprintStackPieces φ.spin D) hR
      (footprintStackPattern_in_tiling φ.spin φ.monotone φ.ends D)
      (footprintStackPieces_cover φ.spin D) hc
      (footprintStackWitness_coe φ.spin φ.monotone φ.ends D _ _ hR)

/-- Incompatible supports share a reference dot in their radius-two
footprints, as used in Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]. -/
theorem incompatible_footprints_overlap (φ : PlanarFootprintReference)
    (D E : Finset Square) (hDE : footprintIncompatible D E) :
    ¬ Disjoint (footprintStackPattern φ.spin D) (footprintStackPattern φ.spin E) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hDE
  have hxD := footprintStack_support_mem_neighborhood D hx
  have hxE : x ∈ footprintStackNeighborhood E := by
    apply Finset.mem_biUnion.mpr
    refine ⟨y,hy,?_⟩
    rcases hxy with h | h
    · subst y
      simp [footprintSquareBlock, Prod.le_def]
    · have h1 := le_max_left (x.1-y.1).natAbs (x.2-y.2).natAbs
      have h2 := le_max_right (x.1-y.1).natAbs (x.2-y.2).natAbs
      rw [h.2] at h1 h2
      simp only [footprintSquareBlock, Finset.mem_Icc, Prod.le_def]
      omega
  exact Finset.not_disjoint_iff.mpr ⟨planarFootprintDot φ.spin x,
    planarFootprintDot_mem φ.spin D hxD,planarFootprintDot_mem φ.spin E hxE⟩

theorem disjoint_enlargements_compatible (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (D E : Finset Square)
    (hd : Disjoint (enlargedPattern φ β hR D) (enlargedPattern φ β hR E)) :
    ¬ footprintIncompatible D E := by
  intro hi
  apply incompatible_footprints_overlap φ D E hi
  exact hd.mono
    (footprintStackPattern_subset_enlargedPatternAtScales φ _ _ _ hR D)
    (footprintStackPattern_subset_enlargedPatternAtScales φ _ _ _ hR E)

end
end TiltedIsing.Impl.Lozenge
