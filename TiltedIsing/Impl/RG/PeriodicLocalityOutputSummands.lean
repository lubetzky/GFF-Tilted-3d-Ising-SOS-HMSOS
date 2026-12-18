-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityOutputFamilies

/-! # Exact summand tests in the finite output chart

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Compatibility, overlap connectedness and exact union
are compared on the original full coefficient predicates.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance outputSummandSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance outputSummandSupportEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (Finset (TransverseTorus n Θ₁ Θ₂)) := Classical.decEq _
local instance outputSummandTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Injective projection reflects exact union equality inside a tile chart. -/
theorem image_eq_iff_of_finset_chart {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (f : α → γ) (T V : Finset α) (hT : Set.InjOn f (T : Set α)) (hV : V ⊆ T) :
    T.image f = V.image f ↔ V = T := by
  constructor
  · intro he
    apply Finset.Subset.antisymm hV
    intro t ht
    have hi : f t ∈ V.image f := he ▸ Finset.mem_image.mpr ⟨t,ht,rfl⟩
    obtain ⟨v,hv,hvt⟩ := Finset.mem_image.mp hi
    exact hT (hV hv) ht hvt ▸ hv
  · rintro rfl
    rfl

/-- All actual summand restrictions agree once the family lies in the
common support and output charts. Nonemptiness on the planar side is
recovered from overlap connectedness on the periodic side. -/
theorem chartFamily_summand_iff {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (U : Finset Square) (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (T : Finset (HexVertex × HexVertex)) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hT : Set.InjOn (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) (T : Set _))
    (hTP : T.image (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) = P)
    (F : Finset (Finset Square)) (hF : ∀ S ∈ F, S ⊆ U)
    (hN : ∀ S ∈ F, EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood S))
    (hST : ∀ S ∈ F, enlargedPattern (periodicSortingPlanarReference φ) β hR S ⊆ T) :
    IsPeriodicMixedSummand φ (historyBudget β) (historyLength β) (historyRadius β) hR P
      (chartFamilyProject (periodicFootprintQuotient n Θ₁ Θ₂) F) ↔
      IsPlanarMixedSummand (periodicSortingPlanarReference φ) β hR T F := by
  classical
  have hconn := (chartFamilyOverlapIso φ β hR U hU T hT F hF hN hST).connected_iff
  have hcompat := chartFamilyProject_compatible_iff U hU F hF
  have hconnected := chartFamilyProject_connected_iff U hU F hF
  have hsub : F.biUnion (enlargedPattern (periodicSortingPlanarReference φ) β hR) ⊆ T := by
    intro e he
    obtain ⟨S,hS,he⟩ := Finset.mem_biUnion.mp he
    exact hST S hS he
  have hunion : P = (chartFamilyProject (periodicFootprintQuotient n Θ₁ Θ₂) F).biUnion
      (fun Q => periodicEnlargedFootprint φ Q (historyBudget β) (historyLength β)
        (historyRadius β) hR) ↔
      F.biUnion (enlargedPattern (periodicSortingPlanarReference φ) β hR) = T := by
    rw [chartFamily_enlarged_biUnion φ β hR F hN,← hTP]
    exact image_eq_iff_of_finset_chart _ T _ hT hsub
  constructor
  · rintro ⟨hc,hco,ho,hu⟩
    have ho' := hconn.mpr ho
    have hne : F.Nonempty := by
      obtain ⟨S⟩ := ho'.nonempty
      exact ⟨S.val,S.property⟩
    exact ⟨hne,hconnected.mp hc,(hcompat.mp hco),ho',hunion.mp hu⟩
  · rintro ⟨_,hc,hco,ho,hu⟩
    exact ⟨hconnected.mpr hc,hcompat.mpr hco,hconn.mp ho,hunion.mpr hu⟩

end
end TiltedIsing.Impl.RG

