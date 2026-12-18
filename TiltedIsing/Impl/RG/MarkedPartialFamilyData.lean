-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialPatternCode

/-! # The complete source constituent data on arbitrary partial matchings

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. The output need not extend to a reference tiling;
constituent presentations are chosen individually and never counted.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set
noncomputable section
open scoped Classical
local instance partialFamilyVertexEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _
local instance partialFamilyTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Constituent six-class presentations produce the merged partial data,
with no hypothesis of extendability of the final pattern. -/
theorem partialMarkedFamilyUnion_data {ι : Type} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (K β : ℝ)
    (U G : Finset (PeriodicTile n Θ₁ Θ₂)) (P : ι → Finset (PeriodicTile n Θ₁ Θ₂))
    (hU : PeriodicBlackAnchored U)
    (hmatch : TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ U))
    (hdecomp : U = (Finset.univ.biUnion P) ∪ G)
    (hmem : ∀ j, periodicTilePattern n Θ₁ Θ₂ (P j) ∈ markedWitnessFamily K β n Θ₁ Θ₂)
    (hsum : (∑ j, ((P j).card : ℝ)) ≤ 2*U.card)
    (hG : (G.card : ℝ) ≤ historyThinThreshold β * U.card)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hroot : root ∈ periodicPatternSupport n Θ₁ Θ₂ U)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected) :
    Nonempty (PartialMarkedUnionData n Θ₁ Θ₂ (historyRadius β)
      (K*(historyThinThreshold β+historyLength β/historyBudget β))
      (K*historyRadius β^2/historyLength β) (historyThinThreshold β) 2
      (periodicTilePattern n Θ₁ Θ₂ U) root) := by
  classical
  have hPU (j : ι) : P j ⊆ U := by
    intro e he
    rw [hdecomp]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,he⟩)
  have hGU : G ⊆ U := by rw [hdecomp]; exact Finset.subset_union_right
  have hcard (V : Finset (PeriodicTile n Θ₁ Θ₂)) (hV : V ⊆ U) :
      (periodicTilePattern n Θ₁ Θ₂ V).card = V.card :=
    periodicTilePattern_card_black (fun e he => hU e (hV he))
  choose roots pp hpp using fun j => (hmem j).2
  have heq : periodicTilePattern n Θ₁ Θ₂ U =
      (Finset.univ.biUnion fun j => (pp j).tiles) ∪ periodicTilePattern n Θ₁ Θ₂ G := by
    simp_rw [hpp]
    rw [hdecomp]
    ext e
    simp only [periodicTilePattern,Finset.mem_image,Finset.mem_union,Finset.mem_biUnion,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨q,(⟨j,hq⟩ | hq),he⟩
      · exact Or.inl ⟨j,q,hq,he⟩
      · exact Or.inr ⟨q,hq,he⟩
    · rintro (⟨j,q,hq,he⟩ | ⟨q,hq,he⟩)
      · exact ⟨q,Or.inl ⟨j,hq⟩,he⟩
      · exact ⟨q,Or.inr hq,he⟩
  refine ⟨{
    Index := ι
    finiteIndex := inferInstance
    sizes := fun j => (periodicTilePattern n Θ₁ Θ₂ (P j)).card
    roots := roots
    parts := pp
    thin := periodicTilePattern n Θ₁ Θ₂ G
    union_eq := heq
    matching := hmatch
    connected := by rw [periodicTilePattern_support]; exact hconn
    rooted := by simpa only [periodicTilePattern_support] using hroot
    mass_le := ?_
    thin_le := ?_
    }⟩
  · change (∑ j : ι, ((periodicTilePattern n Θ₁ Θ₂ (P j)).card : ℝ)) ≤
      2*(periodicTilePattern n Θ₁ Θ₂ U).card
    simpa only [hcard _ (Finset.Subset.refl _),hcard _ (hPU _)] using hsum
  · simpa only [hcard _ (Finset.Subset.refl _),hcard _ hGU] using hG

end
end TiltedIsing.Impl.RG

