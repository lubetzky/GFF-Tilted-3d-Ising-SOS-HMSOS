-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialMatchingAreaSum

/-! # Fatness of merged supports for arbitrary partial matchings

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. Constituent six-class presentations
may use unrelated reference tilings; the final connected partial matching
need not have an extension to any reference tiling.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set
noncomputable section
local instance partialFatnessVertexEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _
local instance partialFatnessTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The merged ball-core fatness estimate on the complete partial-matching
carrier, with no perfect matching extending U among the hypotheses. -/
theorem markedFamilyUnion_isFatTorus_partialMatching {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (K β : ℝ) (hK : 0 ≤ K) (hβ : 0 ≤ β)
    (hR : 2 ≤ historyRadius β)
    (U G : Finset (PeriodicTile n Θ₁ Θ₂)) (P : ι → Finset (PeriodicTile n Θ₁ Θ₂))
    (hU : PeriodicBlackAnchored U)
    (hmatch : TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ U))
    (hdecomp : U = (Finset.univ.biUnion P) ∪ G)
    (hmem : ∀ j, periodicTilePattern n Θ₁ Θ₂ (P j) ∈ markedWitnessFamily K β n Θ₁ Θ₂)
    (hs : (∑ j, ((P j).card : ℝ)) ≤ 2 * U.card)
    (hG : (G.card : ℝ) ≤ historyThinThreshold β * U.card) :
    ∃ (hε : 0 < markedMergedFatnessError K β) (hr : 0 < historyRadius β / 2),
      IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ U : Set _)
        ⟨markedMergedFatnessError K β,hε⟩ ⟨historyRadius β / 2,hr⟩ := by
  let δ := K * (historyThinThreshold β + historyLength β / historyBudget β)
  have hd : 0 ≤ historyThinThreshold β := Real.rpow_nonneg hβ _
  have hδ : 0 ≤ δ := mul_nonneg hK (add_nonneg hd (by
    unfold historyLength historyBudget
    positivity))
  have hRp : 0 < historyRadius β := by linarith
  have he : 0 < 70 / historyRadius β + 32 * δ := by positivity
  have hr : 0 < historyRadius β / 2 := by linarith
  have hε : 0 < markedMergedFatnessError K β := by
    change 0 < 64 * (70 / historyRadius β + 32 * δ) + 32 * historyThinThreshold β
    positivity
  have hPU (j : ι) : P j ⊆ U := by
    intro e he
    rw [hdecomp]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,he⟩)
  have hPmatch (j : ι) : TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ (P j)) :=
    periodicLozengeMatching_mono (Finset.image_subset_image (hPU j)) hmatch
  have hfat (j : ι) : IsFatTorus n Θ₁ Θ₂
      (periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ (P j)))
      ⟨70 / historyRadius β + 32 * δ,he⟩ ⟨historyRadius β / 2,hr⟩ := by
    obtain ⟨_,root,p,hp⟩ := hmem j
    have hf := p.isFatTorus hR hδ
    rw [hp] at hf
    unfold IsFatTorusPattern at hf
    rw [partialMatching_coveredRegion (P j) (hPmatch j)] at hf
    exact hf
  have hsum := partialMatching_family_areaSum n Θ₁ Θ₂ U P hU hmatch 2 (by norm_num) hs
  have hg := partialMatching_remainder_area n Θ₁ Θ₂ U G hU hmatch hd hG
  refine ⟨hε,hr,?_⟩
  unfold IsFatTorusPattern
  rw [partialMatching_coveredRegion U hmatch]
  apply isFatTorus_finite_union_of_areaSum n Θ₁ Θ₂
    (fun j => periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ (P j)))
    (periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ G)) _
    ⟨70 / historyRadius β + 32 * δ,he⟩ ⟨historyRadius β / 2,hr⟩
    ⟨markedMergedFatnessError K β,hε⟩ 64 (32 * historyThinThreshold β)
    (by norm_num) (mul_nonneg (by norm_num) hd) hfat
  · rw [hdecomp,periodicPatternSupport_union n Θ₁ Θ₂]
    have hh := periodicCoveredSupportRegion_union n Θ₁ Θ₂
      (periodicPatternSupport n Θ₁ Θ₂ (Finset.univ.biUnion P))
      (periodicPatternSupport n Θ₁ Θ₂ G)
    rw [markedCoveredRegion_biUnion n Θ₁ Θ₂ P] at hh
    convert hh using 1
    congr 1
    ext v
    simp only [Finset.mem_union]
  · simpa only [show (32 : ℝ) * 2 = 64 by norm_num] using hsum
  · exact hg
  · dsimp [markedMergedFatnessError,δ]
    ring_nf
    exact le_rfl

end
end TiltedIsing.Impl.RG

