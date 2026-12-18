-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgSmallLift

/-! # Total common bulk on the generic planar carrier

Remark 4.5 [`rem:rg-sources`]; §6.2.3 [`sec:hmsos-rooting`]. Geometric lifting covers the zero
nonextendable branch as well as the physical-reference branch.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical
local instance hmsosRgCommonBulkTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance hmsosRgCommonBulkVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- A geometric lift preserves the actual number of lozenges. -/
theorem HmsosRgSmallLift.card {n Θ₁ Θ₂ : ℕ+} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (L : HmsosRgSmallLift P) : rgPlanarPatternSize L.pattern = P.card := by
  calc
    rgPlanarPatternSize L.pattern = (hmsosRgPlanarEdges L.pattern).card :=
      (hmsosRgPlanarEdges_card L.pattern).symm
    _ = ((hmsosRgPlanarEdges L.pattern).image
      (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e))).card :=
      (Finset.card_image_of_injOn L.injective).symm
    _ = P.card := congrArg Finset.card L.projects

/-- The fixed small-diameter test supplies a planar partial-matching lift
without an extendability premise. -/
theorem smallCanonicalPattern_geometricLift
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hP : PeriodicBlackAnchored P)
    (hm : TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ P))
    (hc : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected)
    (hs : IsSmallCanonicalPattern K hK P) : Nonempty (HmsosRgSmallLift P) := by
  have hne : P.Nonempty := by
    by_contra he
    have he : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    obtain ⟨v⟩ := hc.nonempty
    simpa [he,periodicPatternSupport] using v.2
  obtain ⟨t,ht⟩ := hne
  obtain ⟨e,he,hblack,hproj⟩ := periodicBlackTile_exists_edge t (hP t ht)
  let center := triangleCenter e.1
  let D := periodicLocalityCutoff K hK*(n : ℕ)
  have hnR : (1000 : ℝ) ≤ (n : ℕ) := by exact_mod_cast hn
  have hperiod : 6*(D+2) < (n : ℕ) := by
    have hη := periodicLocalityCutoff_le K hK
    have hnpos : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
    have hh := mul_le_mul_of_nonneg_right hη hnpos.le
    dsimp [D]
    linarith
  exact hmsosRgSmallLift_exists P hP hm hc center D hperiod hs
    (selectedTile_centroid_mem_region P e he (hproj ▸ ht) e.1 (Or.inl rfl))

/-- Every small generic partial matching has its fixed planar coefficient,
including when its coefficient is zero because it has no HMSOS extension. -/
theorem canonicalCoefficients_commonBulk
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ)) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hP : PeriodicBlackAnchored P)
    (hm : TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ P))
    (hc : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected)
    (hs : IsSmallCanonicalPattern K hK P) :
    ∃ L : HmsosRgSmallLift P,
      canonicalCoefficients K hK β hR P = hmsosRgPlanarParts β hR L.pattern := by
  by_cases he : Nonempty (CanonicalPlanarExtension P)
  · let E := Classical.choice he
    refine ⟨E.rgSmallLift,?_⟩
    rw [E.rgSmallLift_parts β hR]
    exact canonicalCoefficients_small_eq K hK hn β hR P hs E
  · obtain ⟨L⟩ := smallCanonicalPattern_geometricLift K hK hn P hP hm hc hs
    have hnon : ¬ HmsosRgPlanarExtendable L.pattern := by
      rintro ⟨φ,hφ⟩
      exact he ⟨L.extension φ hφ⟩
    refine ⟨L,?_⟩
    rw [canonicalCoefficients_small_unextendable K hK β hR P hs he]
    simp only [hmsosRgPlanarParts,dif_neg hnon]

end
end TiltedIsing.Impl.RG
