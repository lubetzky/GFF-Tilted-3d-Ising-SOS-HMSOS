-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalSupportTranslation

/-! # Translation preserves the periodic enlargement and summand allocation

§3.1.4 [`sec:hmsos-rg-input`]; §4.1.1 [`sec:canonical-extension`]. Counts are unchanged by the actual
support and pattern bijections, so the good/bad decision is unchanged.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance canonicalEnlargementSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance canonicalEnlargementTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Translation neither duplicates nor deletes quotient support sites. -/
theorem canonicalSupportTranslation_card {n Θ₁ Θ₂ : ℕ+}
    (v : Cube) (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    (canonicalSupportTranslation v D).card = D.card := by
  exact Finset.card_image_of_injective _ (fun x y h => sub_left_inj.mp h)

/-- The support map used in the actual coefficient family reindexing. -/
def canonicalSupportTranslationEquiv {n Θ₁ Θ₂ : ℕ+} (v : Cube) :
    Finset (TransverseTorus n Θ₁ Θ₂) ≃ Finset (TransverseTorus n Θ₁ Θ₂) where
  toFun := canonicalSupportTranslation v
  invFun := canonicalSupportTranslation (-v)
  left_inv := canonicalSupportTranslation_inverse v
  right_inv D := by simpa only [neg_neg] using canonicalSupportTranslation_inverse (-v) D

/-- The good/bad footprint decision is spatially invariant. -/
theorem periodicFootprintBad_latticeShift_iff {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube) (B : ℝ)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    periodicFootprintBad (periodicReferenceSortedShift φ v) B (canonicalSupportTranslation v D) ↔
      periodicFootprintBad φ B D := by
  simp only [periodicFootprintBad,canonicalSupportTranslation_card,
    periodicFootprintPattern_latticeShift,canonicalPatternTranslation,
    Equiv.finsetCongr_apply,Finset.card_map]

/-- Both actual enlargement branches commute with spatial translation,
including every tube retained in the bad branch. -/
theorem periodicEnlargedFootprint_latticeShift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube) (B L R : ℝ) (hR : 2 ≤ R)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    periodicEnlargedFootprint (periodicReferenceSortedShift φ v) (canonicalSupportTranslation v D) B L R hR =
      canonicalPatternTranslation (-diagProj v) (periodicEnlargedFootprint φ D B L R hR) := by
  unfold periodicEnlargedFootprint
  rw [periodicFootprintBad_latticeShift_iff]
  split_ifs
  · exact periodicFootprintWitness_latticeShift φ v D L R hR
  · exact periodicFootprintPattern_latticeShift φ v D

end
end TiltedIsing.Impl.RG
