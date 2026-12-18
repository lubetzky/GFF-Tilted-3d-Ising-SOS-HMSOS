-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationAnchoredFatGain
public import TiltedIsing.Impl.RG.FirstTreesPatchSupport
import Mathlib.Tactic

/-! # Exact supports of the canonical selected-patch construction

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. These equalities hold on the whole
pattern carrier, including inputs with no selected patches. They do
not require the fatness or determinant-gain estimates.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Identity filling restores every original black vertex. -/
theorem firstTreeGridData_black_range (L : ℕ+) (o : HexCoord)
    (B W : Finset HexCoord) (hBW : B.card = W.card) (T : Dimers.PlaneHoneycombMatching) :
    Set.range (firstIntegrationGridData L o B W hBW T).2.2.black = (B : Set HexCoord) := by
  dsimp only [firstIntegrationGridData]
  rw [selectedPatch_fill_black_range]

/-- Identity filling restores every original white vertex. -/
theorem firstTreeGridData_white_range (L : ℕ+) (o : HexCoord)
    (B W : Finset HexCoord) (hBW : B.card = W.card) (T : Dimers.PlaneHoneycombMatching) :
    Set.range (firstIntegrationGridData L o B W hBW T).2.2.white = (W : Set HexCoord) := by
  dsimp only [firstIntegrationGridData]
  rw [selectedPatch_fill_white_range]

/-- Recentring and restoring the chosen anchor preserve the entire
black support, for every input independently of its coefficient. -/
theorem firstTreeCanonicalData_black_range (L : ℕ+) (P : SelectedPatchPattern)
    (T : Dimers.PlaneHoneycombMatching) :
    Set.range (firstIntegrationCanonicalData L P T).2.2.black = (P.black : Set HexCoord) := by
  unfold firstIntegrationCanonicalData
  rw [firstIntegrationSupport_black_range_translate]
  change (fun x => x+firstIntegrationSupportOrigin P) ''
    Set.range (firstIntegrationGridData L 0 _ _ _ T).2.2.black = _
  rw [firstTreeGridData_black_range,← Finset.coe_image,
    ← firstIntegrationPattern_translate_black,firstIntegrationRecenter_restore]

/-- The analogous exact white support identity. -/
theorem firstTreeCanonicalData_white_range (L : ℕ+) (P : SelectedPatchPattern)
    (T : Dimers.PlaneHoneycombMatching) :
    Set.range (firstIntegrationCanonicalData L P T).2.2.white = (P.white : Set HexCoord) := by
  unfold firstIntegrationCanonicalData
  rw [firstIntegrationSupport_white_range_translate]
  change (fun x => x+firstIntegrationSupportOrigin P) ''
    Set.range (firstIntegrationGridData L 0 _ _ _ T).2.2.white = _
  rw [firstTreeGridData_white_range,← Finset.coe_image,
    ← firstIntegrationPattern_translate_white,firstIntegrationRecenter_restore]

/-- Canonical transformed contraction endpoints and original physical
supports are exactly the same reflected finite set. -/
theorem firstTreeCanonicalData_support (L : ℕ+) (P : RGPlanarPattern)
    (T : Dimers.PlaneHoneycombMatching) :
    firstTreePatchSupport (firstIntegrationCanonicalData L (firstNodePattern P) T).2.2 =
      (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv :=
  firstTreePatchSupport_eq_pattern _ P (firstTreeCanonicalData_black_range L _ T)
    (firstTreeCanonicalData_white_range L _ T)

end TiltedIsing.Impl.RG
