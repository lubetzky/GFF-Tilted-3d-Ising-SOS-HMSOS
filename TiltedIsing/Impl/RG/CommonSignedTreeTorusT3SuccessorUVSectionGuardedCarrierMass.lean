-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeSelectionInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceFinal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionSelectedOmissionProfileAtReserves
public import TiltedIsing.Impl.RG.SectorLawFromScopedProducers
public import TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChart
public import TiltedIsing.External.FreeLiquidLawExistence
public import TiltedIsing.External.HoneycombTorusParitySign

public section

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

namespace TiltedIsing.Impl.RG.Packet3

local notation "Pos" => {x : ℝ // 0 < x}

noncomputable section

/-- The selected family record consumed by the guarded coefficient theorem follows from
the receiver, stopped-preflight, site/stencil, and selected long-native contracts. -/
@[expose] def uvSectionLongNativeFamilyMassInputs_of_guardedSelectedContracts
    {hL : FreeLiquidLawExistenceInput} {hP : HoneycombTorusParitySignInput} :
    ∀ (F : Family) (hF : Admissible F)
      (S : S8Selection F (s8PreparedWeightSet_exactChart F hF)) (p : Pos) (N : ℕ)
      (lo : ℝ) (hlo : 0 < lo),
      S8SelectedReceiverGuards S p →
      S8SelectedStoppedPreflight S hL hP p lo hlo →
      S8NativeSectionReceiver S N →
      S8SelectedSiteBudgetWithStencil S p N lo hlo →
      S8SelectedLongNativeCaps S p.val →
      UVSectionLongNativeFamilyMassInputs S p N lo hlo := by
  intro F hF S p N lo hlo hReceiver _hStopped _hNative hSite hCaps
  exact Classical.choice (uvSectionLongNativeFamilyMassInputs_of_selectedContracts
    S p N lo hlo hReceiver hCaps hSite)

example {hL : FreeLiquidLawExistenceInput} {hP : HoneycombTorusParitySignInput} : ∀ (F : Family) (hF : Admissible F) (S : S8Selection F (s8PreparedWeightSet_exactChart F hF)) (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo), S8SelectedReceiverGuards S p → S8SelectedStoppedPreflight S hL hP p lo hlo → S8NativeSectionReceiver S N → S8SelectedSiteBudgetWithStencil S p N lo hlo → S8SelectedLongNativeCaps S p.val → UVSectionLongNativeFamilyMassInputs S p N lo hlo := uvSectionLongNativeFamilyMassInputs_of_guardedSelectedContracts

end

end TiltedIsing.Impl.RG.Packet3
