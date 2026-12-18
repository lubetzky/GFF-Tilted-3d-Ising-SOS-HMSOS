-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowStoppedChartTunedTrialSelection
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedWindowSeedFloor

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Set Transfer Weak51 PhysicalT3Successor
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped NNReal

local notation "Pos" => {x : ℝ // 0 < x}

/-- Apply the selected S-8 receiving contracts to the trial member that
carries the tuning bound. The omission profiles enter through the prepared
window floor on that same member. -/
theorem physicalPacketFive_compactTunedNative_of_trialSelectionAndOmissionProfiles
    (F : Family) (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hB : BrouwerFixedPointInput) (hPrinted : GMT17Proposition10Input)
    (sites : ℕ ≃ HexCoord)
    (hSelect : ∀ (W : CoefficientRgCompactLiquidWeightSet), Nonempty W.weights →
      ∀ (extension : S8SelectionTrialExtension F W),
      ∃ (S : S8Selection F W) (p : Pos) (N : ℕ) (lo I c₁ cΓ a : ℝ)
        (principalBudget : ℝ≥0) (principalRate : Pos) (hlo : 0 < lo)
        (hStopped : S8SelectedStoppedPreflight S hL hP p lo hlo),
        extension.Result S ∧ max 1 F.D.shapeConstant ≤ S.H.val ∧
        S8SelectedNativeComparison S lo I c₁ cΓ ∧ S8SelectedReceiverGuards S p ∧
        (∀ i : W.weights, p.val ≤ freeDimerPressure i.val) ∧
        S.cd.val ≤ F.D.c₀ ∧ S.cd.val ≤ (3 * p.val / 32) * F.D.c₀ ∧
        S8SelectedLongNativeCaps S p.val ∧ S8SelectedShortCaps S a p.val ∧
        (∀ n ≥ N, S8NativeSectionReceiver S n ∧ LongPrincipalInput S.P
          (fun β (x : S8ReceiverTuple S n β) => x.p.T)
          (fun _ x => x.rows S) S.κ S.ρ S.Cd S.cd principalRate principalBudget) ∧
        (∀ n ≥ N, S8NativeSectionReceiver S n →
          S8SelectedSiteBudgetWithStencil S p n lo hlo →
          S8SelectedLongNativeCaps S p.val → UVSectionLongNativeFamilyMassInputs S p n lo hlo →
          ∃ (rate : Pos) (budget : ℝ≥0),
            S8SelectedOmissionProfileAtReserves S n p lo hlo hStopped rate budget))
    (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) :
      ∃ (W : CoefficientRgCompactLiquidWeightSet) (support star : ℝ) (s : {v : ℝ // 0 < v})
        (P : VacuumPacketOneMember W support s star)
        (lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L B : ℝ),
        0 < Cdet ∧ 0 ≤ A ∧ 0 ≤ S ∧ 0 < g ∧ S ≤ min (g / 2) (g ^ 2 / 8) ∧
        0 ≤ L ∧ 0 < Cd ∧ 0 < cd ∧ 0 < B ∧ (∀ᶠ β : ℝ in atTop, ∃ N₀ : ℕ,
          ∀ (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (density : Q),
            ∃ (i : W.weights)
              (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar) (Δ : ℂ)
              (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart (P.O i z)) false) j),
              PhysicalPacketFiveTunedDispersionAt density.val i.val (sourceFastSetup (P.fast i) z)
                (B * coefficientRgMovingScale Cd cd β) ∧
              PhysicalT3NativeZeroSourceAt hb (coefficientRgSlopeMemSlice F.range ξ.property β)
                P i z Δ u (max 1 F.D.shapeConstant) lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L N₀) := by
  apply physicalPacketFive_compactTunedNative_of_trialSelectionAndWindows F hL hP hB hPrinted sites
    _ Q hQ
  intro W hW extension
  obtain ⟨S, p, N, lo, I, c₁, cΓ, a, principalBudget, principalRate, hlo, hStopped,
    hTrial, hShape, hComparison, hGuards, hFree, hcd, hcdp, hLong, hShort, hReceiver, hOmission⟩ :=
    hSelect W hW extension
  obtain ⟨Buv, rate, Nseed, hBuv, hWindows⟩ :=
    s8Stopped_preparedWindowSeedFloor_of_selectedContracts_and_omission S p N lo hlo
      hGuards hStopped hFree hcd hcdp hLong hShort principalBudget principalRate
      (fun n hn => (hReceiver n hn).1) (fun n hn => (hReceiver n hn).2) hOmission
  refine ⟨S, lo, I, c₁, cΓ, Buv, rate.val, hTrial, hShape, hBuv, rate.property, hComparison, ?_⟩
  filter_upwards [hWindows] with β hWindows
  intro hb
  exact ⟨Nseed β, fun ξ i y hy hw => hWindows hb (Nseed β) le_rfl ξ i y sites hy hw⟩

end TiltedIsing.Impl.RG.Packet3
