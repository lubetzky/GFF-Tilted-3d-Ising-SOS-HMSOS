-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionFinalAssemblyFromFamilyInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionSelectedOmissionProfileAtReserves
import Mathlib.Tactic

/-! # Final S-8 assembly from the uniform omission inputs -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open TiltedIsing.Impl.Dimers
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG.Packet3

local notation "Pos" => {x : ℝ // 0 < x}

/-- The floor-level profiles imply the reserve profile selected by the stopped binder. -/
theorem s8SelectedOmissionProfileAtReserves_of_uniformInputs
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (N : ℕ) (p : Pos) (lo : ℝ) (hlo : 0 < lo)
    {hL : FreeLiquidLawExistenceInput} {hP : HoneycombTorusParitySignInput}
    (hStopped : S8SelectedStoppedPreflight S hL hP p lo hlo)
    (rate : Pos) (budget : ℝ≥0) (Nsite : ℝ → ℕ)
    (Kroot Ksize Abar tRoot : ℝ)
    (hKroot : 0 ≤ Kroot) (hKsize : 0 ≤ Ksize)
    (hAbar : 0 < Abar) (htRoot : 0 < tRoot)
    (hRatio : (S.ρ * Real.sqrt (S.s.val / 2)) * (Abar / tRoot) < 1)
    (hBudget :
      ((Abar⁻¹ * Kroot + Ksize) * (S.s.val / 2)⁻¹^2 *
        (((S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2 *
          (2 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))) /
          (1 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2)) +
      (Ksize * (S.s.val / 2)⁻¹^2 *
        (((S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2 *
          (2 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))) /
          (1 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2)) ≤ (budget : ℝ))
    (hInputs : ∀ᶠ β : ℝ in atTop,
      ∀ Nseed : ℕ, max N (Nsite β) ≤ Nseed →
        ∀ x : S8ReceiverTuple S Nseed β,
          S8SelectedOmissionProfileInputs S β (Classical.choose hStopped.compensated)
            rate.val Kroot Ksize Abar tRoot (s8DatumOfTuple S x).toPhysicalDatum) :
    S8SelectedOmissionProfileAtReserves S N p lo hlo hStopped rate budget := by
  let η := Classical.choose hStopped.compensated
  obtain ⟨Ci, Cg, hη, _hCi, _hCg, _hCompRate, _hRho, _hReserve, _hShell⟩ :=
    Classical.choose_spec hStopped.compensated
  obtain ⟨CL, CE, hCL, hCE, hSum, hFloor⟩ :=
    s8SelectedOmissionProfileAtFloor_of_uniformInputs S N Nsite η rate.val
      Kroot Ksize Abar tRoot (budget : ℝ) hη.le hKroot hKsize hAbar htRoot
      hRatio hBudget hInputs
  refine ⟨CL, CE, hCL, hCE, ?_, ?_⟩
  · exact hSum
  · filter_upwards [hFloor] with β hβ
    refine ⟨Nsite β, ?_⟩
    intro Nseed hNseed x
    simpa only [S8SelectedOmissionProfileAtDatum, s8SelectedOmissionProfileAt] using
      hβ Nseed hNseed x

/-- The final S-8 assembly with the family mass and the named profile inputs. -/
theorem physicalT3_nativeZeroSource_of_s8SectionInputs_of_familyAndY102Inputs
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (hCarrierMass : ∀ (S : S8Selection F W) (pressure : Pos) (N : ℕ)
      (lo : ℝ) (hlo : 0 < lo),
      UVSectionLongNativeFamilyMassInputs S pressure N lo hlo)
    (hY102Inputs : ∀ (S : S8Selection F W) (p : Pos) (N : ℕ) (lo : ℝ)
      (hlo : 0 < lo) (_hGuards : S8SelectedReceiverGuards S p)
      (hStopped : S8SelectedStoppedPreflight S hL hP p lo hlo)
      (_hReceive : S8NativeSectionReceiver S N)
      (_hSite : S8SelectedSiteBudgetWithStencil S p N lo hlo),
      ∃ (Nsite : ℝ → ℕ) (rate : Pos) (budget : ℝ≥0)
        (Kroot Ksize Abar tRoot : ℝ),
        0 ≤ Kroot ∧ 0 ≤ Ksize ∧ 0 < Abar ∧ 0 < tRoot ∧
        (S.ρ * Real.sqrt (S.s.val / 2)) * (Abar / tRoot) < 1 ∧
        ((Abar⁻¹ * Kroot + Ksize) * (S.s.val / 2)⁻¹^2 *
          (((S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2 *
            (2 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))) /
            (1 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2)) +
        (Ksize * (S.s.val / 2)⁻¹^2 *
          (((S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2 *
            (2 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))) /
            (1 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2)) ≤ (budget : ℝ) ∧
        ∀ᶠ β : ℝ in atTop, ∀ Nseed : ℕ, max N (Nsite β) ≤ Nseed →
          ∀ x : S8ReceiverTuple S Nseed β,
            S8SelectedOmissionProfileInputs S β
              (Classical.choose hStopped.compensated) rate.val Kroot Ksize Abar tRoot
              (s8DatumOfTuple S x).toPhysicalDatum) :
    ∃ (S : S8Selection F W) (Nseed : ℕ) (C lo I c₁ cΓ Cdet A U g Cr Cu Cq K L : ℝ),
      0 ≤ C ∧ 0 < lo ∧ 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
      0 < Cdet ∧ 0 ≤ A ∧ 0 < U ∧ 0 < g ∧ U ≤ min (g/2) (g^2/8) ∧
      0 < Cr ∧ 0 < Cu ∧ 0 ≤ Cq ∧ 0 ≤ K ∧ 0 ≤ L ∧
    ∀ᶠ β : ℝ in Filter.atTop,
    ∀ (hβ : β ∈ (F.D.slice β).betaRange), ∃ N₀ : ℕ, Nseed ≤ N₀ ∧
    ∀ (ξ : F.K) (i : W.weights) (sites : ℕ ≃ HexCoord),
    ∃ (y : DressedSourceParameter S.s.val S.b) (hw : S8MarkedAt hβ ξ i y sites),
      ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
      S8NativeMatchedAt hβ ξ i y sites hw C criticalHistoryExponent ∧
      S8NativeComparisonAt S hβ ξ i y sites hw lo I c₁ cΓ Cdet A U g Cr Cu Cq K L N₀ := by
  apply physicalT3_nativeZeroSource_of_s8SectionInputs_of_familyMassInputs
    F hF W hL hP hBulk hBrouwer hPrinted hCarrierMass
  intro S p N lo hlo hGuards hStopped hReceive hSite
  obtain ⟨Nsite, rate, budget, Kroot, Ksize, Abar, tRoot,
    hKroot, hKsize, hAbar, htRoot, hRatio, hBudget, hInputs⟩ :=
    hY102Inputs S p N lo hlo hGuards hStopped hReceive hSite
  exact ⟨rate, budget,
    s8SelectedOmissionProfileAtReserves_of_uniformInputs S N p lo hlo hStopped
      rate budget Nsite Kroot Ksize Abar tRoot hKroot hKsize hAbar htRoot hRatio
      hBudget hInputs⟩

end TiltedIsing.Impl.RG.Packet3
