-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowStoppedChartTunedSelected
public import TiltedIsing.Impl.RG.CriticalFlowStoppedChartTunedCoverage
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceSelection
import Mathlib.Tactic.NormNum

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Set Transfer Weak51
open TiltedIsing.Impl.Reference.GMT17Printed

/-- Tune on the member returned by the S-8 trial selector. The extension
chooses the tuning reserves before selection. Its certificate is evaluated
with the comparison and windows for the selection carrying the enlarged
parameter bound. -/
theorem physicalPacketFive_compactTunedNative_of_trialSelectionAndWindows
    (F : Family) (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hB : BrouwerFixedPointInput) (hPrinted : GMT17Proposition10Input)
    (sites : ℕ ≃ HexCoord)
    (hSelect : ∀ (W : CoefficientRgCompactLiquidWeightSet), Nonempty W.weights →
      ∀ (extension : S8SelectionTrialExtension F W),
      ∃ (S : S8Selection F W) (lo I c₁ cΓ Buv rate : ℝ),
        extension.Result S ∧ max 1 F.D.shapeConstant ≤ S.H.val ∧ 0 ≤ Buv ∧ 0 < rate ∧
        S8SelectedNativeComparison S lo I c₁ cΓ ∧ ∀ᶠ β : ℝ in atTop,
          ∀ (hb : β ∈ (F.D.slice β).betaRange), ∃ Nwin : ℕ,
            ∀ (ξ : F.K) (i : W.weights) (y : DressedSourceParameter S.s.val S.b),
              ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
              ∀ hw : S8MarkedAt hb ξ i y sites,
                S8NativeWindowsAt hb ξ i y sites hw Nwin Buv rate)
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
  classical
  let ref : OpenDensitySimplex :=
    ⟨fun _ => 1 / 3, fun _ => by norm_num, by norm_num [Fin.sum_univ_succ]⟩
  let Q' := insert ref Q
  have hQ' : IsCompact Q' := hQ.insert _
  have hQne : Q'.Nonempty := ⟨ref, Set.mem_insert _ _⟩
  let W := fixedZeroExactChartWeightSet Q' hQ'
  let w₀ := fixedZeroExactChartCurve Q' hQ'
    (⟨ref, Set.mem_insert _ _⟩, ⟨0, Metric.mem_closedBall_self (fixedZeroExactChartRadius_pos Q' hQ').le⟩)
  have hW : Nonempty W.weights := ⟨w₀⟩
  obtain ⟨geometry, hTrial⟩ :=
    s8TunedEndpoint_on_member_of_trialBounds_exactChart_allDensities F Q' hQ' hQne hL hP hB hPrinted
  choose cap degree hTrial using hTrial
  let extension : S8SelectionTrialExtension F W :=
    { scale := fun support rate => ⟨min geometry.val (cap support rate).val,
        lt_min geometry.property (cap support rate).property⟩
      parameter := geometry
      degree := degree
      Result := fun S =>
        ∃ (w : Q' × DressedSourceParameter S.s.val S.b → W.weights) (C B : ℝ),
          0 < C ∧ 0 < B ∧ ∀ᶠ β : ℝ in atTop,
            ∀ (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K)
              (sites : ℕ ≃ HexCoord) (density : Q'),
              ∃ (y : DressedSourceParameter S.s.val S.b)
                (hw : S8MarkedAt hb ξ (w (density, y)) y sites),
                let i := w (density, y)
                ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
                S8NativeMatchedAt hb ξ i y sites hw C criticalHistoryExponent ∧
                PhysicalPacketFiveTunedDispersionAt density.val i.val (sourceFastSetup (S.P.fast i) y)
                  (B * coefficientRgMovingScale S.Cd S.cd β)
      certify := by
        intro S hScale hParameter hDegree hRate hFast hEnv hRow hMarked
        obtain ⟨Y, hY, hTune⟩ := hTrial S.support S.floorRate S rfl rfl
          hScale hParameter hDegree hRate hFast hEnv hRow hMarked
        refine ⟨Y, hY, fun hYpos => ?_⟩
        obtain ⟨w, C, B, hC, hB, _, hTune⟩ := hTune hYpos
        exact ⟨w, C, B, hC, hB, hTune⟩ }
  obtain ⟨S, lo, I, c₁, cΓ, Buv, rate, hTrial, hShape, hBuv, hRate, hNative, hWindows⟩ :=
    hSelect W hW extension
  obtain ⟨w, C, B, hC, hBpos, hTuned⟩ := hTrial
  obtain ⟨Cdet, A, U, g, Cr, Cu, Cq, K, L, hCdet, hA, hU, hg, hSmall, hLpos, hProvider⟩ :=
    physicalPacketFive_tunedNativeProvider_of_selectedComparison
      S Q' sites B w hBuv hRate hC.le hNative hWindows hTuned
  refine ⟨W, S.support.val, S.b, S.s, S.P, lo, 2 * lo, 1, Cdet, A, U, g, S.Cd, S.cd,
    Cr, Cu, Cq, K, L, B, hCdet, hA, hU.le, hg, hSmall, hLpos, S.Cd.property, S.cd.property,
    hBpos, ?_⟩
  filter_upwards [hProvider] with β hProvider
  obtain ⟨N₀, hProvider⟩ := hProvider
  refine ⟨N₀, ?_⟩
  intro hb ξ density
  obtain ⟨i, y, Δ, u, hDispersion, hZero⟩ :=
    hProvider hb ξ ⟨density.val, Set.mem_insert_of_mem _ density.property⟩
  exact ⟨i, y, Δ, u, hDispersion, fun T hT hTShape hN => hZero T hT (hTShape.trans hShape) hN⟩

end TiltedIsing.Impl.RG.Packet3
