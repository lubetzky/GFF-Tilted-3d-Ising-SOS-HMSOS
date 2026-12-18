-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjectionCut
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineScale
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutFullReadout
import all TiltedIsing.Impl.Reference.GMT17NativeChartScaleIndependence
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineFreshComparison
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingScaleTransport
import Mathlib.Tactic

/-! # Scale independence for the projection-cut output -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The dimensional factor in the mass readout cancels in the
projection's actual Fourier coefficients. The plateau and its trim
are identical at all positive receivers on the eligible resizes. -/
theorem preparedParentProjectionSeed_eq_of_positive (D E : InfraredShellData)
    {l : ℕ} (hl : 1 ≤ l) (K : JetKernel chartCellFermi) :
    preparedParentProjectionSeed D l K = preparedParentProjectionSeed E l K := by
  let s := infraredScale D l
  let t := infraredScale E l
  have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos D.dStar.property (by positivity)).ne'
  have ht : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos E.dStar.property (by positivity)).ne'
  have hν (w : Fin 2) : (s : ℂ) * (K.localReadout s).nu w = (t : ℂ) * (K.localReadout t).nu w := by
    simp only [JetKernel.localReadout]
    field_simp
  have hJ : preparedParentProjectionKernel D l K = preparedParentProjectionKernel E l K := by
    unfold preparedParentProjectionKernel
    rw [chartCellSamplingRadius_eq_native D hl, chartCellSamplingRadius_eq_native E hl]
    change preparedParentQuadraticRow (fun w x => shellInverseFourierInterpolation
      (preparedParentProjectionMultiplier _ ((s : ℂ) * (K.localReadout s).nu w) _ _)
      (-rgIntegerDisplacement x)) = _
    simp only [hν]
    rfl
  unfold preparedParentProjectionSeed
  rw [hJ, chartCellTrim_eq_of_positive D E hl]

/-- The projection-cut scalar slopes and raw quartic are independent
of the auxiliary receiver and cover all its positive resizes. -/
theorem printedFixedRatioFoldedProjectionCut_rawReadout_eq (D E : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (carry : Bool) (fresh line cut d : ℕ) :
    let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
    let R (X : InfraredShellData) :=
      (printedFixedRatioFoldedProjectionCut X a w z carry fresh line cut).rawReadout X ζ d
    ((R D).slope, (R D).quartic) = ((R E).slope, (R E).quartic) := by
  intro ζ R
  let S (X : InfraredShellData) := printedFixedRatioFoldedProjectionCut X a w z carry fresh line cut
  have hFresh (k : ℕ) (hk : 1 ≤ k) : (S D).fresh k = (S E).fresh k := by
    let B (X : InfraredShellData) := printedFixedRatioFreshCut X a w z fresh
    change (B D).fresh k = (B E).fresh k
    by_cases h : k < fresh
    · simp only [B, printedFixedRatioFreshCut, ite_eq_left h]
    · simp only [B, printedFixedRatioFreshCut, ite_eq_right h]
      exact preparedParentPrintedQuarticKernel_eq_of_positive D E hk _
  have hPair (k : ℕ) : (S D).pair k = (S E).pair k := rfl
  have hPrep (k : ℕ) (hk : 1 ≤ k) : (S D).prepare k = (S E).prepare k := by
    funext K
    simp only [S, printedFixedRatioFoldedProjectionCut, printedPreparedReceivingRepresentative_eq_of_positive D E hk,
      foldedReceivingMark, preparedParentProjectionSeed_eq_of_positive D E hk,
      preparedParentInheritedQuarticMark_eq_of_positive D E hk]
  have hR : (S D).inherit ζ d = (S E).inherit ζ d :=
    inherit_congr_positive _ _ ζ d (printedPreparedShellOneSeed_eq D E a (z 1))
      (fun k hk _ => hFresh k hk) (fun k _ _ => hPair k) (fun k hk _ => hPrep k (by omega))
  have hU : (S D).input ζ d = (S E).input ζ d := by
    rw [PrintedFixedRatioSchedule.input, PrintedFixedRatioSchedule.input, hR, hFresh (d + 1) (by omega)]
  dsimp only [R, PrintedFixedRatioSchedule.rawReadout]
  change (((JetKernel.tsum (((S D).input ζ d).contract ((S D).pair (d + 1))).term).localReadout _).slope, _) = _
  rw [hU, hPair (d + 1)]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
