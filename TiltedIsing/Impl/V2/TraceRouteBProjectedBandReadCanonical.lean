-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.RouteBProjectedBandReadCanonical
public import TiltedIsing.Impl.V2.TraceShortLagDressing

public import TiltedIsing.Impl.RG.AtomicDensityShortLagSupply

public import TiltedIsing.Impl.RG.RouteBProjectedUnitShellsOn

import TiltedIsing.Impl.RG.StoppedRemergeScaleCap

import TiltedIsing.Impl.Reference.W4OrdinarySeedCap

import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Packet3 FiniteWindow.TwoRun Filter

open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1

/-- Trace selection variant of the declaration at `RouteBProjectedBandReadCanonical.lean`. -/
theorem packet8RouteBProjectedBandReadOn_of_shortLag_forTrace
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    let h := traceShortLagPickV2_1_of_approvedInputs
      hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall
    let P := h.choose
    let sp := P.hRun.support
    ∀ {r : ℝ}, r ≤ Real.pi → r ≤ P.hRun.selection.s.val / sp.val →
    Packet8AtomicEventuallyOn P fun A _ =>
      ∀ ell : ℝ, 0 < ell → Packet8RouteBProjectedBandReadAt A.trajectory ell r := by
  intro h P sp r hr hBand
  have hAt := h.choose_spec
  have hCap := hAt.2.2.1
  have hCorr := hAt.2.2.2.2.2.1
  have hShell := hAt.2.2.2.2.2.2.2.1
  obtain ⟨C, _, hDensity, hCapsDisc, hDisc,
    ⟨B, M, K, cPlanar, Cp, _, hM, _, hPlanar, hCp, hDegree, hFlow⟩, hUnitDegree, _⟩ :=
    hAt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hCaps := hCapsDisc.toCausalFlowCaps
  have hCurvature := hCap.trans
    (packet10StoppedP188RemergeScaleCap_le_routeBCurvatureCap sp hPrinted)
  have hShellPrices := packet8RouteBProjected_unitShellsOn_of_curvatureCap P C hCaps hFlow hCurvature
  let c := min cPlanar C.cΓ
  let k := min K C.κ
  have hc : 0 < c := lt_min hPlanar C.cΓ_pos
  have hDegree' : 50 * Real.sqrt c ≤ C.ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left ..)) (by norm_num)).trans hDegree
  have hFlow' : P188.Along P.hRun.selection (fun _ T =>
      T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M k c Cp) := by
    filter_upwards [hFlow] with β hAt
    intro hb ξ i sites
    obtain ⟨hT, hFlowAt, hScale, hRatio, hPairs, hPlanarPairs, hPoint, hNorm⟩ := hAt hb ξ i sites
    refine ⟨hT, hFlowAt, hScale, hRatio, ?_, ?_, hPoint, hNorm⟩
    · intro j
      obtain ⟨hK, hWide, hStandard⟩ := hPairs j
      refine ⟨?_, hWide, hStandard⟩
      have hNonneg := (Classical.choice hK.1.2).kappa_nonneg
      by_cases hle : cPlanar ≤ C.cΓ
      · simpa only [c, min_eq_left hle] using
          sourceRGShellBounds_kappa_mono hK (le_min hNonneg C.κ_pos.le)
            (min_le_left ..)
      · simpa only [c, min_eq_right (le_of_not_ge hle)] using
          sourceRGShellBounds_kappa_mono hStandard (le_min hNonneg C.κ_pos.le)
            (min_le_right ..)
    · intro j
      by_cases hle : cPlanar ≤ C.cΓ
      · simpa only [c, min_eq_left hle] using hPlanarPairs j
      · simpa only [c, min_eq_right (le_of_not_ge hle)] using (hPairs j).2.2
  exact packet8RouteBProjectedBandReadOn_of_unitShellPrices P hCorr hShell C hDensity hCaps
    hM hc hCp hDegree' (min_le_right ..) hFlow' hDisc hr hBand hUnitDegree hShellPrices

end TiltedIsing.Impl.RG.Weak51
