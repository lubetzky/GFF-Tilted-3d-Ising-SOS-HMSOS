-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedInitialCertification
public import TiltedIsing.Impl.RG.CoefficientRgMatchedTunedChart
public import TiltedIsing.Impl.RG.CriticalFlowPhysicalLocalReality
import Mathlib.Tactic

/-! # Matching the full physical initial readout -/

public section

namespace TiltedIsing.Impl.RG

open scoped ComplexConjugate

/-- At agreement of the plus jets in the outer units, the compensated
physical readout equals the full prescribed half-chart readout. The minus
jet follows by reality, and the incoming real quartic is the unchanged
quartic of the moving first step (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem coefficientRgCompensatedInitialInteraction_readout_of_outerMatch
    {p : Fin 2 → ℝ × ℝ} {U : JetKernel p} {κ ρ s : ℝ}
    (hU : U.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (y : PhysicalChartParameter) (x : SourceCriticalCoordinates) (ζ : ℕ → ℂ)
    (hreal : CriticalLocalCoefficientsReal
      ((coefficientRgCompensatedInitialInteraction U s y).localReadout (s / 2)))
    (htuned : SourceCriticalHistoryReal
      (sourceCriticalHistoryOfCoordinates ((U.localReadout (s / 2)).quartic.re) x))
    (hmatch : coefficientRgOuterTunedPlusJet (criticalHistoryQuadratic x 0) =
      y + matchedBulkFlowCorrection s (U.symbol 1 (jetQuadraticLabels 0) 0)
        ((U.localReadout s).slope 0 0, (U.localReadout s).slope 0 1)) :
    (coefficientRgCompensatedInitialInteraction U s y).localReadout (s / 2) =
      (sourceCriticalPrescribedHistory
        (sourceCriticalHistoryOfCoordinates ((U.localReadout (s / 2)).quartic.re) x) ζ).localCoefficients 0 := by
  let L := (coefficientRgCompensatedInitialInteraction U s y).localReadout (s / 2)
  let H := sourceCriticalHistoryOfCoordinates ((U.localReadout (s / 2)).quartic.re) x
  let q := y + matchedBulkFlowCorrection s (U.symbol 1 (jetQuadraticLabels 0) 0)
    ((U.localReadout s).slope 0 0, (U.localReadout s).slope 0 1)
  have hphys : criticalPlusQuadratic (L.nu, fun wa => L.slope wa.1 wa.2) = (2 * q.1, q.2) :=
    coefficientRgCompensatedInitialInteraction_plusJet_halfScale hU hκ hρ hs y
  have ht : criticalPlusQuadratic (H.q 0) = (2 * q.1, q.2) := by
    have h₂ (z : ℂ) : 2 * (z / 2) = z := by ring
    have hh := congrArg (fun a : PhysicalChartParameter => (2 * a.1, a.2)) hmatch
    simpa only [coefficientRgOuterTunedPlusJet, h₂, q, H, sourceCriticalHistoryOfCoordinates] using hh
  have he := hphys.trans ht.symm
  have hν₀ : L.nu 0 = (H.q 0).1 0 := congrArg Prod.fst he
  have hv₀ (a : Fin 2) : L.slope 0 a = (H.q 0).2 (0, a) := by
    fin_cases a
    · exact congrArg (fun v : PhysicalChartParameter => v.2.1) he
    · exact congrArg (fun v : PhysicalChartParameter => v.2.2) he
  have hswap : criticalFermiExchange 0 = 1 := by decide
  have hν : L.nu = (H.q 0).1 := by
    funext w
    fin_cases w
    · exact hν₀
    · change L.nu 1 = (H.q 0).1 1
      simpa only [hswap] using
        (hreal.1 0).trans ((congrArg conj hν₀).trans (htuned.1 0 0).symm)
  have hv : L.slope = fun w a => (H.q 0).2 (w, a) := by
    funext w a
    fin_cases w
    · exact hv₀ a
    · change L.slope 1 a = (H.q 0).2 (1, a)
      simpa only [hswap] using (hreal.2.1 0 a).trans
        ((congrArg (fun z : ℂ => -conj z) (hv₀ a)).trans (htuned.2 0 0 a).symm)
  have hquartic : L.quartic = (H.lambda 0 : ℂ) := by
    have hq : L.quartic = (U.localReadout (s / 2)).quartic :=
      (coefficientRgCompensatedInitialInteraction_plusJet hU hκ hρ hs y).2
    have hi := congrArg Complex.im hreal.2.2
    simp only [Complex.conj_im] at hi
    have him : L.quartic.im = 0 := by linarith
    change L.quartic =
      (criticalHistoryQuartic ((U.localReadout (s / 2)).quartic.re) x.2.2 0 : ℂ)
    rw [criticalHistoryQuartic_zero]
    apply Complex.ext
    · simpa only [Complex.ofReal_re] using congrArg Complex.re hq
    · simpa only [Complex.ofReal_im] using him
  change L = ⟨(H.q 0).1, fun w a => (H.q 0).2 (w, a), H.lambda 0⟩
  rw [← hν, ← hv, ← hquartic]

end TiltedIsing.Impl.RG
