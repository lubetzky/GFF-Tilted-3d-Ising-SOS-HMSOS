-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexMarkedComparison
public import TiltedIsing.Impl.RG.CriticalFlowCausalBeta
public import TiltedIsing.Impl.RG.JetKernelSymbolClasses
import TiltedIsing.Impl.RG.CriticalFlowCausalOuterChart
import Mathlib.Tactic

/-! # The complex readout in the real causal beta -/

public section

namespace TiltedIsing.Impl.RG

/-- Embed a real quartic and the same two quadratic coordinates in
the complex prescribed history. -/
@[expose] def coefficientRgComplexHistoryOfReal (H : SourceCriticalHistory) :
    SourceCriticalComplexHistory :=
  ⟨fun k => ((H.q k).1, fun w i => (H.q k).2 (w, i)), fun k => H.lambda k⟩

/-- Once the normalized raw and sampled ordinary outputs agree on a
positive physical symbol ball, the masses and slopes of their causal
betas agree on the real locus. The only additive part left in the
quartic is the normalized sampled pure-reference increment. The
terminal scalar ratio is shared and both relevant reads are in the
outgoing half chart (§5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgCausalBeta_eq_complex_of_symbolEquivalent
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (H : SourceCriticalHistory) (j : ℕ) {r : ℝ} (hr : 0 < r) :
    let Dh := criticalHalfCutoff D
    let χ := adaptedInfraredCutoff D 0
    let full := criticalMatchingShell Dh χ false
    let ref := criticalMatchingShell Dh χ true
    let R := sourceCriticalNormalization Dh ref H.lambda
    let ζ := fun k => 1 + (R.z (k + 1) : ℂ)
    let g := criticalCausalShells Dh full R.z R.Z false
    let P := sourceCriticalPrescribedHistory H ζ
    let Q := coefficientRgComplexHistoryOfReal H
    let z := criticalComplexScalarHistory D Q.lambda
    let U := (criticalComplexCanonicalUnrescaled D Q V z false j).normalize (1 + z (j + 1))
    let B := sourceRGIntegratedKernel Dh g P V (j + 1)
    z (j + 1) = (R.z (j + 1) : ℂ) →
    B.SymbolEquivalent r U →
    let qref := (criticalComplexOutputReadout D (criticalComplexPureHistory Q.lambda)
      (JetKernel.zero D.shell.p) z true j).2.2
    jetFlowLocalEncode (sourceCausalCriticalBeta Dh full ref V H j) =
      sourceCriticalComplexNonreferenceBeta D V Q j + (0, 0, qref - H.lambda j) := by
  intro Dh χ full ref R ζ g P Q z U B hz hB qref
  let s := infraredScale D.shell (j + 1)
  let t := infraredScale Dh.shell (j + 1)
  have ht : t = s / 2 := by
    change infraredScale (criticalHalfCutoff D).shell (j + 1) = s / 2
    rw [criticalHalfCutoff_scale, infraredScale_succ]
  have hread : B.localReadout t = U.localReadout t := hB.localReadout_eq hr t
  have htSlope (w i : Fin 2) : (U.localReadout t).slope w i = (U.localReadout s).slope w i := rfl
  have htQuartic : (U.localReadout t).quartic = (U.localReadout s).quartic := rfl
  have hlin (w i : Fin 2) :
      linearDispersion Dh.shell w (jetMomentumBasis i) =
        linearDispersion D.shell w (jetMomentumBasis i) := rfl
  have hscale : 1 + z (j + 1) = ζ j := congrArg (fun a : ℂ => 1 + a) hz
  apply Prod.ext
  · funext w
    change (B.localReadout t).nu w - 2 * (H.q j).1 w =
      (U.localReadout (s / 2)).nu w - 2 * (H.q j).1 w + 0
    rw [hread, ht]
    exact (add_zero _).symm
  apply Prod.ext
  · funext w i
    change (B.localReadout t).slope w i - (H.q j).2 (w, i) -
        (R.z (j + 1) : ℂ) * linearDispersion Dh.shell w (jetMomentumBasis i) / ζ j =
      (U.localReadout s).slope w i - (H.q j).2 (w, i) -
        z (j + 1) * linearDispersion D.shell w (jetMomentumBasis i) / (1 + z (j + 1)) + 0
    rw [hread, htSlope w i, hlin w i, hscale, hz]
    exact (add_zero _).symm
  · change (B.localReadout t).quartic - (H.lambda j : ℂ) =
      (U.localReadout s).quartic - qref + (qref - (H.lambda j : ℂ))
    rw [hread, htQuartic]
    ring

end TiltedIsing.Impl.RG
