-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
public import TiltedIsing.Impl.RG.MatchedBulkFlowMatchedJets
import TiltedIsing.Impl.RG.JetKernelTrimAssembly

/-! # The plus initial jet of the compensated moving interaction -/

public section

namespace TiltedIsing.Impl.RG

/-- The plus jet in the moving chart consists of the dimensionless
self-energy readout of the first-step kernel plus its actual compensation.
The quartic readout is unchanged (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem coefficientRgCompensatedInitialInteraction_plusJet
    {p : Fin 2 → ℝ × ℝ} {U : JetKernel p} {κ ρ s₀ : ℝ}
    (hU : U.FiniteAt κ ρ s₀) (hκ : 0 < κ) (hρ : 0 < ρ) (hs₀ : 0 < s₀)
    (y : PhysicalChartParameter) :
    let L := (coefficientRgCompensatedInitialInteraction U s₀ y).localReadout s₀
    let σ := U.symbol 1 (jetQuadraticLabels 0) 0
    let grad := ((U.localReadout s₀).slope 0 0, (U.localReadout s₀).slope 0 1)
    criticalPlusQuadratic (L.nu, fun wa => L.slope wa.1 wa.2) =
      y + matchedBulkFlowCorrection s₀ σ grad ∧
    L.quartic = (U.localReadout s₀).quartic := by
  dsimp only
  rw [coefficientRgCompensatedInitialInteraction_localReadout hU hκ hρ hs₀]
  constructor
  · apply Prod.ext
    · simp [criticalPlusQuadratic, matchedBulkFlowCorrection, JetLocalCoefficients.add,
        coefficientRgCompensatingJet, JetKernel.localReadout, div_eq_mul_inv, add_comm, mul_comm]
    · apply Prod.ext <;> simp [criticalPlusQuadratic, matchedBulkFlowCorrection,
        JetLocalCoefficients.add, coefficientRgCompensatingJet, add_comm]
  · simp [JetLocalCoefficients.add, coefficientRgCompensatingJet]

/-- The outer-chart compensation formula represents the same physical
initial jet in the half-chart recursion. Only the constant quadratic
coefficient doubles on changing to the half-scale units
(§5.4.1 [`sec:infrared-scales`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem coefficientRgCompensatedInitialInteraction_plusJet_halfScale
    {p : Fin 2 → ℝ × ℝ} {U : JetKernel p} {κ ρ s₀ : ℝ}
    (hU : U.FiniteAt κ ρ s₀) (hκ : 0 < κ) (hρ : 0 < ρ) (hs₀ : 0 < s₀)
    (y : PhysicalChartParameter) :
    let L := (coefficientRgCompensatedInitialInteraction U s₀ y).localReadout (s₀ / 2)
    let σ := U.symbol 1 (jetQuadraticLabels 0) 0
    let grad := ((U.localReadout s₀).slope 0 0, (U.localReadout s₀).slope 0 1)
    let q := y + matchedBulkFlowCorrection s₀ σ grad
    criticalPlusQuadratic (L.nu, fun wa => L.slope wa.1 wa.2) = (2 * q.1, q.2) := by
  intro L σ grad q
  have h := (coefficientRgCompensatedInitialInteraction_plusJet hU hκ hρ hs₀ y).1
  change criticalPlusQuadratic
    (((coefficientRgCompensatedInitialInteraction U s₀ y).localReadout s₀).nu,
      fun wa => ((coefficientRgCompensatedInitialInteraction U s₀ y).localReadout s₀).slope
        wa.1 wa.2) = q at h
  have hn := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  apply Prod.ext
  · change (coefficientRgCompensatedInitialInteraction U s₀ y).symbol 1
      (jetQuadraticLabels 0) 0 / ((s₀ / 2 : ℝ) : ℂ) = 2 * q.1
    change (coefficientRgCompensatedInitialInteraction U s₀ y).symbol 1
      (jetQuadraticLabels 0) 0 / (s₀ : ℂ) = q.1 at hn
    rw [← hn, Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp [Complex.ofReal_ne_zero.mpr hs₀.ne']
  · exact hv

private theorem coefficientRgLocalize_add
    (p : Fin 2 → ℝ × ℝ) (s : ℝ) (L M : JetLocalCoefficients) :
    JetKernel.localize p s (L.add M) =
      (JetKernel.localize p s L).add (JetKernel.localize p s M) := by
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.localize, JetKernel.finSum, JetKernel.add, JetLocalCoefficients.add,
    jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, mul_add, add_mul]
  split_ifs <;> simp [Finset.sum_add_distrib] <;> abel

/-- The compensated moving interaction and the original interaction
have exactly the same Taylor-subtracted remainder. This is the
initial remainder used by the matched-data certification
(the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem coefficientRgCompensatedInitialInteraction_remainder
    {p : Fin 2 → ℝ × ℝ} {U : JetKernel p} {κ ρ s₀ : ℝ}
    (hU : U.FiniteAt κ ρ s₀) (hκ : 0 < κ) (hρ : 0 < ρ) (hs₀ : 0 < s₀)
    (y : PhysicalChartParameter) :
    sourceRGRemainder s₀ (coefficientRgCompensatedInitialInteraction U s₀ y) =
      sourceRGRemainder s₀ U := by
  rw [sourceRGRemainder, sourceRGRemainder,
    coefficientRgCompensatedInitialInteraction_localReadout hU hκ hρ hs₀,
    coefficientRgLocalize_add]
  apply JetKernel.ext_value
  funext n a x
  simp only [coefficientRgCompensatedInitialInteraction, JetKernel.add, JetKernel.smul]
  ring

end TiltedIsing.Impl.RG
