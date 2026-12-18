-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledPhysicalChart
public import TiltedIsing.Impl.RG.MovingFirstIntegrationPhysical
import all TiltedIsing.Impl.Transfer.HmsosSampledSelectedBrouwerMember
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReflectedFast
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightCriticalInput
import TiltedIsing.Impl.RG.CoefficientRgMatchedFirstStepReadout
import TiltedIsing.Impl.RG.MovingFirstIntegrationCovarianceReality
import TiltedIsing.Impl.RG.MovingFirstIntegrationCumulantReality
import Mathlib.Tactic

/-! # Reality of the signed tuning input before and after compensation -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Lozenge RG
open scoped ComplexConjugate

/-- The signed seed on the selected chart, its half-chart local coefficients,
and its quadratic compensation obey the reality conditions of the matching
solver. The fast row reflects at the selected Fermi points, and the common
exterior margin puts the selected exterior row within the real Fourier
chart (the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem HmsosI103SampledPhysicalChartAt.seedReality_of_selectedRows
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    {I : Type} {W : Set NormalizedLiquidWeight}
    {cap extExponent extBound : ℝ} {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledPhysicalChartAt I S) (t : I × DressedSourceParameter S.s.val S.b.val)
    (split : RGCoefficientSplitCertificate F β hβ ξ hξ) (L : ℕ+)
    (packing : Dimers.PlaneHoneycombMatching) (a c r : {x : ℝ // 0 < x})
    (hs : S.constants.scale ≤ firstIntegrationBoundaryScale
      (A.weight t).val.toLiquidHoneycombWeights / 4) :
    let D := A.cutoff t
    let K := S.familyAt (A.weight t) S.s S.b.val rfl rfl
    let signed := movingFirstStepSignedKernel split K L packing 1 S.sites t.2
    ∀ (hp : ∀ w w', w ≠ w' → 2 * r.val < momentumTorusDistance (D.shell.p w) (D.shell.p w'))
      (hAnchor : anchoredKernelNorm signed a c ≠ ⊤),
    let U := (movingFirstStepPhysicalInteraction split L packing K t.2 S.sites a c r
      D.shell.p hp hAnchor).toJetKernel
    U.PhysicalReal ∧ CriticalLocalCoefficientsReal (U.localReadout (S.s.val / 2)) ∧
      (coefficientRgCompensatedInitialInteraction U S.s.val t.2.val).PhysicalReal := by
  intro D K signed hp hAnchor U
  let w := (A.weight t).val.toLiquidHoneycombWeights
  obtain ⟨_, hExterior, hCovariance⟩ := selectedReindexedRows S (A.weight t) S.s S.b.val rfl rfl
  have hFast (x : HexCoord) : conj (K.covariance.kernel t.2 x) = K.covariance.kernel t.2 x := by
    rw [hCovariance t.2 (A.parameter t) (A.parameter_eq t).symm x]
    exact lastMode_movingFastSpatialMatrixElement_conj (S.exactZero (A.weight t)).toFast (A.parameter t) x
  have hBoundary : 2 * S.constants.scale < firstIntegrationBoundaryScale w := by
    linarith [firstIntegrationBoundaryScale_pos w]
  have hExt (x : HexCoord) : conj (K.externalKernel t.2 x) = K.externalKernel t.2 x := by
    rw [K.external_fourier, funext (hExterior t.2)]
    exact movingFirstStepExternalKernel_real w (by positivity [S.constants.scale_pos]) hBoundary x
  have hSigned : ∀ support, conj (signed support) = signed support :=
    movingFirstStepSignedKernel_real_of_kernels split K t.2 hFast hExt L packing 1 S.sites
  let E := movingFirstStepPhysicalInteraction split L packing K t.2 S.sites a c r D.shell.p hp hAnchor
  have hU : U.PhysicalReal :=
    movingFirstStep_physicalReal_of_signedCoefficients E signed (fun _ _ _ => rfl) hSigned D.opposite_zeros
  have hRead : CriticalLocalCoefficientsReal (U.localReadout (S.s.val / 2)) :=
    movingFirstStep_localReadout_real_of_signedCoefficients E signed (fun _ _ _ => rfl)
      hSigned D.opposite_zeros _
  let J := JetKernel.localize D.shell.p S.s.val (coefficientRgCompensatingJet t.2.val)
  have hJ : J.PhysicalReal := JetKernel.localize_physicalReal D.shell.p S.s.val _
    (coefficientRgCompensatingJet_real t.2.val)
  refine ⟨hU, hRead, ?_⟩
  change (U.add J).PhysicalReal
  intro n l x
  simp only [JetKernel.add, map_add, hU n l x, hJ n l x]

end TiltedIsing.Impl.Transfer
