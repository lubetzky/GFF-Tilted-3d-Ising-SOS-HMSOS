-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonResponseDisc
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonPreparedDiagonalEarlyFactor

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

local instance stoppedComparisonAnalyticOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The running response and the diagonal row are compared on the same
prepared disc and the same selected trajectory. -/
theorem s8Stopped_comparisonAnalyticRows_of_runningResponse_and_diagonal
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {N : ℕ} (p : S8SelectorPoint S N β)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
    (critical : SourceCriticalCoordinates)
    {E : Finset CoefficientRgEdge} (B : CoefficientRgFiniteSourceFunctional E)
    {rChart rResponse rDiag rUV c cDiag Mwind : ℝ}
    (hResponse : rChart ≤ 2 * rResponse) (hDisc : rChart ≤ rDiag)
    (hRate : c ≤ cDiag) (hMwind : 0 ≤ Mwind) :
    let T := p.toNativeTrajectory hm critical
    let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT p.G p.frame
      (S.P.O p.i p.y) (S.P.cut p.i) rUV p.G.sites E
    let wind := (p.T.scale : ℝ) * (movingNativeChart (S.P.O p.i p.y)).shell.dStar.val
    let Defect j (X : CoefficientRgFiniteSource E) := ‖T.twoSlotDiag p.G j X - T.shellSource j X‖
    B.ultraviolet = T.uvSource → B.scaleTerm = T.shellSource →
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ < 2 * rResponse →
      AnalyticAt ℂ (T.uvSource (E := E)) X ∧ ‖T.uvSource X‖ ≤ 2 ∧
      ∀ j, AnalyticAt ℂ (T.shellSource (E := E) j) X) →
    (∀ j < p.frame.J, ∀ X, ‖X‖ < rDiag →
      Defect j X ≤ Mwind * dyadicSourceTerm (1 / 2) cDiag wind j) →
    B.ultraviolet = T.uvSource ∧
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ < 2 * rResponse →
      AnalyticAt ℂ (T.uvSource (E := E)) X ∧ ‖T.uvSource X‖ ≤ 2) ∧
    B.scaleTerm = T.shellSource ∧
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ < rChart →
      AnalyticAt ℂ UV X ∧ ∀ j < p.frame.J, AnalyticAt ℂ (T.shellSource (E := E) j) X) ∧
    (∀ j < p.frame.J, ∀ X, ‖X‖ < rChart →
      Defect j X ≤ Mwind * dyadicSourceTerm (1 / 2) c wind j) := by
  intro T UV wind Defect hUV hShell hRun hDiag
  obtain ⟨hUV, hAnalyticUV, hShell, hAnalytic⟩ :=
    s8Stopped_comparisonResponseDisc_of_runningAnalytic p hm critical B
      (rUV := rUV) hResponse hUV hShell hRun
  refine ⟨hUV, hAnalyticUV, hShell, hAnalytic, ?_⟩
  intro j hj X hX
  refine (hDiag j hj X (hX.trans_le hDisc)).trans (mul_le_mul_of_nonneg_left ?_ hMwind)
  unfold dyadicSourceTerm
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hRate) (Real.sqrt_nonneg _)))
    (by unfold dyadicWeight; positivity)

end TiltedIsing.Impl.RG.Packet3
