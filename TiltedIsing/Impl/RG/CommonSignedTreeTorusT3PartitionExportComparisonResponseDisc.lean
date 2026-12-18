-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportRunningDiscWick
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

local instance comparisonResponseDiscOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The receiving frame can change while the native trajectory is fixed.
The parameter, marked first step and critical coordinates stay on the same member. -/
theorem S8SelectorPoint.toNativeTrajectory_heq_of_member
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β d : ℝ} {N N' : ℕ} (p : S8SelectorPoint S N β) (q : S8SelectorPoint S N' β)
    (hξ : p.ξ = q.ξ) (hi : p.i = q.i) (hy : p.y = q.y) (hsites : p.sites = q.sites)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤ ENNReal.ofReal d)
    (hm' : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel q.cert (S.P.K q.i)
      S.P.packingSize (S.P.packing q.i) q.sites q.y) S.A S.markDegree 0 ≤ ENNReal.ofReal d)
    (critical : SourceCriticalCoordinates) :
    HEq (p.toNativeTrajectory hm critical) (q.toNativeTrajectory hm' critical) := by
  cases p
  cases q
  cases hξ
  cases hi
  cases hy
  cases hsites
  exact HEq.rfl

/-- Restrict the response analyticity to the chart disc on the initializer's
UV polynomial. Its coefficient identities refer to the same native run. -/
theorem s8Stopped_comparisonResponseDisc_of_runningAnalytic
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {N : ℕ} (p : S8SelectorPoint S N β)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
    (critical : SourceCriticalCoordinates)
    {E : Finset CoefficientRgEdge} (B : CoefficientRgFiniteSourceFunctional E)
    {rChart rResponse rUV : ℝ} (hRadius : rChart ≤ 2 * rResponse) :
    let T := p.toNativeTrajectory hm critical
    let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT p.G p.frame
      (S.P.O p.i p.y) (S.P.cut p.i) rUV p.G.sites E
    B.ultraviolet = T.uvSource → B.scaleTerm = T.shellSource →
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ < 2 * rResponse →
      AnalyticAt ℂ (T.uvSource (E := E)) X ∧ ‖T.uvSource X‖ ≤ 2 ∧
      ∀ j, AnalyticAt ℂ (T.shellSource (E := E) j) X) →
    B.ultraviolet = T.uvSource ∧
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ < 2 * rResponse →
      AnalyticAt ℂ (T.uvSource (E := E)) X ∧ ‖T.uvSource X‖ ≤ 2) ∧
    B.scaleTerm = T.shellSource ∧
    ∀ X : CoefficientRgFiniteSource E, ‖X‖ < rChart →
      AnalyticAt ℂ UV X ∧ ∀ j < p.frame.J, AnalyticAt ℂ (T.shellSource (E := E) j) X := by
  intro T UV hUV hShell hRun
  refine ⟨hUV, fun X hX => ⟨(hRun X hX).1, (hRun X hX).2.1⟩, hShell, ?_⟩
  intro X hX
  exact ⟨physicalTorusCompensatedUVPolynomial_analyticAt (F.D.slice β) β p.ξ.val p.hT p.G
    p.frame (S.P.O p.i p.y) (S.P.cut p.i) rUV p.G.sites E X,
    fun j _ => (hRun X (hX.trans_le hRadius)).2.2 j⟩

end TiltedIsing.Impl.RG.Packet3
