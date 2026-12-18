-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8CommonDiscRestart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceSourcedPrefixCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMarkedPlanarInput

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51

local instance stoppedPlanarPinOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Read the periodized two-slot input using the narrow chart on the selected stop. -/
theorem s8Stopped_twoSlotPin_of_gaugedDecode
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {S : S8Selection F W} {β : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
    (critical : SourceCriticalCoordinates)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (j : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (v : SourcedJetChart (torusFirstStepModePeriodLattice p.T)) :
    let T := p.toNativeTrajectory hm critical
    let Γ := torusFirstStepModePeriodLattice p.T
    let D := T.native
    let A := movingNativeChart (S.P.O p.i p.y)
    let s := infraredScale D.shell j
    let τ := p.G.flavorTwist D
    let χ := canonicalLegCharacter τ
    let project := ExteriorAlgebra.map (p.G.projection D j)
    let wave (a : JetLeg) x := finiteVolumeBBFSiteField Γ τ
      (finiteVolumeBBFGridField Γ p.G.grid) a.1 a.2 x
    let V := sourceRGSourceFreeInput D T.shells T.prescription T.compensated j
    let δ := sourceRGSourceFieldDifference D T.shells T.prescription T.compensated T.sourceField j X
    ∀ hV : V.FiniteAt κ ρ s,
    sourcedJetChartDecode Γ (stoppedSourceSites p.T E) 2 κ ρ s v =
      (fun n a x => (∏ i, χ (a i) (infraredTorusImageEquiv Γ (x i, 0))) *
        planarSourcedPeriodization Γ (fun _ b i => (χ (b i)).compAddMonoidHom Γ.subtype)
          (fun n => δ (n + 2)) n a x) →
    (∀ n (a : Fin (n + 2) → JetLeg) x, ¬Even (n + 2) →
      sourcedJetChartDecode Γ (stoppedSourceSites p.T E) 2 κ ρ s v n a x = 0) ∧
    physicalT3HybridPreparedTwoSlot p.G A j V δ =
      project (p.G.read D κ ρ j (p.G.periodize D hκ hρ j V hV) +
        sourcedJetChartPolynomial Γ (stoppedSourceSites p.T E) κ ρ s (2 * p.G.modes) wave v) := by
  intro T Γ D A s τ χ project wave V δ hV hDecode
  exact T.twoSlotPin_eq_projectedCharts_of_gaugedDecode p.G X j hκ hρ
    (stoppedSourceSites p.T E) v hV hDecode

end TiltedIsing.Impl.RG.Packet3

end
