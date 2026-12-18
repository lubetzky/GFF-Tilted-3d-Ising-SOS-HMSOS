-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8ScalarShellReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8OrderArea

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

local instance partitionSourcedOrdersFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Absolute sourced regular orders on the selected frame follow from the
balanced chart and the sampled shell reserve at that step. -/
theorem s8Stopped_regularSourcedOrders_of_balancedCharts_and_sampledBounds
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {N : ℕ} (p : S8SelectorPoint S N β) (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
    (critical : SourceCriticalCoordinates) (j : ℕ)
    {H I lo κ K c₁ cΓ Cp a ρ M error rate : ℝ} (hH : 1 ≤ H) (hI : 1 ≤ I)
    (hlo : 0 < lo) (hκ : 0 ≤ κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (ha : 0 < a) (hCp : 0 ≤ Cp) (hK : κ + a * Real.sqrt (Real.sqrt 2) ≤ K)
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hError : 0 ≤ error) (hRate : 0 ≤ rate)
    {E : Finset CoefficientRgEdge} (UV₀ UV₁ : Algebra p.G.modes) :
    let T := p.toNativeTrajectory hm critical
    let D := T.native
    let A := movingNativeChart (S.P.O p.i p.y)
    let u := PhysicalT2BulkHistory.state A T.compensated
    let Γ := torusFirstStepModePeriodLattice p.T
    let g := T.shells j
    let τ := p.G.flavorTwist D
    let s := infraredScale D.shell j
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    let L := max (c₁ / cg) ((Cp / cg) * Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha))
    let prep UV := physicalT3NativeRegularPrepared p.G A u UV j
    let project := ExteriorAlgebra.map (p.G.projection D j)
    let wave l x := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ p.G.grid)
      (l : JetLeg).1 l.2 x
    50 * Real.sqrt cg ≤ ρ → infraredScale D.shell 0 ≤ 1 →
    T.IsMatched → rgTorusShapeNorm p.T ≤ H → ‖jetAdaptedMomentumInverse D‖ ≤ I →
    lo ≤ (p.T.scale : ℝ) * s → SourceRGShellBounds D j K c₁ cΓ g →
    (∀ (l r : JetLeg) (x : ℤ × ℤ),
      ‖(sourceRGShellPairing D g).value (l, x) (r, 0)‖ *
        jetKernelOneStepLineWeight K s x ≤ Cp * s ^ (1 + (l.2.order + r.2.order))) →
    ∀ (Q Qplane : FiniteVolumeJetChart Γ) (V P : SourcedJetChart Γ),
    WitnessGridChartBalanced Q → stoppedS8ChartSupport Γ (stoppedSourceSites p.T E) κ ρ s V →
    project (prep UV₀) = project (p.G.read D κ ρ j Q) →
    project (prep UV₁ - prep UV₀) =
      project (sourcedJetChartPolynomial Γ (stoppedSourceSites p.T E) κ ρ s (2 * p.G.modes) wave V) →
    L * max ‖Q‖ ‖Qplane‖ + L * s ^ 2 * max ‖V‖ ‖P‖ ≤ 1 →
    ‖P‖ ≤ (7 / 3 : ℝ) ^ j * M →
    ‖V - P‖ ≤ (7 / 3 : ℝ) ^ j * (error * Real.exp (-rate * Real.sqrt ((p.T.scale : ℝ) * s))) →
    Summable (fun k => ‖physicalT3NativeRegularVacuumOrder p.G A u UV₀ j k‖) →
    Summable (fun k => ‖physicalT3NativeRegularVacuumOrder p.G A u UV₁ j k‖) := by
  intro T D A u Γ g τ s cg L prep project wave hDeg hs hMatch hShape hInv hStop hShell hPoint
    Q Qplane V P hBalanced hSupport hOrd hRead hMass hPlane hErrorBound hSum
  obtain ⟨hEigen, hcg, hL, hPt, hLine, l, r, hGram, hl, hr⟩ :=
    s8Stopped_scalarShellReserve_of_sampledBounds p hm critical j hH hI hlo hκ hc₁ hcΓ
      ha hCp hK hMatch hShape hInv hStop hShell hPoint
  have hReserve : 4 * ((5 / 4) * Real.sqrt cg / ρ) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hρ, one_mul]
    nlinarith only [hDeg, Real.sqrt_nonneg cg]
  have hSmall : L * (‖Q‖ + s ^ 2 * ‖V‖) ≤ 1 := by
    rw [mul_add, ← mul_assoc]
    exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) hL.le)
      (mul_le_mul_of_nonneg_left (le_max_left ..) (mul_nonneg hL.le (sq_nonneg s)))).trans hMass
  exact (s8Stopped_centeredOrderArea_of_balancedCharts p.G A u j UV₀ UV₁ κ ρ cg L
    hκ hρ hcg hL.le hReserve E g hEigen l r hGram hl hr hPt hLine
    Q V P hs hM hError hRate hPlane hErrorBound hBalanced hSupport hOrd hRead hSmall).2 hSum

end TiltedIsing.Impl.RG.Packet3

end
