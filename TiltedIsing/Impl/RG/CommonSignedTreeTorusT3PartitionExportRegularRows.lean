-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportSourcedOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8RegularRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8ScalarReserve

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

local instance partitionRegularRowsFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Compare the regular scalar increment using the selected shell realization
and the half-reserve obtained from the ordinary and sourced prefix masses. -/
theorem s8Stopped_regularTaylorRows_of_sampledShell_and_prefixMass
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {N : ℕ} (p : S8SelectorPoint S N β)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
    (critical : SourceCriticalCoordinates) (j : ℕ)
    {H I lo κ Kₛ c₁ cΓ Cp a ρ M error bulkError c cBulk cWind Mwind R Rwind r K B : ℝ}
    (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo) (hκ : 0 ≤ κ)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (ha : 0 < a) (hCp : 0 ≤ Cp)
    (hKₛ : κ + a * Real.sqrt (Real.sqrt 2) ≤ Kₛ) (hρ : 0 < ρ)
    (hM : 0 ≤ M) (hError : 0 ≤ error) (hBulk : 0 ≤ bulkError) (hWind : 0 ≤ Mwind)
    (hc : 0 ≤ c) (hcBulk : c ≤ cBulk) (hcWind : c ≤ cWind)
    (hr : 0 ≤ r) (hrR : r < R) (hRwind : R ≤ Rwind) (hArea : 2 * (M + error) < Real.pi)
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra p.G.modes)
    (response : CoefficientRgFiniteSourceFunctional E) :
    let T := p.toNativeTrajectory hm critical
    let D := T.native
    let A := movingNativeChart (S.P.O p.i p.y)
    let u := PhysicalT2BulkHistory.state A T.compensated
    let Γ := torusFirstStepModePeriodLattice p.T
    let g := T.shells j
    let τ := p.G.flavorTwist D
    let χ := canonicalLegCharacter τ
    let s := infraredScale D.shell
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    let L := max (c₁ / cg) ((Cp / cg) * Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha))
    let prep X := physicalT3NativeRegularPrepared p.G A u (UV X) j
    let aug k X := grassmannScalarPart p.G.modes (physicalT3RegularMoment p.G A u (UV X) k)
    let project := ExteriorAlgebra.map (p.G.projection D j)
    let wave (l : JetLeg) x := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ p.G.grid) l.1 l.2 x
    let V := sourceRGSourceFreeInput D T.shells T.prescription T.compensated j
    let cost := (p.T.scale : ℝ) * D.shell.dStar.val
    50 * Real.sqrt cg ≤ ρ → s 0 ≤ 1 →
    T.IsMatched → rgTorusShapeNorm p.T ≤ H → ‖jetAdaptedMomentumInverse D‖ ≤ I →
    lo ≤ (p.T.scale : ℝ) * s j → SourceRGShellBounds D j Kₛ c₁ cΓ g →
    (∀ (l m : JetLeg) (x : ℤ × ℤ), ‖(sourceRGShellPairing D g).value (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight Kₛ (s j) x ≤ Cp * (s j) ^ (1 + (l.2.order + m.2.order))) →
    2 * Real.exp 1 * max (4 * (error + L * bulkError * (2 * M + error)) + Mwind) 1 / R ≤ K →
    L * B + L * s 0 ^ 2 * (M + error) ≤ 1 / 2 →
    response.scaleTerm j = T.shellSource j →
    ∀ (hV : V.FiniteAt κ ρ (s j)) (Q : FiniteVolumeJetChart Γ),
    let P := p.G.periodize D hκ hρ j V hV
    WitnessGridChartBalanced Q → project (prep 0) = project (p.G.read D κ ρ j Q) →
    max ‖Q‖ ‖P‖ ≤ B →
    ‖Q - P‖ ≤ bulkError * Real.exp (-cBulk * Real.sqrt ((p.T.scale : ℝ) * s j)) →
    (∀ X, ‖X‖ < R → AnalyticAt ℂ UV X ∧ AnalyticAt ℂ (T.shellSource j) X ∧ GrassmannEven (UV X) ∧
      aug 0 X ≠ 0 ∧ (∀ k ≤ j, Summable fun d => ‖physicalT3NativeRegularVacuumOrder p.G A u (UV X) k d‖)) →
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ < Rwind →
      ‖T.twoSlotDiag p.G j X - T.shellSource j X‖ ≤ Mwind * dyadicSourceTerm (1 / 2) cWind cost j) →
    (∀ X, ‖X‖ < R → ∃ U Uplane : SourcedJetChart Γ,
      sourcedJetChartDecode Γ (stoppedSourceSites p.T E) 2 κ ρ (s j) Uplane =
        (fun n f x => (∏ i, χ (f i) (infraredTorusImageEquiv Γ (x i, 0))) *
          planarSourcedPeriodization Γ (fun _ b i => (χ (b i)).compAddMonoidHom Γ.subtype)
            (fun n => sourceRGSourceFieldDifference D T.shells T.prescription T.compensated
              T.sourceField j X (n + 2)) n f x) ∧
      stoppedS8ChartSupport Γ (stoppedSourceSites p.T E) κ ρ (s j) U ∧
      project (prep X - prep 0) =
        project (sourcedJetChartPolynomial Γ (stoppedSourceSites p.T E) κ ρ (s j) (2 * p.G.modes) wave U) ∧
      ‖Uplane‖ ≤ (7 / 3 : ℝ) ^ j * M ∧
      ‖U - Uplane‖ ≤ (7 / 3 : ℝ) ^ j * (error * Real.exp (-c * Real.sqrt ((p.T.scale : ℝ) * s j)))) →
    Nonempty (HmsosSampledScalarTaylorRows E r K (dyadicSourceTerm (1 / 2) c cost j)
      (fun X => physicalT3NativeSourceScalarIncrement (aug j 0) (aug j X) (aug (j+1) 0) (aug (j+1) X) -
        response.scaleTerm j X)) := by
  intro T D A u Γ g τ χ s cg L prep aug project wave V cost hDeg hs hMatch hShape hInv hStop hShell hPoint
    hK hHalf hTerm hV Q P hBalanced hOrd hBase hWindBulk hAnalytic hWinding hPrefix
  obtain ⟨hEigen, hcg, hL, hPt, hLine, l, m, hGram, hl, hRight⟩ :=
    s8Stopped_scalarShellReserve_of_sampledBounds p hm critical j hH hI hlo hκ hc₁ hcΓ
      ha hCp hKₛ hMatch hShape hInv hStop hShell hPoint
  have hReserve : 4 * ((5 / 4) * Real.sqrt cg / ρ) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hρ, one_mul]
    nlinarith only [hDeg, Real.sqrt_nonneg cg]
  apply s8Stopped_regularTaylorRows_of_balancedCharts_and_diagWinding p hm critical UV j
    hκ hρ hcg hL hReserve hM hError hBulk hWind hc hcBulk hcWind hr hrR hRwind hArea hK g response
    hTerm hs hEigen l m hGram hl hRight hPt hLine hV Q hBalanced hOrd hWindBulk hAnalytic hWinding
  intro X hX
  obtain ⟨U, Uplane, hDecode, hSupport, hRead, hPlane, hErrorAt⟩ := hPrefix X hX
  have hActual : ‖U‖ ≤ ‖Uplane‖ +
      (7 / 3 : ℝ) ^ j * (error * Real.exp (-c * Real.sqrt ((p.T.scale : ℝ) * s j))) := calc
    ‖U‖ = ‖(U - Uplane) + Uplane‖ := by rw [sub_add_cancel]
    _ ≤ ‖U - Uplane‖ + ‖Uplane‖ := norm_add_le ..
    _ ≤ _ := by
      rw [add_comm]
      exact add_le_add le_rfl hErrorAt
  have hMass := s8Stopped_scalarReserve_of_prefixMass_and_error D.shell hL.le hM hError hc
    hBase hPlane hActual hHalf
  exact ⟨U, Uplane, hDecode, hSupport, hRead, hMass, hPlane, hErrorAt⟩

end TiltedIsing.Impl.RG.Packet3

end
