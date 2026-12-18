-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportRegularRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonTerminal
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8ScalarReserve

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

local instance comparisonRegularRowsFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Use the stopped prefix first for absolute sourced orders and then
for the signed regular Taylor rows. The zero-amplitude orders come
from the raw vacuum calculation on the same UV polynomial. -/
theorem s8Stopped_comparisonRegularRows_of_prefix_and_diagonal
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {N : ℕ} (p : S8SelectorPoint S N β)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
    (critical : SourceCriticalCoordinates)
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
    let J := p.frame.J
    let τ := p.G.flavorTwist D
    let χ := canonicalLegCharacter τ
    let s := infraredScale D.shell
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    let L := max (c₁ / cg) ((Cp / cg) * Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha))
    let prep j X := physicalT3NativeRegularPrepared p.G A u (UV X) j
    let aug k X := grassmannScalarPart p.G.modes (physicalT3RegularMoment p.G A u (UV X) k)
    let project j := ExteriorAlgebra.map (p.G.projection D j)
    let wave (l : JetLeg) x := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ p.G.grid) l.1 l.2 x
    let V := sourceRGSourceFreeInput D T.shells T.prescription T.compensated
    let cost := (p.T.scale : ℝ) * D.shell.dStar.val
    50 * Real.sqrt cg ≤ ρ → s 0 ≤ 1 →
    T.IsMatched → rgTorusShapeNorm p.T ≤ H → ‖jetAdaptedMomentumInverse D‖ ≤ I →
    ∀ (selected : Fin 2 → Fin p.G.modes), PhysicalT3TerminalGeometry p.G A u selected J lo (2 * lo) →
    (∀ j < J, SourceRGShellBounds D j Kₛ c₁ cΓ (T.shells j)) →
    (∀ j < J, ∀ (l m : JetLeg) (x : ℤ × ℤ),
      ‖(sourceRGShellPairing D (T.shells j)).value (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight Kₛ (s j) x ≤ Cp * (s j) ^ (1 + (l.2.order + m.2.order))) →
    2 * Real.exp 1 * max (4 * (error + L * bulkError * (2 * M + error)) + Mwind) 1 / R ≤ K →
    L * B + L * s 0 ^ 2 * (M + error) ≤ 1 / 2 →
    response.scaleTerm = T.shellSource →
    ∀ (hV : ∀ j, (V j).FiniteAt κ ρ (s j)) (Q : ℕ → FiniteVolumeJetChart Γ),
    let P j := p.G.periodize D hκ hρ j (V j) (hV j)
    (∀ j < J, WitnessGridChartBalanced (Q j) ∧ project j (prep j 0) = project j (p.G.read D κ ρ j (Q j))) →
    (∀ j < J, max ‖Q j‖ ‖P j‖ ≤ B) →
    (∀ j < J, ‖Q j - P j‖ ≤ bulkError * Real.exp (-cBulk * Real.sqrt ((p.T.scale : ℝ) * s j))) →
    (∀ j < J, Summable fun d => ‖physicalT3NativeRegularVacuumOrder p.G A u (UV 0) j d‖) →
    (∀ X, ‖X‖ < R → AnalyticAt ℂ UV X ∧ (∀ j < J, AnalyticAt ℂ (T.shellSource j) X) ∧
      GrassmannEven (UV X) ∧ aug 0 X ≠ 0) →
    (∀ j < J, ∀ X : CoefficientRgFiniteSource E, ‖X‖ < Rwind →
      ‖T.twoSlotDiag p.G j X - T.shellSource j X‖ ≤ Mwind * dyadicSourceTerm (1 / 2) cWind cost j) →
    (∀ j < J, ∀ X, ‖X‖ < R → ∃ U Uplane : SourcedJetChart Γ,
      sourcedJetChartDecode Γ (stoppedSourceSites p.T E) 2 κ ρ (s j) Uplane =
        (fun n f x => (∏ i, χ (f i) (infraredTorusImageEquiv Γ (x i, 0))) *
          planarSourcedPeriodization Γ (fun _ b i => (χ (b i)).compAddMonoidHom Γ.subtype)
            (fun n => sourceRGSourceFieldDifference D T.shells T.prescription T.compensated
              T.sourceField j X (n + 2)) n f x) ∧
      stoppedS8ChartSupport Γ (stoppedSourceSites p.T E) κ ρ (s j) U ∧
      project j (prep j X - prep j 0) =
        project j (sourcedJetChartPolynomial Γ (stoppedSourceSites p.T E) κ ρ (s j) (2 * p.G.modes) wave U) ∧
      L * max ‖Q j‖ ‖P j‖ + L * s j ^ 2 * max ‖U‖ ‖Uplane‖ ≤ 1 ∧
      ‖Uplane‖ ≤ (7 / 3 : ℝ) ^ j * M ∧
      ‖U - Uplane‖ ≤ (7 / 3 : ℝ) ^ j * (error * Real.exp (-c * Real.sqrt ((p.T.scale : ℝ) * s j)))) →
    ∀ j < J, Nonempty (HmsosSampledScalarTaylorRows E r K (dyadicSourceTerm (1 / 2) c cost j)
      (fun X => physicalT3NativeSourceScalarIncrement (aug j 0) (aug j X) (aug (j+1) 0) (aug (j+1) X) -
        response.scaleTerm j X)) := by
  intro T D A u Γ J τ χ s cg L prep aug project wave V cost hDeg hs hMatch hShape hInv
    selected hGeo hShell hPoint hK hHalf hTerm hV Q P hOrd hBase hBulkError hVac hAnalytic hDiag hPrefix j hj
  have hFloor := (p.shellFloors_of_terminalGeometry selected u hGeo).1
  have hSourced (k : ℕ) (hk : k < J) (X : CoefficientRgFiniteSource E) (hX : ‖X‖ < R) :
      Summable fun d => ‖physicalT3NativeRegularVacuumOrder p.G A u (UV X) k d‖ := by
    obtain ⟨U, Uplane, _, hSupport, hRead, hMass, hPlane, hErrorAt⟩ := hPrefix k hk X hX
    exact s8Stopped_regularSourcedOrders_of_balancedCharts_and_sampledBounds p hm critical k
      hH hI hlo hκ hc₁ hcΓ ha hCp hKₛ hρ hM hError hc (E := E) (UV 0) (UV X)
      hDeg hs hMatch hShape hInv (hFloor k hk.le) (hShell k hk) (hPoint k hk)
      (Q k) (P k) U Uplane (hOrd k hk).1 hSupport (hOrd k hk).2 hRead
      hMass hPlane hErrorAt (hVac k hk)
  apply s8Stopped_regularTaylorRows_of_sampledShell_and_prefixMass p hm critical j hH hI hlo hκ hc₁ hcΓ
    ha hCp hKₛ hρ hM hError hBulk hWind hc hcBulk hcWind hr hrR hRwind hArea UV response
    hDeg hs hMatch hShape hInv (hFloor j hj.le) (hShell j hj) (hPoint j hj) hK hHalf
    (congrFun hTerm j) (hV j) (Q j) (hOrd j hj).1 (hOrd j hj).2 (hBase j hj) (hBulkError j hj)
  · intro X hX
    obtain ⟨hUV, hShell, hEven, hAug⟩ := hAnalytic X hX
    exact ⟨hUV, hShell j hj, hEven, hAug, fun k hk => hSourced k (hk.trans_lt hj) X hX⟩
  · exact hDiag j hj
  · intro X hX
    obtain ⟨U, Uplane, hDecode, hSupport, hRead, _, hPlane, hErrorAt⟩ := hPrefix j hj X hX
    exact ⟨U, Uplane, hDecode, hSupport, hRead, hPlane, hErrorAt⟩

end TiltedIsing.Impl.RG.Packet3

end
