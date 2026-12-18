-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8SourcedRestart
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVRestartBalance
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarBalance
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedPlanarCharge
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalShellGram

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local instance stoppedS8BalancedRestartOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The projected UV restart and the regular planar comparison use the same
ordered anchors after passing to the physical quotient. -/
theorem stoppedSourceSites_eq_planarSiteClasses (T : RGTorusShape)
    (E : Finset CoefficientRgEdge) :
    stoppedSourceSites T E = (fun i : Fin (Fintype.card E) =>
      ((selectedPatchFourierCoord ((Fintype.equivFin E).symm i).val.1 : ℤ × ℤ) :
        (ℤ × ℤ) ⧸ Γ[T])) := by
  funext i
  let edge := ((Fintype.equivFin E).symm i).val
  change torusFirstStepModeQuotientEquiv T (edge.1 : HexCoord ⧸ rgPeriodLattice T.basis) = _
  rw [torusFirstStepModeQuotientEquiv_mk]
  rfl

/-- The physical replacement has the charge support required by the balanced
stopped prefix. The planar input and both UV charts carry the same charge law. -/
theorem s8Stopped_balancedSourcedRestart_of_projectedOrigin_and_initialError
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β d : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤ ENNReal.ofReal d)
    (critical : SourceCriticalCoordinates) {E : Finset CoefficientRgEdge}
    (X : CoefficientRgFiniteSource E) (rUV : ℝ)
    (o : (HexCoord ⧸ rgPeriodLattice p.T.basis) → HexCoord) (ho : ∀ q, (o q : HexCoord ⧸ rgPeriodLattice p.T.basis) = q)
    {κ ρ c C Bw Bvac rate M : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hC : 0 < C) (hBvac : 0 ≤ Bvac)
    (initial : SourcedJetChart Γ[p.T]) :
    let T := p.toNativeTrajectory hm critical
    let O := S.P.O p.i p.y
    let A := movingNativeChart O
    let s := O.shell.dStar.val
    let s₀ := infraredScale T.native.shell 0
    let R := 1 / (2 * ((E.card : ℝ) + 1) * C)
    let χ := canonicalLegCharacter (p.G.flavorTwist T.native)
    let project := ExteriorAlgebra.map (p.G.projection T.native 0)
    let read := project.toLinearMap.comp (sourcedJetChartPolynomial Γ[p.T] (stoppedSourceSites p.T E)
      κ ρ s₀ (2 * p.G.modes) (fun a z => physicalT3SiteGenerator p.G A (a,z)))
    let u := PhysicalT2BulkHistory.state A T.compensated
    let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT p.G p.frame
      O (S.P.cut p.i) rUV p.G.sites E
    let seed := (physicalT3_uvSmoothAlternatingRestartCharts (F.D.slice β) β p.ξ.val
      p.hT p.G p.frame O (S.P.cut p.i) rUV o X κ ρ hκ hρ).1
    let Z := p.stoppedZeroImageChart X κ ρ hκ hρ
    let replacement := initial + (seed - Z)
    let error := M * Real.exp (-rate * Real.sqrt ((p.T.scale : ℝ) * s₀))
    ‖X‖ ≤ R → (∀ i, physicalTorusUVJetFactor p.G p.frame O 0 i ≠ 0) →
    (∀ Y : CoefficientRgFiniteSource E, ‖Y‖ ≤ R →
      let vac := physicalTorusUVSiteLogOrder (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
        (S.P.cut p.i) rUV p.G.sites Y 0
      Summable (fun k => ‖vac k‖) ∧ (∑' k, ‖vac k‖) ≤ Bvac) →
    physicalT3_uvSmoothAlternatingWindingAt (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
      (S.P.cut p.i) rUV o E κ ρ s c C Bw hκ hρ O.shell.dStar.property →
    sourcedJetChartDecode Γ[p.T] (stoppedSourceSites p.T E) 2 κ ρ s₀ initial = (fun n a z =>
      (∏ i, χ (a i) (infraredTorusImageEquiv Γ[p.T] (z i, 0))) *
        planarSourcedPeriodization Γ[p.T] (fun _ a i => (χ (a i)).compAddMonoidHom (torusFirstStepModePeriodLattice p.T).subtype)
          (fun n => T.sourceField X (n + 2)) n a z) →
    read Z = read initial → ‖seed - Z‖ ≤ error →
    GrassmannEven (UV 0) ∧ GrassmannEven (UV X) ∧
    grassmannScalarPart p.G.modes (physicalT3RegularMoment p.G A u (UV 0) 0) ≠ 0 ∧
    grassmannScalarPart p.G.modes (physicalT3RegularMoment p.G A u (UV X) 0) ≠ 0 ∧
    (∀ n a z, ¬Even (n+2) →
      sourcedJetChartDecode Γ[p.T] (stoppedSourceSites p.T E) 2 κ ρ s₀ replacement n a z = 0) ∧
    (∀ n (a : Fin (n+2) → JetLeg) z, ¬ InfraredBalancedLabels (fun i => (a i).1) →
      sourcedJetChartDecode Γ[p.T] (stoppedSourceSites p.T E) 2 κ ρ s₀ replacement n a z = 0) ∧
    project (physicalT3NativeRegularPrepared p.G A u (UV X) 0 -
      physicalT3NativeRegularPrepared p.G A u (UV 0) 0) = read replacement ∧
    ‖replacement - initial‖ ≤ error := by
  intro T O A s s₀ R χ project read u UV seed Z replacement error
    hX hFactors hVac hWind hDecode hRead hError
  obtain ⟨hEven₀, hEven₁, hScalar₀, hScalar₁, hOdd, hPrepared, hNorm⟩ :=
    s8Stopped_sourcedRestart_of_projectedOrigin_and_initialError p hm critical X rUV o ho
      hκ hρ hC hBvac initial hX hFactors hVac hWind hDecode hRead hError
  refine ⟨hEven₀, hEven₁, hScalar₀, hScalar₁, hOdd, ?_, hPrepared, hNorm⟩
  intro n a z ha
  have hSeed : sourcedJetChartDecode Γ[p.T] (stoppedSourceSites p.T E) 2 κ ρ s₀ seed n a z = 0 :=
    physicalT3_uvSmoothAlternatingRestartCharts_torus_decode_unbalanced_of_windingAt
    (F.D.slice β) β p.ξ.val p.hT p.G p.frame O (S.P.cut p.i) rUV o X hκ hρ hX hWind n a z ha
  have hScale : s₀ = s / 2 := uvPlaneExit_infraredScale_zero O
  have hZero : sourcedJetChartDecode Γ[p.T] (stoppedSourceSites p.T E) 2 κ ρ s₀ Z n a z = 0 := by
    rw [hScale]
    exact physicalFieldBarePlanarSmoothChart_zeroImageSeed_decode_unbalanced (F.D.slice β) β
      p.ξ.val (S.P.cut p.i).cutoff.weights p.G p.frame O (stoppedSourceSites p.T E) κ ρ s hκ hρ
      O.shell.dStar.property X hX hWind.2.1 n a z ha
  have hInitial : sourcedJetChartDecode Γ[p.T] (stoppedSourceSites p.T E) 2 κ ρ s₀ initial n a z = 0 := by
    rw [hDecode]
    have hz (y : Fin (n+2) → Pt) : T.sourceField X (n+2) a y = 0 :=
      T.sourceField_eq_zero_of_unbalanced X a y ha
    simp only [planarSourcedPeriodization, finiteVolumeRelativePeriodization, hz, mul_zero, tsum_zero]
  change sourcedJetChartDecode Γ[p.T] (stoppedSourceSites p.T E) 2 κ ρ s₀ (initial + (seed - Z)) n a z = 0
  simp only [sourcedJetChartDecode, lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply,
    add_div, sub_div] at hSeed hZero hInitial ⊢
  rw [hInitial, hSeed, hZero, sub_zero, add_zero]

end TiltedIsing.Impl.RG.Packet3
