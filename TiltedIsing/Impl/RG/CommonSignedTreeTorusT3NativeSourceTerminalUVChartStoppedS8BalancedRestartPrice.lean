-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8BalancedRestart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8InitialError
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalShellGram
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVRestartBalance
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarBalance
import Mathlib.Tactic.Positivity

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local instance stoppedS8BalancedRestartPriceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The common-disc price pays for the balanced shell-zero replacement
against the running planar chart, including the omitted relative images. -/
theorem s8Stopped_balancedSourcedRestart_of_commonDiscPrice
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β d : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤ ENNReal.ofReal d)
    (critical : SourceCriticalCoordinates) {E : Finset CoefficientRgEdge}
    (X : CoefficientRgFiniteSource E) (rUV : ℝ)
    (o : (HexCoord ⧸ rgPeriodLattice p.T.basis) → HexCoord) (ho : ∀ q, (o q : HexCoord ⧸ rgPeriodLattice p.T.basis) = q)
    {κ ρ c C Bw Bvac rate M σ τ B θ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hC : 0 < C) (hBvac : 0 ≤ Bvac)
    (hN : (s8Stopped_initialError_of_commonDisc_and_lengthMass S E).choose ≤ p.T.scale)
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
    0 ≤ σ → 0 ≤ τ → 0 ≤ Bw → 0 ≤ B → 0 < θ → θ < 1 →
    0 ≤ rate → rate ≤ c →
    rate ≤ min (τ * Real.sqrt (1 / (48 * S.H.val))) (σ / (96 * S.H.val)) → s ≤ 1 →
    ‖X‖ ≤ θ * R → (∀ i, physicalTorusUVJetFactor p.G p.frame O 0 i ≠ 0) →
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
    (∀ m (e : Fin (m+1) → E), physicalFieldBarePlanarSmoothLengthBound
      (F.D.slice β) β p.ξ.val (S.P.cut p.i).cutoff.weights p.G p.frame O (Subtype.val ∘ e)
      κ ρ s σ τ hρ O.shell.dStar.property (B * C^(m+1))) →
    θ * (Bw * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
      (fun e : E => torusFirstStepModeCoordinates e.val.1)))) +
      (2 * θ) * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[p.T] (stoppedSourceSites p.T E))) * B ≤ M →
    read Z = read initial →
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
    hσ hτ hBw hB hθ hθ₁ hRate hRateWind hRateTail hs hX hFactors hVac hWind hDecode hLength
    hPrice hRead
  have hRadius : 0 ≤ R := by dsimp only [R]; positivity
  have hDisc := hX.trans (mul_le_of_le_one_left hRadius hθ₁.le)
  have hError := (s8Stopped_initialError_of_commonDisc_and_lengthMass S E).choose_spec
    p hN rUV o hκ hρ hσ hτ hC hBw hB hθ hθ₁ hRate hRateWind hRateTail
    hs hWind hLength hPrice X hX
  have hScale : s₀ = s / 2 := uvPlaneExit_infraredScale_zero O
  have hSeedError : ‖seed - Z‖ ≤ error := by
    dsimp only [error]
    rw [hScale]
    exact hError
  exact s8Stopped_balancedSourcedRestart_of_projectedOrigin_and_initialError p hm critical X
    rUV o ho hκ hρ hC hBvac initial hDisc hFactors hVac hWind hDecode hRead hSeedError

end TiltedIsing.Impl.RG.Packet3
