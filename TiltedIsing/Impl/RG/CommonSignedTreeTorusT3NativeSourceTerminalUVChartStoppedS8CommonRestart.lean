-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8Prefix
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8CommonDiscMass

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8BalancedRestartPrice

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local instance stoppedS8CommonRestartOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The common-disc planar chart at zero is the actual running source seed
used by the projected UV restart. This supplies its ordered decode on the
same quotient anchors and scale as the regular prefix. -/
theorem s8Stopped_commonDisc_initialDecode
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β d : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤ ENNReal.ofReal d)
    (critical : SourceCriticalCoordinates) {E : Finset CoefficientRgEdge}
    (X : CoefficientRgFiniteSource E) (κ ρ : ℝ) (P : ℕ → SourcedJetChart Γ[p.T]) :
    let T := p.toNativeTrajectory hm critical
    let χ := canonicalLegCharacter (p.G.flavorTwist T.native)
    let s := infraredScale T.native.shell
    let field j n := sourceRGSourceFieldDifference T.native T.shells T.prescription
      T.compensated T.sourceField j X (n + 2)
    (∀ j, sourcedJetChartDecode Γ[p.T] (stoppedSourceSites p.T E) 2 κ ρ (s j) (P j) =
      (fun n a z =>
        (∏ i, χ (a i) (infraredTorusImageEquiv Γ[p.T] (z i, 0))) *
          planarSourcedPeriodization Γ[p.T] (fun _ a i => (χ (a i)).compAddMonoidHom Γ[p.T].subtype)
            (field j) n a z)) →
    sourcedJetChartDecode Γ[p.T] (stoppedSourceSites p.T E) 2 κ ρ (s 0) (P 0) =
      (fun n a z =>
        (∏ i, χ (a i) (infraredTorusImageEquiv Γ[p.T] (z i, 0))) *
          planarSourcedPeriodization Γ[p.T] (fun _ a i => (χ (a i)).compAddMonoidHom Γ[p.T].subtype)
            (fun n => T.sourceField X (n + 2)) n a z) := by
  intro T χ s field hP
  exact hP 0

/-- Use the common-disc planar chart at shell zero in the balanced restart.
The returned chart and error are the seed inputs of the selected prefix. -/
theorem s8Stopped_balancedRestart_of_commonDiscCharts
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β d : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤ ENNReal.ofReal d)
    (critical : SourceCriticalCoordinates) {E : Finset CoefficientRgEdge}
    (X : CoefficientRgFiniteSource E) (rUV : ℝ)
    (o : (HexCoord ⧸ rgPeriodLattice p.T.basis) → HexCoord) (ho : ∀ q, (o q : HexCoord ⧸ rgPeriodLattice p.T.basis) = q)
    {κ ρ c C Bw Bvac rate M σ τ B θ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hC : 0 < C) (hBvac : 0 ≤ Bvac)
    (hN : (s8Stopped_initialError_of_commonDisc_and_lengthMass S E).choose ≤ p.T.scale)
    (P : ℕ → SourcedJetChart Γ[p.T]) :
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
    let replacement := P 0 + (seed - Z)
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
    (∀ j, sourcedJetChartDecode Γ[p.T] (stoppedSourceSites p.T E) 2 κ ρ
      (infraredScale T.native.shell j) (P j) = (fun n a z =>
      (∏ i, χ (a i) (infraredTorusImageEquiv Γ[p.T] (z i, 0))) *
        planarSourcedPeriodization Γ[p.T] (fun _ a i => (χ (a i)).compAddMonoidHom Γ[p.T].subtype)
          (fun n => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
            T.sourceField j X (n + 2)) n a z)) →
    (∀ m (e : Fin (m+1) → E), physicalFieldBarePlanarSmoothLengthBound
      (F.D.slice β) β p.ξ.val (S.P.cut p.i).cutoff.weights p.G p.frame O (Subtype.val ∘ e)
      κ ρ s σ τ hρ O.shell.dStar.property (B * C^(m+1))) →
    θ * (Bw * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
      (fun e : E => torusFirstStepModeCoordinates e.val.1)))) +
      (2 * θ) * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[p.T] (stoppedSourceSites p.T E))) * B ≤ M →
    read Z = read (P 0) →
    GrassmannEven (UV 0) ∧ GrassmannEven (UV X) ∧
    grassmannScalarPart p.G.modes (physicalT3RegularMoment p.G A u (UV 0) 0) ≠ 0 ∧
    grassmannScalarPart p.G.modes (physicalT3RegularMoment p.G A u (UV X) 0) ≠ 0 ∧
    stoppedS8ChartSupport Γ[p.T] (stoppedSourceSites p.T E) κ ρ s₀ replacement ∧
    project (physicalT3NativeRegularPrepared p.G A u (UV X) 0 -
      physicalT3NativeRegularPrepared p.G A u (UV 0) 0) = read replacement ∧
    ‖replacement - P 0‖ ≤ error := by
  intro T O A s s₀ R χ project read u UV seed Z replacement error
    hσ hτ hBw hB hθ hθ₁ hRate hRateWind hRateTail hs hX hFactors hVac hWind hDecode hLength
    hPrice hRead
  have hInitial := s8Stopped_commonDisc_initialDecode p hm critical X κ ρ P hDecode
  obtain ⟨he₀, he₁, ha₀, ha₁, hOdd, hBal, hPrepared, hError⟩ :=
    s8Stopped_balancedSourcedRestart_of_commonDiscPrice p hm critical X rUV o ho
      hκ hρ hC hBvac hN (P 0) hσ hτ hBw hB hθ hθ₁ hRate hRateWind hRateTail
      hs hX hFactors hVac hWind hInitial hLength hPrice hRead
  exact ⟨he₀, he₁, ha₀, ha₁, ⟨hOdd, hBal⟩, hPrepared, hError⟩

end TiltedIsing.Impl.RG.Packet3

end
