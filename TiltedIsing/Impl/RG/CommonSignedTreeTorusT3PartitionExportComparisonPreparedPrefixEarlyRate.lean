-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8UniformCommonDiscPrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonUVRestartBeforePacking

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceSourcedPrefixCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8BalancedRestartPrice
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8ProjectedOrigin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8ReadInputs
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalShellGram
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVRestartBalance
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarBalance
import Mathlib.Tactic.Positivity

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8CommonDiscMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8CommonRestart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8Prefix

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8CommonDiscRestart

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal NNReal Topology

local instance stoppedS8ComparisonEarlyRateOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- Run the support-uniform prepared prefix with the UV restart ceiling
chosen before the working rate and the initializer packing requirement. -/
theorem s8Stopped_balancedPrefix_on_comparisonDisc_of_selectedCaps_beforeWorkingRate
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (hW : Nonempty W.weights)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    {a : ℝ} {pressure : {x : ℝ // 0 < x}}
    (hShort : S8SelectedShortCaps S a pressure.val) (hG : S8SelectedReceiverGuards S pressure)
    (hScaleCaps : S8SelectedSourcedPrefixScaleCaps S hL hP pressure)
    (hMarkedRadius : S8SelectedPositiveMarkedRadius S)
    (Cflow : JetFlowConstants)
    {H I lo cPlanar Kshell Cp sMax bulkMax : ℝ}
    (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo)
    (hcPlanar : 0 < cPlanar) (hCp : 0 ≤ Cp) (hsMax : 0 < sMax)
    (hBulkMax : 0 ≤ bulkMax)
    (hCost : lastMode_physicalShellGramCost H I lo Cflow.c₁ cPlanar ≤ Cflow.cΓ)
    (hDegree : 50 * Real.sqrt (lastMode_physicalShellGramCost H I lo Cflow.c₁ cPlanar) ≤ Cflow.ρ)
    {extBound : ℝ} {hExt : 0 < extBound}
    {hFree : ∀ i : W.weights, pressure.val ≤ freeDimerPressure i.val}
    (hComparison : S8SelectedExplicitComparisonCaps S hL hP pressure hlo
      hExt (zero_lt_one.trans_le Cflow.rho_ge_one) hFree)
    :
    ∃ κMax : ℝ, 0 < κMax ∧
    ∀ (κ cap aGrowth : ℝ) (hκ : 0 < κ), κ ≤ κMax → 0 < cap → ∀ (ha : 0 < aGrowth),
    κ + cap + aGrowth * Real.sqrt (Real.sqrt 2) ≤ Kshell → κ + cap ≤ Cflow.κ →
    ∀ (runningRadius : Finset CoefficientRgEdge → NNReal), (∀ E, 0 < runningRadius E) →
    ∀ (R B : ℝ), 0 < R → 0 ≤ B →
    ∀ (Aerr : ℝ), 0 ≤ Aerr → ∀ Kpack : ℝ,
    let cg := lastMode_physicalShellGramCost H I lo Cflow.c₁ cPlanar
    let Λ := Cflow.c₁ / cg
    let L := max Λ ((Cp / cg) * Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha))
    ∃ C : ℝ, 0 < C ∧ Kpack ≤ C ∧
    ∃ (rad : NNReal) (budget : ℝ≥0∞), 0 < rad ∧ budget < ⊤ ∧
    (∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β),
      firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree rad ≤ budget) ∧
    ∃ c Lp q factor : ℝ, ∃ hc : 0 < c, c ≤ cap ∧ 0 ≤ Lp ∧ 0 < q ∧ 0 < factor ∧
    ∃ ready : Set ℝ, (∀ᶠ β : ℝ in atTop, β ∈ ready) ∧
    ∀ (rate rate' : ℝ), 0 < rate' → rate' < rate → rate ≤ q →
    ∃ Bprefix ≥ 0, ∃ d₀ > 0, ∃ ε > 0,
    ∀ (E : Finset CoefficientRgEdge), E.Nonempty → ∃ N₀ : ℕ,
    ∀ M : ℝ, 0 < M → M ≤ ε →
    ∃ Lword > 0, ∃ θ r : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < r ∧ r ≤ (↑(min rad (runningRadius E)) : ℝ) / 2 ∧
    r ≤ θ * (1 / (2 * ((E.card : ℝ) + 1) * C)) ∧ r ≤ 1 / (2 * Lword * ((E.card : ℝ) + 1)) ∧
    ∀ {β : ℝ}, β ∈ ready → ∀ (_hβ : β ∈ (F.D.slice β).betaRange), ∃ Nuv : ℕ,
    ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β), Nuv ≤ p.T.scale →
    ∀ (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤ ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (critical : SourceCriticalCoordinates),
    let T := p.toNativeTrajectory hm critical
    let O := S.P.O p.i p.y
    let s := infraredScale T.native.shell
    (∀ j, (∀ n a z, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun X : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference T.native T.shells
        T.prescription T.compensated T.sourceField j X n a z) p 0 (runningRadius E)) ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow j Cflow.κ Cflow.ρ e) ∧
        (∑' z, T.runningSourceWordRow j Cflow.κ Cflow.ρ e z) * R ^ m ≤ (7 / 6 : ℝ) ^ j * B) →
    ∀ (rUV : ℝ), rUV ≠ 0 →
    ∀ (X : CoefficientRgFiniteSource E), ‖X‖ ≤ r →
    let χ := canonicalLegCharacter (p.G.flavorTwist T.native)
    let Γ := torusFirstStepModePeriodLattice p.T
    let e := stoppedSourceSites p.T E
    let K j n := sourceRGSourceFieldDifference T.native T.shells T.prescription
      T.compensated T.sourceField j X (n + 2)
    let row (j : ℕ) : SourcedJetRows Γ := fun n a z =>
      (∏ i, χ (a i) (infraredTorusImageEquiv Γ (z i, 0))) *
        planarSourcedPeriodization Γ (fun _ a i => (χ (a i)).compAddMonoidHom Γ.subtype) (K j) n a z
    let G := p.G
    let D := T.native
    let A := movingNativeChart O
    let u := PhysicalT2BulkHistory.state A T.compensated
    let J := p.frame.J
    let N : ℝ := p.T.scale
    let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT G p.frame
      O (S.P.cut p.i) rUV G.sites E
    let project j := ExteriorAlgebra.map (G.projection D j)
    let wave (l : JetLeg) (z : (ℤ × ℤ) ⧸ Γ) := finiteVolumeBBFSiteField Γ (G.flavorTwist D)
      (finiteVolumeBBFGridField Γ G.grid) l.1 l.2 z
    let aug Y j := grassmannScalarPart G.modes (physicalT3RegularMoment G A u Y j)
    let prep Y j := physicalT3NativeRegularPrepared G A u Y j
    let ordinary := sourceRGSourceFreeInput D T.shells T.prescription T.compensated
    let growth (j : ℕ) := (7 / 3 : ℝ) ^ j
    ∀ {Bvac : ℝ}, 0 ≤ Bvac →
    (s8Stopped_initialError_of_commonDisc_and_lengthMass S E).choose ≤ p.T.scale →
    (∀ Y : CoefficientRgFiniteSource E, ‖Y‖ ≤ 1 / (2 * ((E.card : ℝ) + 1) * C) →
      let vac := physicalTorusUVSiteLogOrder (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
        (S.P.cut p.i) rUV p.G.sites Y 0
      Summable (fun k => ‖vac k‖) ∧ (∑' k, ‖vac k‖) ≤ Bvac) →
    T.IsMatched → rgTorusShapeNorm p.T ≤ H → N₀ ≤ p.T.scale →
    ‖jetAdaptedMomentumInverse D‖ ≤ I →
    ∀ (selected : Fin 2 → Fin G.modes), PhysicalT3TerminalGeometry G A u selected J lo (2 * lo) →
    ∀ (baseMass coldMass bulkError rateBulk U : ℝ) (Rwick : NNReal)
      (Q Qplane : ℕ → FiniteVolumeJetChart Γ),
    0 ≤ U → 0 ≤ bulkError → rate ≤ rateBulk → s 0 ≤ sMax →
    0 ≤ coldMass → coldMass ≤ d₀ → L * baseMass ≤ 1 / 4 → bulkError ≤ bulkMax →
    Λ * U + ((Cp / cg) * factor) * s 0 ^ 2 * M ≤ 1 →
    (∀ j ≤ J, max ‖Q j‖ ‖Qplane j‖ ≤ baseMass + Aerr * coldMass) →
    ∀ (hV : ∀ j, (ordinary j).FiniteAt (κ+c) Cflow.ρ (s j)),
    let Qwide j := G.periodize D (add_nonneg hκ.le hc.le)
      (zero_lt_one.trans_le Cflow.rho_ge_one) j (ordinary j) (hV j)
    (∀ j < J,
      SourceRGShellBounds D j Kshell Cflow.c₁ cPlanar (T.shells j) ∧
      (∀ (l r : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing D (T.shells j)).value (l, z) (r, 0)‖ *
          jetKernelOneStepLineWeight Kshell (s j) z ≤ Cp * s j ^ (1 + (l.2.order + r.2.order))) ∧
      WitnessGridChartBalanced (Q j) ∧ project j (prep (UV 0) j) =
        project j (G.read D κ Cflow.ρ j (Q j)) ∧
      ‖Q j - Qplane j‖ ≤ bulkError * Real.exp (-rateBulk * Real.sqrt (N * s j)) ∧
      finiteVolumeJetChartDecode Γ κ Cflow.ρ (s j) (Qplane j) =
        finiteVolumeJetChartDecode Γ (κ+c) Cflow.ρ (s j) (Qwide j) ∧
      (ordinary j).normAt Cflow.κ Cflow.ρ (s j) ≤ ENNReal.ofReal U ∧
      |T.normalization.z (j+1)| ≤ 1 / 192 ∧
      SourceRGOrdinaryWickWordBudget (sourceRGPairing D T.shells j)
        (T.runningSourceInput j E) Cflow.ρ (s j) (T.prescription.normalization j) Rwick) →
    GrassmannEven (UV 0) ∧ GrassmannEven (UV X) ∧
    ∃ P chart : ℕ → SourcedJetChart Γ, ∀ j ≤ J,
      sourcedJetChartDecode Γ e 2 κ Cflow.ρ (s j) (P j) = row j ∧
      ‖P j‖ ≤ growth j * M ∧
      aug (UV 0) j ≠ 0 ∧ aug (UV X) j ≠ 0 ∧
      stoppedS8ChartSupport Γ e κ Cflow.ρ (s j) (chart j) ∧
      project j (prep (UV X) j - prep (UV 0) j) =
        project j (sourcedJetChartPolynomial Γ e κ Cflow.ρ (s j) (2 * G.modes) wave (chart j)) ∧
      L * max ‖Q j‖ ‖Qplane j‖ + L * s j ^ 2 * max ‖chart j‖ ‖P j‖ ≤ 1 ∧
      ‖chart j - P j‖ ≤ growth j *
        (max M ((2 * Λ * bulkError + Lp) * M) * Bprefix *
          Real.exp (-rate' * Real.sqrt (N * s j))) := by
  obtain ⟨κMax, cWind, Bw, BUV, σ, τ, hκMax, hcWind, hBw, hBUV,
    hσ, hτ, hLengthRate, hUV⟩ :=
    s8Stopped_comparisonUVRestart_of_explicitCaps_beforePacking hComparison hG
  refine ⟨κMax, hκMax, ?_⟩
  intro κ cap aGrowth hκ hκWind hcap ha hKcap hκcap runningRadius hRunningRadius R B hR hB
    Aerr hAerr Kpack cg Λ L
  obtain ⟨C, hC, hPack, hUV⟩ := hUV Kpack
  refine ⟨C, hC, hPack, ?_⟩
  obtain ⟨rad, budget, hrad, hBudget, hMarked, c, Lp, q, factor, hc, hcCap, hLp, hq, hFactor,
    ready, hReady, hPrefix⟩ :=
    s8Stopped_balancedPrefix_on_commonDisc_of_scaleCaps_and_sampledRows_uniformSupport S hW hL hP hShort hG
      hScaleCaps hMarkedRadius runningRadius hRunningRadius Cflow (hi := 2 * lo)
      hH hI hlo hκ hcPlanar ha hCp hsMax hcap hBulkMax hAerr hKcap hκcap hCost hDegree
      hR hB hBw.le hBUV.le hC
  obtain ⟨β₀, hUV⟩ := Filter.eventually_atTop.mp hUV
  refine ⟨rad, budget, hrad, hBudget, hMarked, c, Lp, min q cWind, factor, hc, hcCap, hLp,
    lt_min hq hcWind, hFactor, {β | β ∈ ready ∧ β₀ ≤ β}, hReady.and (eventually_ge_atTop β₀), ?_⟩
  intro rate rate' hRate' hRateLt hRate
  have hRateWind := hRate.trans (min_le_right ..)
  obtain ⟨Bprefix, hBprefix, d₀, hd₀, ε, hε, hPrefix⟩ :=
    hPrefix rate rate' hRate' hRateLt (hRate.trans (min_le_left ..))
  refine ⟨Bprefix, hBprefix, d₀, hd₀, ε, hε, ?_⟩
  intro E hE
  obtain ⟨N₀, hPrefix⟩ := hPrefix E hE
  refine ⟨N₀, ?_⟩
  intro M hM hMε
  obtain ⟨Lword, hLword, θ, r, hθ, hθ₁, hr, hRad, hPack, hWord, hPrefix⟩ := hPrefix M hM hMε
  refine ⟨Lword, hLword, θ, r, hθ, hθ₁, hr, hRad, hPack, hWord, ?_⟩
  intro β hβ hRange
  obtain ⟨Nuv, hAt⟩ := hUV β hβ.2 hRange
  refine ⟨Nuv, ?_⟩
  intro Nseed p hNuv hm critical T O s hRunning rUV hrUV X hX χ Γ e K row G D A u J N UV
    project wave aug prep ordinary growth Bvac hBvac hNstart hVac hMatch hShape hN₀ hInv selected hGeo
  obtain ⟨hs, hFactors, hWind, hLength⟩ := hAt p hNuv u selected hGeo rUV hrUV hκ.le hκWind E
  exact hPrefix hβ.1 p hm critical hRunning rUV (fun q => q.out)
    hBUV.le hBw.le le_rfl le_rfl hWind X hX hBvac Quotient.out_eq hNstart hσ.le hτ.le
    hRateWind (hRateWind.trans hLengthRate) hs hFactors hVac hLength hMatch hShape hN₀ hInv selected hGeo

end TiltedIsing.Impl.RG.Packet3
