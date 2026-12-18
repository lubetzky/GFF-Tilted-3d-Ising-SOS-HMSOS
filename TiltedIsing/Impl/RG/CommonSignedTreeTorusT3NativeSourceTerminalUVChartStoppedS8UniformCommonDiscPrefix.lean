-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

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
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8UniformPrefix

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8CommonDiscRestart

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal NNReal Topology

local instance stoppedS8UniformCommonDiscPrefixOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- Run the balanced physical prefix on the disc that supplies the
running planar charts and their ultraviolet restart. The sampled ordinary
and Wick rows are consumed at the same narrow and wide rates. The
temperature event is independent of the source support. -/
theorem s8Stopped_balancedPrefix_on_commonDisc_of_scaleCaps_and_sampledRows_uniformSupport
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (hW : Nonempty W.weights)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    {a : ℝ} {pressure : {x : ℝ // 0 < x}}
    (hShort : S8SelectedShortCaps S a pressure.val) (hG : S8SelectedReceiverGuards S pressure)
    (hScaleCaps : S8SelectedSourcedPrefixScaleCaps S hL hP pressure)
    (hMarkedRadius : S8SelectedPositiveMarkedRadius S)
    (runningRadius : Finset CoefficientRgEdge → NNReal) (hRunningRadius : ∀ E, 0 < runningRadius E)
    (Cflow : JetFlowConstants)
    {H I lo hi κ cPlanar aGrowth Kshell Cp sMax cap bulkMax Aerr : ℝ}
    (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo) (hκ : 0 < κ)
    (hcPlanar : 0 < cPlanar) (ha : 0 < aGrowth) (hCp : 0 ≤ Cp)
    (hsMax : 0 < sMax) (hcap : 0 < cap)
    (hBulkMax : 0 ≤ bulkMax) (hAerr : 0 ≤ Aerr)
    (hKcap : κ + cap + aGrowth * Real.sqrt (Real.sqrt 2) ≤ Kshell)
    (hκcap : κ + cap ≤ Cflow.κ)
    (hCost : lastMode_physicalShellGramCost H I lo Cflow.c₁ cPlanar ≤ Cflow.cΓ)
    (hDegree : 50 * Real.sqrt (lastMode_physicalShellGramCost H I lo Cflow.c₁ cPlanar) ≤ Cflow.ρ)
    {R B BwMax BMax C : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hBwMax : 0 ≤ BwMax) (hBMax : 0 ≤ BMax)
    (hC : 0 < C) :
    let cg := lastMode_physicalShellGramCost H I lo Cflow.c₁ cPlanar
    let Λ := Cflow.c₁ / cg
    let L := max Λ ((Cp / cg) * Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha))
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
    ∀ {β : ℝ}, β ∈ ready → ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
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
    ∀ (rUV : ℝ) (o : (HexCoord ⧸ rgPeriodLattice p.T.basis) → HexCoord)
      {cWind Bw BUV : ℝ}, 0 ≤ BUV → 0 ≤ Bw → Bw ≤ BwMax → BUV ≤ BMax →
    physicalT3_uvSmoothAlternatingWindingAt (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
      (S.P.cut p.i) rUV o E κ Cflow.ρ O.shell.dStar.val cWind C Bw hκ.le (zero_lt_one.trans_le Cflow.rho_ge_one) O.shell.dStar.property →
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
    ∀ {Bvac σ τ : ℝ}, 0 ≤ Bvac →
    (∀ q, (o q : HexCoord ⧸ rgPeriodLattice p.T.basis) = q) →
    (s8Stopped_initialError_of_commonDisc_and_lengthMass S E).choose ≤ p.T.scale →
    0 ≤ σ → 0 ≤ τ →
    rate ≤ cWind →
    rate ≤ min (τ * Real.sqrt (1 / (48 * S.H.val))) (σ / (96 * S.H.val)) → O.shell.dStar.val ≤ 1 →
    (∀ i, physicalTorusUVJetFactor p.G p.frame O 0 i ≠ 0) →
    (∀ Y : CoefficientRgFiniteSource E, ‖Y‖ ≤ 1 / (2 * ((E.card : ℝ) + 1) * C) →
      let vac := physicalTorusUVSiteLogOrder (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
        (S.P.cut p.i) rUV p.G.sites Y 0
      Summable (fun k => ‖vac k‖) ∧ (∑' k, ‖vac k‖) ≤ Bvac) →
    (∀ m (e : Fin (m+1) → E), physicalFieldBarePlanarSmoothLengthBound
      (F.D.slice β) β p.ξ.val (S.P.cut p.i).cutoff.weights p.G p.frame O (Subtype.val ∘ e)
      κ Cflow.ρ O.shell.dStar.val σ τ (zero_lt_one.trans_le Cflow.rho_ge_one)
      O.shell.dStar.property (BUV * C^(m+1))) →
    T.IsMatched → rgTorusShapeNorm p.T ≤ H → N₀ ≤ p.T.scale →
    ‖jetAdaptedMomentumInverse D‖ ≤ I →
    ∀ (selected : Fin 2 → Fin G.modes), PhysicalT3TerminalGeometry G A u selected J lo hi →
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
        (max M ((2 * Λ * bulkError + Lp) * M) * Bprefix * Real.exp (-rate' * Real.sqrt (N * s j))) := by
  intro cg Λ L
  obtain ⟨rad, budget, hrad, hBudget, hMarked⟩ := hMarkedRadius
  obtain ⟨c, Lp, q, factor, hc, hcCap, hLp, hq, hFactor, hPrefix⟩ :=
    s8Stopped_balancedPrefix_of_restart_and_sampledCaps_uniformSupport Cflow H I lo hi κ cPlanar
      aGrowth Kshell Cp sMax cap bulkMax Aerr hH hI hlo hκ hcPlanar ha hCp hsMax hcap
      hBulkMax hAerr hKcap hCost hDegree
  have hWide : κ + c ≤ Cflow.κ := (add_le_add_right hcCap κ).trans hκcap
  have hρ : 0 < Cflow.ρ := zero_lt_one.trans_le Cflow.rho_ge_one
  obtain ⟨Lword, hLword, ready, hReady, hRestart⟩ :=
    s8Stopped_commonDiscChartsAndRestart_of_scaleCaps_and_runningBudget S hW hL hP
      hShort hG hScaleCaps.chartScale hScaleCaps.bareScale hScaleCaps.productionScale
      hrad hBudget hMarked runningRadius hRunningRadius
      hκ.le (le_add_of_nonneg_right hc.le) hWide hρ hR hB hBwMax hBMax hC
  refine ⟨rad, budget, hrad, hBudget, hMarked, c, Lp, q, factor, hc, hcCap, hLp, hq, hFactor,
    ready, hReady, ?_⟩
  intro rate rate' hRate' hRateLt hRateQ
  obtain ⟨Bprefix, hBprefix, d₀, hd₀, ε, hε, hPrefix⟩ := hPrefix rate rate' hRate' hRateLt hRateQ
  refine ⟨Bprefix, hBprefix, d₀, hd₀, ε, hε, ?_⟩
  intro E hE
  obtain ⟨N₀, hPrefix⟩ := hPrefix E hE
  refine ⟨N₀, ?_⟩
  intro M hM hMsmall
  obtain ⟨θ, r, hθ, hθ₁, hr, hRad, hUV, hWord, hStart⟩ := hRestart hM E
  refine ⟨Lword, hLword, θ, r, hθ, hθ₁, hr, hRad, hUV, hWord, ?_⟩
  intro β hReadyAt Nseed p hm critical T O s hRunning rUV o cWind Bw BUV hBUV hBw hBwMax' hBUVMax hWind
    X hX χ Γ e K row G D A u J N UV project wave aug prep ordinary growth Bvac σ τ hBvac ho hN
    hσ hτ hRateWind hTail hScale hFactors hVac hLength hMatched hShape hSize hInv selected hGeo
    baseMass coldMass bulkError rateBulk U Rwick Q Qplane hU hBulkErr hRateBulk hScaleMax
    hCold hColdMax hBase hBulkMax' hReserve hMass hV Qwide hRows
  obtain ⟨hPinned, P, Pwide, hCharts, hEven₀, hEvenX, hAug₀, hAugX, hSupport, hRead, hError⟩ :=
    hStart hReadyAt p hm critical hRunning rUV o hBUV hBw hBwMax' hBUVMax hWind X hX hBvac ho hN
      hσ hτ (hRate'.le.trans hRateLt.le) hRateWind hTail hScale hFactors hVac hLength
  let seed := P 0 + ((physicalT3_uvSmoothAlternatingRestartCharts (F.D.slice β) β p.ξ.val p.hT
    G p.frame O (S.P.cut p.i) rUV o X κ Cflow.ρ hκ.le hρ).1 - p.stoppedZeroImageChart X κ Cflow.ρ hκ.le hρ)
  obtain ⟨chart, _, hChart⟩ := hPrefix p hm critical rUV hMatched hShape hSize hInv selected hGeo
    baseMass coldMass bulkError M M rateBulk U X Rwick Q Qplane P Pwide seed hWide hU hBulkErr
    hM.le hMsmall hMsmall hRateBulk hScaleMax hCold hColdMax hBase hBulkMax' hReserve hV
    hEven₀ hEvenX hAug₀ hAugX hSupport hRead hError (fun j => (hCharts j).2.2) hMass
    (fun j _ => ⟨(hCharts j).1, (hCharts j).2.1⟩) (fun j hj => by
      obtain ⟨hShell, hPoint, hBal, hOrd, hErr, hWideDecode, hNorm, hz, hWick⟩ := hRows j hj
      exact ⟨hShell, hPoint, hBal, hOrd, hErr, hWideDecode, hNorm, hPinned j, hz, hWick⟩)
  refine ⟨hEven₀, hEvenX, P, chart, ?_⟩
  intro j hj
  obtain ⟨⟨ha₀, haX, hGood, hRead⟩, hBound, hErr⟩ := hChart j hj
  rw [← stoppedSourceSites_eq_planarSiteClasses p.T E] at hGood hRead
  exact ⟨(hCharts j).1, (hCharts j).2.2, ha₀, haX, hGood, hRead, hBound, hErr⟩

end TiltedIsing.Impl.RG.Packet3

end
