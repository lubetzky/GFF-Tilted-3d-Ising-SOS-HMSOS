-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonRunningDiagonal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonOrdinary

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51 Packet8NativeTrajectoryAt
open scoped ENNReal NNReal Topology

local instance comparisonInitializedDiagonalOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Choose the ordinary, running and diagonal constants before the support.
The ordinary continuation starts on the supplied initializer chart, and the
diagonal continuation uses the same selected modes and inverse cutoff. -/
theorem s8Stopped_initializedOrdinaryAndDiagonal_of_selectedCommonShell
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {a : ℝ} {pressure : {x : ℝ // 0 < x}}
    (hShort : S8SelectedShortCaps S a pressure.val) (hG : S8SelectedReceiverGuards S pressure)
    (hMarked : S8SelectedPositiveMarkedRadius S) (C : JetFlowConstants)
    (hκS : C.κ ≤ S.κ.val) (hρS : C.ρ ≤ S.ρ)
    {K I lo Cp cPlanar L : ℝ} (hH : 1 ≤ S.H.val) (hI : 1 ≤ I)
    (hInvCap : 16 * S.support.val ≤ I) (hlo : 0 < lo) (hCp : 0 < Cp)
    (hK : C.κ ≤ K) (hL : 0 ≤ L)
    (hCost : lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar ≤ C.cΓ)
    (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    {κ cap MOrd Buv rateUV B Etrim : ℝ}
    (hκ : 0 < κ) (hCap : 0 < cap) (hReserve : κ + cap ≤ C.κ)
    (hPlanar : 0 < cPlanar) (hMOrd : 0 ≤ MOrd) (hBuv : 0 ≤ Buv) (hRateUV : 0 < rateUV)
    (hB : 0 < B) (hEtrim : 0 ≤ Etrim) :
    ∃ b BRun R Mwind cDiag Aerr rateOrd Mterm : ℝ,
      ∃ (radius rDiag : Finset CoefficientRgEdge → NNReal) (rResponse : Finset CoefficientRgEdge → ℝ),
      0 < b ∧ 0 < BRun ∧ 0 < R ∧ 0 ≤ Mwind ∧ 0 < cDiag ∧ L * b ≤ 1 / 8 ∧
      C.c₁ / C.cΓ * b ≤ 1 / 4 ∧ (∀ E, 0 < rDiag E ∧ rDiag E ≤ radius E) ∧
      (∀ E, 0 < radius E) ∧ (∀ E, 0 < rResponse E) ∧
      0 ≤ Aerr ∧ 0 < rateOrd ∧ 0 < Mterm ∧
    ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
          ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (critical : SourceCriticalCoordinates),
    let T := p.toNativeTrajectory hm critical
    let d := coefficientRgMovingScale S.Cd S.cd β
    let O := S.P.O p.i p.y
    let A := movingNativeChart O
    let V := T.compensated
    let G := p.G
    let D := T.native
    let u := PhysicalT2BulkHistory.state A V
    let input := PhysicalT2BulkHistory.input A V
    let bulk := sourceRGSourceFreeInput D T.shells T.prescription V
    let s := infraredScale D.shell
    let hρ := zero_lt_one.trans_le C.rho_ge_one
    T.IsMatched → (∀ j, |T.normalization.z j| ≤ 1 / 192) →
    (∀ j, SourceRGShellBounds T.native j K C.c₁ cPlanar (T.shells j)) →
    (∀ j (l m : JetLeg) (z : ℤ × ℤ),
      ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight K (s j) z ≤ Cp * (s j) ^ (1 + (l.2.order + m.2.order))) →
    (∀ j, (bulk j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal b) →
    ‖A.A.symm.toContinuousLinearMap‖ ≤ I ∧ ‖jetAdaptedMomentumInverse T.native‖ ≤ I ∧
    (∀ {κFlow ρFlow r : ℝ} (flow : CoefficientRgSampledMatchedBulkFlowOutput D κFlow ρFlow),
      0 ≤ r → flow.dBeta ≤ d →
      T.history = flow.flow.history → T.normalization.Z = flow.referenceNormalization →
      flow.UniformBounds B r →
      ((@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt C.κ C.ρ (s 0) ≤
        ENNReal.ofReal (Etrim * d)) →
      (∀ j, (input j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal (MOrd * d)) →
      ∀ (selected : Fin 2 → Fin G.modes), PhysicalT3TerminalGeometry G A u selected p.frame.J lo (2 * lo) →
      S.H.val ^ 2 / 4 ≤ (p.T.scale : ℝ) →
      ∀ (E : Finset CoefficientRgEdge) (rUV : ℝ),
      let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT G p.frame O
        (S.P.cut p.i) rUV G.sites E 0
      let proj j := ExteriorAlgebra.map (G.projection D j)
      GrassmannEven UV → (∃ uv, grassmannScalarPart G.modes UV = Complex.exp uv) →
      ∀ (h₀ : (input 0).FiniteAt κ C.ρ (s 0)) (U₀ : FiniteVolumeJetChart (torusFirstStepModePeriodLattice p.T)),
      WitnessGridChartBalanced U₀ →
      proj 0 (physicalT3NativeRegularPrepared G A u UV 0) = proj 0 (G.read D κ C.ρ 0 U₀) →
      ‖U₀ - G.periodize D hκ.le hρ 0 (input 0) h₀‖ ≤ Buv * d * Real.exp (-rateUV * Real.sqrt ((p.T.scale : ℝ) * s 0)) →
      let err j := Aerr * d * Real.exp (-rateOrd * Real.sqrt ((p.T.scale : ℝ) * s j))
      ∃ (hBulk : ∀ j, (bulk j).FiniteAt κ C.ρ (s j))
        (hWide : ∀ j, (bulk j).FiniteAt C.κ C.ρ (s j))
        (Q : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice p.T)),
        (∀ j ≤ p.frame.J,
          let Qplane := G.periodize D hκ.le hρ j (bulk j) (hBulk j)
          let Qwide := G.periodize D C.κ_pos.le hρ j (bulk j) (hWide j)
          WitnessGridChartBalanced (Q j) ∧
          proj j (physicalT3NativeRegularPrepared G A u UV j) = proj j (G.read D κ C.ρ j (Q j)) ∧
          ‖Q j - Qplane‖ ≤ err j ∧ max ‖Q j‖ ‖Qplane‖ ≤ b + Aerr * d ∧
          finiteVolumeJetChartDecode (torusFirstStepModePeriodLattice p.T) κ C.ρ (s j) Qplane =
            finiteVolumeJetChartDecode (torusFirstStepModePeriodLattice p.T) C.κ C.ρ (s j) Qwide) ∧
        (∀ j, (bulk j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal b) ∧
        (∀ j < p.frame.J, Summable (fun k => ‖physicalT3NativeRegularVacuumOrder G A u UV j k‖)) ∧
        ‖Q p.frame.J‖ ≤ Mterm * d) ∧
    (∀ j, (∀ E n α x, ∃ q, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun Y => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        T.sourceField (F := E) j Y n α x) q 0 (radius E)) ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow j C.κ C.ρ e) ∧
        (∑' z, T.runningSourceWordRow j C.κ C.ρ e z) * R ^ m ≤ (7 / 6 : ℝ) ^ j * BRun) ∧
    (∀ j E (r : NNReal), SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
      (T.runningSourceInput j E) C.ρ (s j) (T.prescription.normalization j) r) ∧
    ∀ E : Finset CoefficientRgEdge, ∃ Φ : CoefficientRgFiniteSourceFunctional E,
      Φ.ultraviolet = T.uvSource ∧ Φ.scaleTerm = T.shellSource ∧ Φ.limit = T.sourceLimit ∧
      Φ.smallerRadius = rResponse E ∧ Φ.tailConstant = 2 * (1 - coefficientRgSourceRatio)⁻¹ ∧
      (∀ X : CoefficientRgFiniteSource E, ‖X‖ < 2 * rResponse E →
        AnalyticAt ℂ (T.uvSource (E := E)) X ∧ ‖T.uvSource X‖ ≤ 2 ∧
          ∀ j, AnalyticAt ℂ (T.shellSource (E := E) j) X) ∧
      (∀ (selected : Fin 2 → Fin p.G.modes),
        PhysicalT3TerminalGeometry p.G A (PhysicalT2BulkHistory.state A T.compensated)
          selected p.frame.J lo (2 * lo) →
        nativeWindingThreshold S.H.val E ≤ p.T.scale →
        ∀ j < p.frame.J, ∀ X : CoefficientRgFiniteSource E, ‖X‖ < rDiag E →
          ‖T.twoSlotDiag p.G j X - T.shellSource j X‖ ≤
            Mwind * dyadicSourceTerm (1 / 2) cDiag ((p.T.scale : ℝ) * A.shell.dStar.val) j) := by
  obtain ⟨b, BRun, R, Mwind, cDiag, radius, rDiag, rResponse, hb, hBRun, hR, hMwind,
    hcDiag, hLine, hQuarter, hrDiag, hRadius, hResponse, hRunning⟩ :=
    s8Stopped_runningAndDiagonalRows_of_selectedCommonShell hShort hG hMarked C hκS hρS
      hH hI hInvCap hlo hCp hK hL hCost
  have hκWide : κ ≤ C.κ := (le_add_of_nonneg_right hCap.le).trans hReserve
  obtain ⟨d₀, Aerr, rateOrd, Mterm, hd₀, hAerr, hRate, hMterm, hOrd⟩ :=
    s8Stopped_comparisonOrdinary_of_initializedSeed S C hC hκ hκWide le_rfl hReserve
      hI hlo hPlanar hCap hMOrd hBuv hRateUV hB hEtrim hb
      (hQuarter.trans (by norm_num)) hCost
  refine ⟨b, BRun, R, Mwind, cDiag, Aerr, rateOrd, Mterm, radius, rDiag, rResponse,
    hb, hBRun, hR, hMwind, hcDiag, hLine, hQuarter, hrDiag, hRadius, hResponse,
    hAerr, hRate, hMterm, ?_⟩
  have hCold := (firstBulkRate_tendsto_zero S.Cd S.cd S.cd.property).eventually_le_const hd₀
  filter_upwards [hCold, hRunning] with β hCold hRunning
  intro Nseed p hm critical T d O A V G D u input bulk s hρ hMatch hZ hShell hPoint hNorm
  obtain ⟨hInvA, hInvD, hRun, hWick, hResponse⟩ :=
    hRunning p hm critical hMatch hZ hShell hPoint hNorm
  refine ⟨hInvA, hInvD, ?_, hRun, hWick, hResponse⟩
  intro κFlow ρFlow r flow hr hFlowD hHist hFlowZ hFlow hTrim hInput selected hGeo hLarge
    E rUV UV proj hEven hExp h₀ U₀ hBal hRead hSeed
  exact hOrd p hm critical hMatch hCold flow hr hFlowD hHist hFlowZ hFlow hInvD hTrim hInput
    (fun j => lastMode_sourceShellBounds_weakenWeight C.κ_pos.le hK (hShell j))
    selected hGeo hLarge E rUV hEven hExp h₀ U₀ hBal hRead hSeed

end TiltedIsing.Impl.RG.Packet3
