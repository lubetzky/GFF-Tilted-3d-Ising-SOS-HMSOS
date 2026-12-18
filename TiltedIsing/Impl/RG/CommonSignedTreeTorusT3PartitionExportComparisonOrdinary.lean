-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonSmallness
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedSampledBulk
import TiltedIsing.Impl.RG.CriticalFlowNativeSampledLinearReserve
import TiltedIsing.Impl.RG.CoefficientRgCausalCurvatureMark

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51 Packet8NativeTrajectoryAt
open scoped FirstSourceGaussianBanach ENNReal

local instance comparisonOrdinaryOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Run the ordinary prepared prefix at the comparison initializer's UV
coordinate. Its terminal chart keeps the linear bound in the cold activity. -/
theorem s8Stopped_comparisonOrdinary_of_initializedSeed
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (C : JetFlowConstants) (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    {κ κWide I lo cPlanar cap M Buv rateUV B Etrim b : ℝ}
    (hκ : 0 < κ) (hκWide : κ ≤ κWide) (hWideRate : κWide ≤ C.κ)
    (hReserveRate : κ + cap ≤ C.κ)
    (hI : 1 ≤ I) (hlo : 0 < lo) (hPlanar : 0 < cPlanar) (hcap : 0 < cap)
    (hM : 0 ≤ M) (hBuv : 0 ≤ Buv) (hRateUV : 0 < rateUV) (hB : 0 < B) (hEtrim : 0 ≤ Etrim)
    (hb : 0 < b) (hbSmall : C.c₁ / C.cΓ * b ≤ 1)
    (hCost : lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar ≤ C.cΓ) :
    ∃ d₀ Aerr rate Cterm : ℝ, 0 < d₀ ∧ 0 ≤ Aerr ∧ 0 < rate ∧ 0 < Cterm ∧
    ∀ {β : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β),
    let d := coefficientRgMovingScale S.Cd S.cd β
    ∀ (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤ ENNReal.ofReal d)
      (critical : SourceCriticalCoordinates),
    let T := p.toNativeTrajectory hm critical
    let G := p.G
    let O := S.P.O p.i p.y
    let D := T.native
    let A := movingNativeChart O
    let V := T.compensated
    let u := PhysicalT2BulkHistory.state A V
    let input := PhysicalT2BulkHistory.input A V
    let bulk := sourceRGSourceFreeInput D T.shells T.prescription V
    let s := infraredScale D.shell
    let hρ := zero_lt_one.trans_le C.rho_ge_one
    T.IsMatched → d ≤ d₀ →
    ∀ {κFlow ρFlow r : ℝ} (flow : CoefficientRgSampledMatchedBulkFlowOutput D κFlow ρFlow),
    0 ≤ r → flow.dBeta ≤ d →
    T.history = flow.flow.history → T.normalization.Z = flow.referenceNormalization →
    flow.UniformBounds B r → ‖jetAdaptedMomentumInverse D‖ ≤ I →
    ((@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt C.κ C.ρ (s 0) ≤
      ENNReal.ofReal (Etrim * d)) →
    (∀ j, (input j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal (M * d)) →
    (∀ j, SourceRGShellBounds D j C.κ C.c₁ cPlanar (T.shells j)) →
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
    let err j := Aerr * d * Real.exp (-rate * Real.sqrt ((p.T.scale : ℝ) * s j))
    ∃ (hBulk : ∀ j, (bulk j).FiniteAt κ C.ρ (s j))
      (hWide : ∀ j, (bulk j).FiniteAt κWide C.ρ (s j))
      (Q : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice p.T)),
      (∀ j ≤ p.frame.J,
        let Qplane := G.periodize D hκ.le hρ j (bulk j) (hBulk j)
        let Qwide := G.periodize D (hκ.le.trans hκWide) hρ j (bulk j) (hWide j)
        WitnessGridChartBalanced (Q j) ∧
        proj j (physicalT3NativeRegularPrepared G A u UV j) = proj j (G.read D κ C.ρ j (Q j)) ∧
        ‖Q j - Qplane‖ ≤ err j ∧ max ‖Q j‖ ‖Qplane‖ ≤ b + Aerr * d ∧
        finiteVolumeJetChartDecode (torusFirstStepModePeriodLattice p.T) κ C.ρ (s j) Qplane =
          finiteVolumeJetChartDecode (torusFirstStepModePeriodLattice p.T) κWide C.ρ (s j) Qwide) ∧
      (∀ j, (bulk j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal b) ∧
      (∀ j < p.frame.J, Summable (fun k => ‖physicalT3NativeRegularVacuumOrder G A u UV j k‖)) ∧
      ‖Q p.frame.J‖ ≤ Cterm * d := by
  obtain ⟨d₁, Aerr, rate, hd₁, hAerr, hRate, hPrefix⟩ :=
    nativePrepared_stoppedBulkComparison_of_uvSeed_and_inputCaps C hC
      κ κWide S.H.val I lo (2 * lo) cPlanar cap M Buv rateUV B Etrim b hκ hκWide hWideRate
      hReserveRate S.H.property hI hlo hPlanar hcap hM hBuv hRateUV hB hEtrim hb hbSmall hCost
  obtain ⟨d₂, hd₂, Cbulk, hCbulk, hLinear⟩ := sampledInput_linearBound_of_coldMatch C hC hB hEtrim
  refine ⟨min d₁ d₂, Aerr, rate, Cbulk + Aerr, lt_min hd₁ hd₂, hAerr, hRate, by positivity, ?_⟩
  intro β Nseed p d hm critical T G O D A V u input bulk s hρ hMatched hd κFlow ρFlow r flow
    hr hFlowD hHist hZ hFlow hInv hTrim hNorm hShell selected hGeo hLarge E rUV UV proj
    hEven ⟨uv, hExp⟩ h₀ U₀ hBal hRead hSeed err
  have hdNonneg : 0 ≤ d := mul_nonneg S.Cd.property.le (Real.exp_pos _).le
  obtain ⟨hNarrow, hWide, Q, hQ, hBulkNorm, hVac⟩ :=
    hPrefix T hMatched flow hr hdNonneg (hd.trans (min_le_left ..)) hFlowD hHist hZ hFlow
      hInv hTrim hNorm hShell p.frame.J G UV hEven uv hExp selected hGeo p.shape hLarge h₀ U₀ hBal hRead hSeed
  have hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hBulk (j : ℕ) : (bulk j).FiniteAt κ C.ρ (s j) :=
    ((bulk j).normAt_le_of_spatialWeight_le (hs j).le hκWide).trans_lt (hWide j)
  have hGram : cPlanar ≤ C.cΓ := (le_max_left ..).trans hCost
  have hLinearJ := hLinear T flow hr hdNonneg (hd.trans (min_le_right ..)) hFlowD hHist hZ hFlow hTrim
    (fun j => (hShell j).gram_mono hGram) p.frame.J
  refine ⟨hBulk, hWide, Q, hQ, hBulkNorm, hVac, ?_⟩
  exact s8Stopped_comparisonChart_norm_le_of_periodizedError G D p.frame.J (bulk p.frame.J)
    hκ.le hρ hCbulk.le hAerr hdNonneg hRate.le (hBulk p.frame.J) (Q p.frame.J)
    (((bulk p.frame.J).normAt_le_of_spatialWeight_le (hs p.frame.J).le (hκWide.trans hWideRate)).trans hLinearJ)
    (hQ p.frame.J le_rfl).2.2.1

end TiltedIsing.Impl.RG.Packet3
