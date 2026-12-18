-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonInitializedDiagonal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonJoinedRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonFramePrices
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonPreparedRadii
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonSeedExponent
import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51 Packet8NativeTrajectoryAt
open scoped ENNReal NNReal Topology FirstSourceGaussianBanach

local instance comparisonUniformRowsFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Prepare the comparison at a single inverse cutoff and with one cold event
for all source supports. The support floor includes the UV restart, sourced
prefix and running diagonal thresholds. The response keeps its chosen
radius without requiring an initialized ordinary chart. -/
theorem s8Stopped_uniformInitializedRows_of_selectedCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (hW : Nonempty W.weights) (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    {a : ℝ} {pressure : {x : ℝ // 0 < x}}
    (hShort : S8SelectedShortCaps S a pressure.val) (hG : S8SelectedReceiverGuards S pressure)
    (hScaleCaps : S8SelectedSourcedPrefixScaleCaps S hL hP pressure)
    (hMarked : S8SelectedPositiveMarkedRadius S) (C : JetFlowConstants)
    (hκS : C.κ ≤ S.κ.val) (hρS : C.ρ ≤ S.ρ)
    {K I lo Cp cPlanar MOrd Buv rateUV BFlow Etrim : ℝ}
    (hH : 1 ≤ S.H.val) (hI : 1 ≤ I) (hInvCap : 16 * S.support.val ≤ I)
    (hlo : 0 < lo) (hCp : 0 < Cp) (hK : C.κ ≤ K) (hPlanar : 0 < cPlanar)
    (hCost : lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar ≤ C.cΓ)
    (hDegree : 50 * Real.sqrt (lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar) ≤ C.ρ)
    (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hMOrd : 0 ≤ MOrd) (hBuv : 0 ≤ Buv) (hRateUV : 0 < rateUV) (hBFlow : 0 < BFlow)
    (hEtrim : 0 ≤ Etrim)
    (hPreflight : S8SelectedStoppedPreflightLegacy S hL hP lo hlo)
    {extBound : ℝ} {hExt : 0 < extBound}
    {hFree : ∀ i : W.weights, pressure.val ≤ freeDimerPressure i.val}
    (hComparison : S8SelectedExplicitComparisonCaps S hL hP pressure hlo
      hExt (zero_lt_one.trans_le C.rho_ge_one) hFree) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ hκS' : κ ≤ S.κ.val,
    ∃ aGrowth : ℝ, ∃ ha : 0 < aGrowth,
    ∃ b M Berr Mwind cMax Mterm Cpack : ℝ,
    ∃ rReg rChart rResponse KReg : Finset CoefficientRgEdge → ℝ,
    let cg := lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar
    let L := max (C.c₁ / cg) ((Cp / cg) * Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha))
    let cost := 4 * (Berr + L * (2 * M + Berr)) + Mwind
    κ + aGrowth * Real.sqrt (Real.sqrt 2) ≤ K ∧
    (s8Stopped_sampledInitializer_on_comparisonFrame_withVacuumExponent
      S hL hP hlo hPreflight C hκ.le hκS' hρS).choose ≤ Cpack ∧
    0 < b ∧ 0 < M ∧ 0 ≤ Berr ∧ 0 ≤ Mwind ∧ 0 < cMax ∧ 0 < Mterm ∧
    2 * (M + Berr) < Real.pi ∧
    (∀ E, 0 < rReg E ∧ rReg E < rChart E ∧ 0 < rResponse E ∧
      0 < KReg E ∧ 2 * Real.exp 1 * max cost 1 / rChart E ≤ KReg E) ∧
    ∀ᶠ β : ℝ in atTop,
    (∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (critical : SourceCriticalCoordinates),
    let T := p.toNativeTrajectory hm critical
    let δ := coefficientRgMovingScale S.Cd S.cd β
    T.IsMatched → (∀ j, |T.normalization.z j| ≤ 1 / 192) →
    (∀ j, SourceRGShellBounds T.native j K C.c₁ cPlanar (T.shells j)) →
    (∀ j (l m : JetLeg) (z : ℤ × ℤ),
      ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight K (infraredScale T.native.shell j) z ≤
          Cp * (infraredScale T.native.shell j) ^ (1 + (l.2.order + m.2.order))) →
    (∀ j, (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt
      C.κ C.ρ (infraredScale T.native.shell j) ≤ ENNReal.ofReal (MOrd * δ)) →
    ∀ E : Finset CoefficientRgEdge, ∃ Φ : CoefficientRgFiniteSourceFunctional E,
      Φ.ultraviolet = T.uvSource ∧ Φ.scaleTerm = T.shellSource ∧ Φ.limit = T.sourceLimit ∧
      Φ.smallerRadius = rResponse E ∧ Φ.tailConstant = 2 * (1 - coefficientRgSourceRatio)⁻¹) ∧
    ∀ _hβ : β ∈ (F.D.slice β).betaRange,
    ∃ size : Finset CoefficientRgEdge → ℕ,
    ∀ (E : Finset CoefficientRgEdge), E.Nonempty →
    ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β), size E ≤ p.T.scale →
    ∀ (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (critical : SourceCriticalCoordinates) (B : CoefficientRgFiniteSourceFunctional E)
      (rUV : ℝ), rUV ≠ 0 →
    let T := p.toNativeTrajectory hm critical
    let A := movingNativeChart (S.P.O p.i p.y)
    let u := PhysicalT2BulkHistory.state A T.compensated
    let Γ := torusFirstStepModePeriodLattice p.T
    let s := infraredScale T.native.shell
    let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT p.G p.frame
      (S.P.O p.i p.y) (S.P.cut p.i) rUV p.G.sites E
    let project j := ExteriorAlgebra.map (p.G.projection T.native j)
    let wave (l : JetLeg) z := finiteVolumeBBFSiteField Γ (p.G.flavorTwist T.native)
      (finiteVolumeBBFGridField Γ p.G.grid) l.1 l.2 z
    let aug X j := grassmannScalarPart p.G.modes (physicalT3RegularMoment p.G A u (UV X) j)
    let prep X j := physicalT3NativeRegularPrepared p.G A u (UV X) j
    let χ := canonicalLegCharacter (p.G.flavorTwist T.native)
    let J := p.frame.J
    let δ := coefficientRgMovingScale S.Cd S.cd β
    let wind := (p.T.scale : ℝ) * A.shell.dStar.val
    let native := T.native
    let ordinary := sourceRGSourceFreeInput native T.shells T.prescription T.compensated
    let input := PhysicalT2BulkHistory.input A T.compensated
    let q (hV : ∀ j, (ordinary j).FiniteAt κ C.ρ (s j)) j :=
      p.G.periodize native hκ.le (zero_lt_one.trans_le C.rho_ge_one) j (ordinary j) (hV j)
    T.IsMatched → (∀ j, |T.normalization.z j| ≤ 1 / 192) →
    (∀ j, SourceRGShellBounds native j K C.c₁ cPlanar (T.shells j)) →
    (∀ j (l m : JetLeg) (z : ℤ × ℤ),
      ‖(sourceRGShellPairing native (T.shells j)).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight K (s j) z ≤ Cp * (s j) ^ (1 + (l.2.order + m.2.order))) →
    (∀ j, (ordinary j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal (MOrd * δ)) →
    (∀ j, (input j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal (MOrd * δ)) →
    ∀ {κFlow ρFlow r : ℝ} (flow : CoefficientRgSampledMatchedBulkFlowOutput native κFlow ρFlow),
      0 ≤ r → flow.dBeta ≤ δ → T.history = flow.flow.history →
      T.normalization.Z = flow.referenceNormalization → flow.UniformBounds BFlow r →
      ((@JetKernel.trim (jetF54SamplingKernel native) _ T.compensated native.shell 0).normAt
        C.κ C.ρ (s 0) ≤ ENNReal.ofReal (Etrim * δ)) →
    ∀ (selected : Fin 2 → Fin p.G.modes), PhysicalT3TerminalGeometry p.G A u selected J lo (2 * lo) →
    GrassmannEven (UV 0) → (∃ uv, grassmannScalarPart p.G.modes (UV 0) = Complex.exp uv) →
    ∀ (h₀ : (input 0).FiniteAt κ C.ρ (s 0))
      (U₀ : FiniteVolumeJetChart Γ),
    WitnessGridChartBalanced U₀ → project 0 (prep 0 0) = project 0 (p.G.read native κ C.ρ 0 U₀) →
    ‖U₀ - p.G.periodize native hκ.le (zero_lt_one.trans_le C.rho_ge_one) 0 (input 0) h₀‖ ≤
      Buv * δ * Real.exp (-rateUV * Real.sqrt ((p.T.scale : ℝ) * s 0)) →
    (∃ Bvac ≥ 0, ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ 1 / (2 * ((E.card : ℝ) + 1) * Cpack) →
      let vac := physicalTorusUVSiteLogOrder (F.D.slice β) β p.ξ.val p.hT p.G p.frame
        (S.P.O p.i p.y) (S.P.cut p.i) rUV p.G.sites X 0
      Summable (fun k => ‖vac k‖) ∧ (∑' k, ‖vac k‖) ≤ Bvac) →
    B.ultraviolet = T.uvSource → B.scaleTerm = T.shellSource →
    ∀ c : ℝ, c ≤ cMax →
    ‖A.A.symm.toContinuousLinearMap‖ ≤ I ∧ ‖jetAdaptedMomentumInverse native‖ ≤ I ∧
    ∃ (hV : ∀ j, (ordinary j).FiniteAt κ C.ρ (s j)) (Q : ℕ → FiniteVolumeJetChart Γ),
      let Qplane := q hV
      s 0 ≤ 1 ∧ (L * (2 * b) + L * s 0 ^ 2 * (M + Berr) ≤ 1 / 2) ∧
      (∀ j < J, max ‖Q j‖ ‖Qplane j‖ ≤ (2 * b) ∧
        ‖Q j - Qplane j‖ ≤ 1 * Real.exp (-c * Real.sqrt ((p.T.scale : ℝ) * s j))) ∧
      (∀ j ≤ J, WitnessGridChartBalanced (Q j) ∧ project j (prep 0 j) =
        project j (p.G.read native κ C.ρ j (Q j))) ∧
      (∀ X, ‖X‖ ≤ (rChart E) → GrassmannEven (UV X) ∧
        ∃ P chart : ℕ → SourcedJetChart Γ, ∀ j ≤ J,
          sourcedJetChartDecode Γ (stoppedSourceSites p.T E) 2 κ C.ρ (s j) (P j) =
            (fun n f x => (∏ i, χ (f i) (infraredTorusImageEquiv Γ (x i, 0))) *
              planarSourcedPeriodization Γ (fun _ b i => (χ (b i)).compAddMonoidHom Γ.subtype)
                (fun n => sourceRGSourceFieldDifference native T.shells T.prescription T.compensated
                  T.sourceField j X (n + 2)) n f x) ∧
          L * max ‖Q j‖ ‖Qplane j‖ + L * s j ^ 2 * max ‖chart j‖ ‖P j‖ ≤ 1 ∧
          ‖P j‖ ≤ (7 / 3 : ℝ) ^ j * M ∧ aug X j ≠ 0 ∧
          stoppedS8ChartSupport Γ (stoppedSourceSites p.T E) κ C.ρ (s j) (chart j) ∧
          project j (prep X j - prep 0 j) =
            project j (sourcedJetChartPolynomial Γ (stoppedSourceSites p.T E) κ C.ρ (s j)
              (2 * p.G.modes) wave (chart j)) ∧
          ‖chart j - P j‖ ≤ (7 / 3 : ℝ) ^ j *
            (Berr * Real.exp (-c * Real.sqrt ((p.T.scale : ℝ) * s j)))) ∧
      ‖Q J‖ ≤ Mterm * δ ∧
      B.ultraviolet = T.uvSource ∧
      (∀ X : CoefficientRgFiniteSource E, ‖X‖ < 2 * (rResponse E) →
        AnalyticAt ℂ (T.uvSource (E := E)) X ∧
        ‖T.uvSource X‖ ≤ 2) ∧
      B.scaleTerm = T.shellSource ∧
      (∀ X : CoefficientRgFiniteSource E, ‖X‖ < (rChart E) → AnalyticAt ℂ UV X ∧
        ∀ j < J, AnalyticAt ℂ (T.shellSource j) X) ∧
      (∀ j < J, ∀ X : CoefficientRgFiniteSource E, ‖X‖ < (rChart E) →
        ‖T.twoSlotDiag p.G j X - T.shellSource j X‖ ≤
          Mwind * dyadicSourceTerm (1 / 2) c wind j) := by
  classical
  obtain ⟨κMax, hκMax, hPrepare⟩ :=
    s8Stopped_balancedPrefix_on_comparisonDisc_of_selectedCaps_beforeWorkingRate S hW hL hP
      hShort hG hScaleCaps hMarked C hH hI hlo hPlanar hCp.le
      (sMax := 1) (bulkMax := 1) (by norm_num) (by norm_num) hCost hDegree hComparison
  let κ := min (κMax / 2) (C.κ / 8)
  let cap := C.κ / 8
  let aGrowth := C.κ / (8 * Real.sqrt (Real.sqrt 2))
  have hκ : 0 < κ := lt_min (half_pos hκMax) (by positivity [C.κ_pos])
  have hCap : 0 < cap := by dsimp only [cap]; positivity [C.κ_pos]
  have ha : 0 < aGrowth := by dsimp only [aGrowth]; positivity [C.κ_pos]
  have hκMax' : κ ≤ κMax := (min_le_left ..).trans (half_le_self hκMax.le)
  have hκcap : κ ≤ cap := min_le_right ..
  have hReserve : κ + cap ≤ C.κ := by
    dsimp only [cap] at hκcap ⊢
    linarith only [hκcap, C.κ_pos]
  have hGrowth : aGrowth * Real.sqrt (Real.sqrt 2) = cap := by
    dsimp only [aGrowth, cap]
    field_simp
  have hKcap : κ + cap + aGrowth * Real.sqrt (Real.sqrt 2) ≤ K := by
    rw [hGrowth]
    have h : κ + cap + cap ≤ C.κ := by
      dsimp only [cap] at hκcap ⊢
      linarith only [hκcap, C.κ_pos]
    exact h.trans hK
  have hκS' : κ ≤ S.κ.val := ((le_add_of_nonneg_right hCap.le).trans hReserve).trans hκS
  let cg := lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar
  let Λ := C.c₁ / cg
  let L := max Λ ((Cp / cg) * Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha))
  have hcg : 0 < cg := hPlanar.trans_le (le_max_left ..)
  have hΛ : 0 ≤ Λ := div_nonneg C.c₁_pos.le hcg.le
  have hΛL : Λ ≤ L := le_max_left ..
  have hLline : 0 ≤ L := hΛ.trans hΛL
  obtain ⟨b, BRun, R, Mwind, cDiag, Aerr, rateOrd, Mterm, radius, rDiag, rResponse,
    hb, hBRun, hR, hMwind, hcDiag, hLine, _, hrDiag, hRadius, hResponse, hAerr, hRateOrd,
    hMterm, hInitDiag⟩ := s8Stopped_initializedOrdinaryAndDiagonal_of_selectedCommonShell
      hShort hG hMarked C hκS hρS hH hI hInvCap hlo hCp hK hLline hCost hC hκ hCap
      hReserve hPlanar hMOrd hBuv hRateUV hBFlow hEtrim
  let Kpack := (s8Stopped_sampledInitializer_on_comparisonFrame_withVacuumExponent
    S hL hP hlo hPreflight C hκ.le hκS' hρS).choose
  obtain ⟨Cpack, hCpack, hPacking, _, _, _, _, _, cPrefix, Lp, q, factor, hcPrefix,
    hcCap, hLp, hq, hFactor, ready, hReady, hSource⟩ :=
    hPrepare κ cap aGrowth hκ hκMax' hCap ha hKcap hReserve radius hRadius
      R BRun hR hBRun.le Aerr hAerr Kpack
  let rate := min rateOrd q
  let rateSource := rate / 2
  have hRate : 0 < rate := lt_min hRateOrd hq
  have hRateSource : 0 < rateSource := half_pos hRate
  obtain ⟨Bprefix, hBprefix, d₀, hd₀, ε, hε, hSource⟩ :=
    hSource rate rateSource hRateSource (half_lt_self hRate) (min_le_right ..)
  obtain ⟨M, Berr, hM, hMε, hError, hBerr, hArea, hBudget, hCold⟩ :=
    s8Stopped_comparisonFramePrices_of_prefixConstants S (sMax := 1)
      (Aord := MOrd) (Aerr := Aerr) (Lp := Lp) hΛ hΛL hCp.le hcg hFactor.le hb hLine
      (bulkError := 1) (by norm_num) hd₀ hε hBprefix
  choose N₀ hSource using hSource
  have hDisc E (hE : E.Nonempty) := hSource E hE M hM hMε
  choose Lword hLword θ rPrefix hθ hθ₁ hrPrefix hRad hPack hWord hSource using hDisc
  let rPrepared (E : Finset CoefficientRgEdge) : ℝ :=
    if hE : E.Nonempty then rPrefix E hE else rDiag E
  have hPrepared E : 0 < rPrepared E := by
    by_cases hE : E.Nonempty
    · simpa only [rPrepared, dite_eq_left hE] using hrPrefix E hE
    · simpa only [rPrepared, dite_eq_right hE, NNReal.coe_pos] using (hrDiag E).1
  let cost := 4 * (Berr + L * (2 * M + Berr)) + Mwind
  obtain ⟨rReg, rChart, KReg, hRadii⟩ := s8Stopped_comparisonPreparedRadii_of_prefix_and_diagonal
    rPrepared (fun E => (rDiag E : ℝ)) rResponse (fun _ => cost) hPrepared
    (fun E => by exact_mod_cast (hrDiag E).1) hResponse
  let cMax := min rateSource cDiag
  refine ⟨κ, hκ, hκS', aGrowth, ha, b, M, Berr, Mwind, cMax, Mterm, Cpack,
    rReg, rChart, rResponse, KReg,
    (by linarith only [hKcap, hCap]), hPacking, hb, hM, hBerr, hMwind, lt_min hRateSource hcDiag,
    hMterm, hArea, fun E => ?_, ?_⟩
  · obtain ⟨hReg, hChart, _, _, _, hKReg, hCostReg⟩ := hRadii E
    exact ⟨hReg, hChart, hResponse E, hKReg, hCostReg⟩
  obtain ⟨Ngeom, hNgeom⟩ := exists_nat_gt (S.H.val ^ 2 / 4)
  filter_upwards [hInitDiag, hReady, hCold] with β hInitDiag hReady hCold
  refine ⟨?_, ?_⟩
  · intro Nseed p hm critical T δ hMatched hZ hShell hPoint hNorm E
    have hNorm' j := (hNorm j).trans (ENNReal.ofReal_le_ofReal hCold.2.2.1)
    obtain ⟨Φ, hUV, hScale, hLimit, hRad, hTail, _, _⟩ :=
      (hInitDiag p hm critical hMatched hZ hShell hPoint hNorm').2.2.2.2.2 E
    exact ⟨Φ, hUV, hScale, hLimit, hRad, hTail⟩
  intro hβ
  have hSizeUV E (hE : E.Nonempty) := hSource E hE hReady hβ
  choose Nuv hSourceAt using hSizeUV
  let size (E : Finset CoefficientRgEdge) : ℕ := if hE : E.Nonempty then
    max (max Ngeom (nativeWindingThreshold S.H.val E))
      (max ((s8Stopped_initialError_of_commonDisc_and_lengthMass S E).choose) (max (N₀ E hE) (Nuv E hE)))
    else 0
  refine ⟨size, ?_⟩
  intro E hE Nseed p hSize hm critical B rUV hrUV T A u Γ s UV project wave aug prep χ J δ
    wind native ordinary input q hMatched hZ hShell hPoint hNorm hInput κFlow ρFlow r flow hr
    hFlowD hHist hFlowZ hFlow hTrim selected hGeo hEven hExp h₀ U₀ hBal hRead hSeed hVac hUVeq hShellEq c hc
  simp only [size, dite_eq_left hE, max_le_iff] at hSize
  obtain ⟨⟨hLarge, hNdiag⟩, hLength, hNprefix, hNuv⟩ := hSize
  have hNorm' j := (hNorm j).trans (ENNReal.ofReal_le_ofReal hCold.2.2.1)
  obtain ⟨hInvA, hInvD, hOrd, hRun, hWick, hResp⟩ :=
    hInitDiag p hm critical hMatched hZ hShell hPoint hNorm'
  obtain ⟨hV, _, Q, hQ, hOrdNorm, _, hTerm⟩ :=
    hOrd flow hr hFlowD hHist hFlowZ hFlow hTrim hInput selected hGeo
      (hNgeom.le.trans (Nat.cast_le.mpr hLarge)) E rUV hEven hExp h₀ U₀ hBal hRead hSeed
  obtain ⟨_, _, _, _, _, _, hAnalytic, hDiag⟩ := hResp E
  obtain ⟨Bvac, hBvac, hVac⟩ := hVac
  have hScale : s 0 ≤ 1 := by
    change infraredScale T.native.shell 0 ≤ 1
    rw [T.nativeScale_zero_eq]
    change S.s.val / 2 ≤ 1
    linarith only [hG.scale_le_one]
  have hs : 0 ≤ s 0 := (div_pos native.shell.dStar.property (pow_pos zero_lt_two _)).le
  obtain ⟨hJoint, hHalf⟩ := hBudget (s 0) hs hScale
  obtain ⟨_, _, hChartPrefix, hChartDiag, hChartResponse, _, _⟩ := hRadii E
  have hPrefixRadius : rChart E ≤ rPrefix E hE := by
    simpa only [rPrepared, dite_eq_left hE] using hChartPrefix
  have hOrdinary :
      ∃ (hV : ∀ j, (ordinary j).FiniteAt κ C.ρ (s j)) (Q : ℕ → FiniteVolumeJetChart Γ),
      (∀ j ≤ J, (WitnessGridChartBalanced (Q j) ∧
        project j (prep 0 j) = project j (p.G.read native κ C.ρ j (Q j))) ∧
        ‖Q j - q hV j‖ ≤ Aerr * δ * Real.exp (-rateOrd * Real.sqrt ((p.T.scale : ℝ) * s j)) ∧
        max ‖Q j‖ ‖q hV j‖ ≤ b + Aerr * δ) ∧
      (∀ j, (ordinary j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal b) ∧
      ‖Q J‖ ≤ Mterm * δ := by
    refine ⟨hV, Q, fun j hj => ?_, hOrdNorm, hTerm⟩
    obtain ⟨hBal, hRead, hError, hMass, _⟩ := hQ j hj
    exact ⟨⟨hBal, hRead⟩, hError, hMass⟩
  refine ⟨hInvA, hInvD, ?_⟩
  refine s8Stopped_comparisonRows_of_initializedPrefixes_and_diagonal p hm critical B rUV C
    (κWide := κ + cPrefix) (rateSource := rateSource) (r := rPrefix E hE)
    (rDiag := rDiag E) (cDiag := cDiag) (rateOrd := rateOrd) (bulkError := 1)
    (Aerr := Aerr) (Bsource := Berr) (b := b) (Rwick := radius E)
    hκ (le_add_of_nonneg_right hcPrefix.le)
    (by linarith only [hcCap, hReserve]) zero_le_one le_rfl hBerr
    (hc.trans ((min_le_left ..).trans ((half_le_self hRate.le).trans (min_le_left ..))))
    (hc.trans (min_le_left ..)) (hc.trans (min_le_right ..)) hPrefixRadius hChartDiag
    hChartResponse hMwind hG.scale_le_one hHalf hCold.2.2.2 hOrdinary hShell hPoint hZ
    (fun j => hWick j E (radius E)) ?_ hUVeq hShellEq hAnalytic
    (fun j hj => hDiag selected hGeo hNdiag j hj)
  intro Q Qplane hMass hWide Qwide hRows X hX
  have hPrefix := hSourceAt E hE p hNuv hm critical
    (fun j => ⟨fun n α x => (hRun j).1 E n α x, (hRun j).2⟩) rUV hrUV X hX
    hBvac hLength hVac hMatched p.shape hNprefix hInvD selected hGeo
    b δ 1 rateOrd b (radius E) Q Qplane hb.le zero_le_one (min_le_left ..)
    hScale hCold.1 hCold.2.1 (by linarith only [hLine])
    le_rfl hJoint hMass hWide hRows
  rw [← hError] at hPrefix
  exact hPrefix

end TiltedIsing.Impl.RG.Packet3
