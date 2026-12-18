-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonUVExplicitRate

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonCallback
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonRawVacuumSelectedCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonRegular

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportSelectedStopUniformSmallnessSignedCap

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8ExplicitComparisonCaps

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonSeedExponent

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach ENNReal

noncomputable section

local instance comparisonSourceFieldOrderUniformSmallnessExplicitRate : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local instance comparisonSourceBerezinRingUniformSmallnessExplicitRate : IsTopologicalRing (Algebra 2) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra 2) inferInstance

local instance comparisonSourceBerezinSMulUniformSmallnessExplicitRate : ContinuousSMul ℂ (Algebra 2) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra 2).norm_smul_le).continuousSMul

local instance comparisonSourceBerezinNormUniformSmallnessExplicitRate : Norm (Algebra 2 →L[ℂ] ℂ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ)

/-- Assemble the finite-source estimate at the selected marked member
from the three Taylor and chart radii fixed before the receiving frame.
The primitive row callback is evaluated only after the comparison
initializer fixes the grid, UV coordinate and terminal modes. The
ordinary terminal smallness follows from one support-independent cold event. -/
theorem physicalT3SourceAt_of_explicitComparisonCaps_and_preparedRows_uniformSmallness
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    {d lo I Cscalar cMax κ Cdet η c₁ cΓ gap MOrd Mterm Buv rate : ℝ} (hd : 0 < d) (hlo : 0 < lo) (hI : 1 ≤ I) (hH : 1 ≤ S.H.val)
    (hcMax : 0 < cMax) (hScalar : 0 ≤ Cscalar) (hκ : 0 < κ) (hCdet : 0 < Cdet) (hη : 0 < η)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hgap : 0 < gap) (hMOrd : 0 ≤ MOrd)
    (hBuv : 0 ≤ Buv) (hRate : 0 < rate) (hsSupport : S.s.val ≤ (s8StoppedScalarSupportScale S.support).val)
    (preflight : S8SelectedStoppedPreflightLegacy S hL hP lo hlo)
    {pressure : {x : ℝ // 0 < x}} {extBound ρW : ℝ}
    {hExt : 0 < extBound} {hρW : 0 < ρW}
    {hFree : ∀ i : W.weights, pressure.val ≤ freeDimerPressure i.val}
    (hGuards : S8SelectedExplicitComparisonCaps S hL hP pressure hlo hExt hρW hFree)
    (C : JetFlowConstants) (hκS : κ ≤ S.κ.val) (hρS : C.ρ ≤ S.ρ)
    (Cpack : ℝ)
    (hPack : (s8Stopped_sampledInitializer_on_comparisonFrame_withVacuumExponent
      S hL hP hlo preflight C hκ.le hκS hρS).choose ≤ Cpack)
    {aGrowth CpLine base bulkError Mwind : ℝ}
    (ha : 0 < aGrowth) (hPointCap : 0 ≤ CpLine)
    (hBulk : 0 ≤ bulkError) (hWind : 0 ≤ Mwind)
    (hRateGap : κ + aGrowth * Real.sqrt (Real.sqrt 2) ≤ κ + gap)
    (hρ : 2 ≤ C.ρ)
    (hDegree : 50 * Real.sqrt (lastMode_physicalShellGramCost S.H.val I lo c₁ cΓ) ≤ C.ρ)
    (M Berr rReg rChart rResponse KReg : Finset CoefficientRgEdge → ℝ)
    (hM : ∀ E, 0 ≤ M E) (hBerr : ∀ E, 0 ≤ Berr E)
    (hrReg : ∀ E, 0 < rReg E)
    (hrChart : ∀ E, 0 < rChart E) (hrResponse : ∀ E, 0 < rResponse E)
    (hKReg : ∀ E, 0 < KReg E)
    (hrRegChart : ∀ E, rReg E < rChart E)
    (hArea : ∀ E, 2 * (M E + Berr E) < Real.pi) :
    let cg := lastMode_physicalShellGramCost S.H.val I lo c₁ cΓ
    let Lline := max (c₁ / cg) ((CpLine / cg) *
      Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha))
    (∀ E, 2 * Real.exp 1 * max (4 * (Berr E + Lline * bulkError * (2 * M E + Berr E)) + Mwind) 1 /
      rChart E ≤ KReg E) →
    ∃ e₀ Cchart : ℝ, 0 < e₀ ∧ 0 ≤ Cchart ∧
    ∃ ε > (0 : ℝ), ∃ Dterm Ccmp : Finset CoefficientRgEdge → ℝ,
      (∀ E, 0 ≤ Dterm E) ∧ (∀ E, 0 ≤ Ccmp E) ∧
    ∃ c KUV : ℝ, ∃ hc : 0 < c, c ≤ cMax ∧ ∃ hKUV : 0 < KUV, ∃ rUVRows : Finset CoefficientRgEdge → ℝ,
    ∃ hrUV : ∀ E, 0 < rUVRows E,
    0 < Cpack ∧ (∀ᶠ β : ℝ in atTop,
    ∀ (hβ : β ∈ (F.D.slice β).betaRange), ∃ Nseed : ℕ,
    ∀ (ξ : F.K) (i : W.weights) (z : DressedSourceParameter S.s.val S.b)
      (_htuned : ‖z.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β)
      (sites : ℕ ≃ HexCoord),
    let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
    let cert := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val hξ)
    ∀ (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel cert (S.P.K i)
      S.P.packingSize (S.P.packing i) sites z) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (critical : SourceCriticalCoordinates),
    let hw : S8MarkedAt hβ ξ i z sites := hm.trans_lt ENNReal.ofReal_lt_top
    let V := s8NativeKernel hβ ξ i z sites hw
    let O := S.P.O i z
    let A := movingNativeChart O
    let native := physicalNativeShellChart A
    let u := PhysicalT2BulkHistory.state A V
    let D := rgDressedFourierDispersion (sourceFastSetup (S.P.fast i) z)
    let Cp := Cdet * Real.exp η
    let δ := coefficientRgMovingScale S.Cd S.cd β
    let tr : Packet8NativeTrajectoryAt hβ ξ.property i.val δ :=
      ⟨W, S.support.val, S.s, S.b, S.P, i, rfl, sites, S.A, S.ε, z, hm, critical⟩
    let cg := lastMode_physicalShellGramCost S.H.val I lo c₁ cΓ
    let Δ := physicalT3NativeVacuumDensity (F.D.slice β) β ξ.val S.P i z V u S.ρ cg
    (∀ k, D k = 0 ↔ k = rgFourierProjection (A.shell.p 0) ∨ k = rgFourierProjection (A.shell.p 1)) →
    PhysicalT3ReferenceHistory A V u →
    ∀ e : ℝ, 0 ≤ e → e ≤ e₀ → (∀ j, ‖((u j).1 (Fin.last j)).1.2.2‖ ≤ e) →
    d ≤ A.shell.dStar.val → ‖A.A.symm.toContinuousLinearMap‖ ≤ I →
    ‖jetAdaptedMomentumInverse native‖ ≤ I → tr.IsMatched →
    (∀ j, SourceRGShellBounds native j (κ + gap) c₁ cΓ (PhysicalT2BulkHistory.shells A V j)) →
    (∀ j (l m : JetLeg) (x : ℤ × ℤ),
      ‖(sourceRGShellPairing native (PhysicalT2BulkHistory.shells A V j)).value (l, x) (m, 0)‖ *
        jetKernelOneStepLineWeight (κ + gap) (infraredScale native.shell j) x ≤
          CpLine * (infraredScale native.shell j) ^ (1 + (l.2.order + m.2.order))) →
    (∀ j, (PhysicalT2BulkHistory.input A V j).normAt (κ + gap) C.ρ (infraredScale native.shell j)
      ≤ ENNReal.ofReal (MOrd * δ)) →
    ∀ {A₀ U g Cr Cu Cq K₀ L : ℝ} {N₀ Nwin : ℕ},
    S8NativeComparisonAt S hβ ξ i z sites hw lo I c₁ cΓ Cdet A₀ U g Cr Cu Cq K₀ L N₀ →
    S8NativeWindowsAt hβ ξ i z sites hw Nwin Buv rate →
    let input := PhysicalT2BulkHistory.input A V 0
    let s := infraredScale native.shell 0
    input.FiniteAt S.κ S.ρ s →
    ∀ (B : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSourceFunctional E)
      (N : Finset CoefficientRgEdge → ℕ),
    ∀ (hRadius : ∀ E, rResponse E ≤ (B E).smallerRadius),
    (∀ E, (B E).tailConstant ≤ Cscalar) →
    (max Nseed (max N₀ Nwin) ≤ N ∅) →
    let join E := s8Stopped_comparisonDisc_of_scalarRows_and_terminalChart E (B E)
      (hrUV E) (hrReg E) (hrChart E) hc.le (hrResponse E) hKUV (hKReg E)
    let R E := (join E (hRadius E)).choose
    let C₀ := max ‖pair (n := 2) 0 0‖ (max ‖pair (n := 2) 1 1‖
      ‖pair (n := 2) 0 0 * pair 1 1‖) * (2 * A₀ + U)
    (∀ (E : Finset CoefficientRgEdge), E.Nonempty →
      ∀ {Nall : ℕ} (p : S8SelectorPoint S Nall β),
        p.ξ = ξ → p.i = i →
        ∀ (_hy : HEq p.y z), p.sites = sites → N E ≤ p.T.scale →
        ∀ (hm' : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
          S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
          ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β)),
      let hw' : p.Marked := hm'.trans_lt ENNReal.ofReal_lt_top
      ∀ (rUV : ℝ), rUV ≠ 0 →
        ∀ (selected : Fin 2 → Fin p.G.modes)
          (h₀ : (PhysicalT2BulkHistory.input (movingNativeChart (S.P.O p.i p.y)) (p.kernel hw') 0).FiniteAt
            κ C.ρ (infraredScale (physicalNativeShellChart (movingNativeChart (S.P.O p.i p.y))).shell 0))
          (U₀ : FiniteVolumeJetChart (torusFirstStepModePeriodLattice p.T)),
      let O := S.P.O p.i p.y
      let A := movingNativeChart O
      let native := physicalNativeShellChart A
      let u := PhysicalT2BulkHistory.state A (p.kernel hw')
      let J := p.frame.J
      let D := rgDressedFourierDispersion (sourceFastSetup (S.P.fast p.i) p.y)
      let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
        (S.P.cut p.i) rUV p.G.sites E
      let a j X := grassmannScalarPart p.G.modes (physicalT3RegularMoment p.G A u (UV X) j)
      let project j := ExteriorAlgebra.map (p.G.projection native j)
      let prep X j := physicalT3NativeRegularPrepared p.G A u (UV X) j
      let wave (l : JetLeg) x := finiteVolumeBBFSiteField (torusFirstStepModePeriodLattice p.T)
        (p.G.flavorTwist native) (finiteVolumeBBFGridField (torusFirstStepModePeriodLattice p.T) p.G.grid)
        l.1 l.2 x
      let s := infraredScale native.shell
      let Γ := torusFirstStepModePeriodLattice p.T
      let T := p.toNativeTrajectory hm' critical
      let ordinary := sourceRGSourceFreeInput native T.shells T.prescription T.compensated
      let χ := canonicalLegCharacter (p.G.flavorTwist native)
      let wind := (p.T.scale : ℝ) * A.shell.dStar.val
      let mode w := rgFourierProjection (A.shell.p w + physicalT3NativeMomentum p.G A (selected w))
      let det := deletedDeterminant (rgKasteleynModeBasis p.T.basis)
        (rgKasteleynModeShift p.T p.G.twist) D (mode 0) (mode 1)
      let size := (p.T.scale : ℝ)^2 * Real.exp (rgTorusVolume p.T * dispersionPressure D)
      PhysicalT3TerminalGeometry p.G A u selected J lo (2 * lo) →
      Cdet⁻¹ * size ≤ ‖det‖ → ‖det‖ ≤ Cdet * size →
      GrassmannEven (UV 0) → (∃ uv, grassmannScalarPart p.G.modes (UV 0) = Complex.exp uv) →
      WitnessGridChartBalanced U₀ →
      ExteriorAlgebra.map (p.G.projection native 0) (physicalT3NativeRegularPrepared p.G A u (UV 0) 0) =
        ExteriorAlgebra.map (p.G.projection native 0) (p.G.read native κ C.ρ 0 U₀) →
      ‖U₀ - p.G.periodize native hκ.le (zero_lt_one.trans_le C.rho_ge_one) 0
        (PhysicalT2BulkHistory.input A (p.kernel hw') 0) h₀‖ ≤
        Buv * coefficientRgMovingScale S.Cd S.cd β *
          Real.exp (-rate * Real.sqrt ((p.T.scale : ℝ) * infraredScale native.shell 0)) →
      (∃ Bvac ≥ 0, ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ 1 / (2 * ((E.card : ℝ) + 1) * Cpack) →
        let vac := physicalTorusUVSiteLogOrder (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
          (S.P.cut p.i) rUV p.G.sites X 0
        Summable (fun k => ‖vac k‖) ∧ (∑' k, ‖vac k‖) ≤ Bvac) →
      ∃ (hV : ∀ j, (ordinary j).FiniteAt κ C.ρ (s j)) (Q : ℕ → FiniteVolumeJetChart Γ),
      let Qplane j := p.G.periodize native hκ.le (zero_lt_one.trans_le C.rho_ge_one) j (ordinary j) (hV j)
      s 0 ≤ 1 ∧ (Lline * base + Lline * s 0 ^ 2 * (M E + Berr E) ≤ 1 / 2) ∧
      (∀ j < J, max ‖Q j‖ ‖Qplane j‖ ≤ base ∧
        ‖Q j - Qplane j‖ ≤ bulkError * Real.exp (-c * Real.sqrt ((p.T.scale : ℝ) * s j))) ∧
      (∀ j ≤ J, WitnessGridChartBalanced (Q j) ∧ project j (prep 0 j) =
        project j (p.G.read native κ C.ρ j (Q j))) ∧
      (∀ X, ‖X‖ ≤ rChart E → GrassmannEven (UV X) ∧
        ∃ P chart : ℕ → SourcedJetChart Γ, ∀ j ≤ J,
          sourcedJetChartDecode Γ (stoppedSourceSites p.T E) 2 κ C.ρ (s j) (P j) =
            (fun n f x => (∏ i, χ (f i) (infraredTorusImageEquiv Γ (x i, 0))) *
              planarSourcedPeriodization Γ (fun _ b i => (χ (b i)).compAddMonoidHom Γ.subtype)
                (fun n => sourceRGSourceFieldDifference native T.shells T.prescription T.compensated
                  T.sourceField j X (n + 2)) n f x) ∧
          Lline * max ‖Q j‖ ‖Qplane j‖ + Lline * s j ^ 2 * max ‖chart j‖ ‖P j‖ ≤ 1 ∧
          ‖P j‖ ≤ (7 / 3 : ℝ) ^ j * M E ∧ a j X ≠ 0 ∧
          stoppedS8ChartSupport Γ (stoppedSourceSites p.T E) κ C.ρ (s j) (chart j) ∧
          project j (prep X j - prep 0 j) =
            project j (sourcedJetChartPolynomial Γ (stoppedSourceSites p.T E) κ C.ρ (s j)
              (2 * p.G.modes) wave (chart j)) ∧
          ‖chart j - P j‖ ≤ (7 / 3 : ℝ) ^ j *
            (Berr E * Real.exp (-c * Real.sqrt ((p.T.scale : ℝ) * s j)))) ∧
      ‖Q J‖ ≤ Mterm * δ ∧
      (B E).ultraviolet = (p.toNativeTrajectory hm' critical).uvSource ∧
      (∀ X : CoefficientRgFiniteSource E, ‖X‖ < 2 * rResponse E →
        AnalyticAt ℂ ((p.toNativeTrajectory hm' critical).uvSource (E := E)) X ∧
        ‖(p.toNativeTrajectory hm' critical).uvSource X‖ ≤ 2) ∧
      (B E).scaleTerm = T.shellSource ∧
      (∀ X : CoefficientRgFiniteSource E, ‖X‖ < rChart E → AnalyticAt ℂ UV X ∧
        ∀ j < J, AnalyticAt ℂ (T.shellSource j) X) ∧
      (∀ j < J, ∀ X : CoefficientRgFiniteSource E, ‖X‖ < rChart E →
        ‖T.twoSlotDiag p.G j X - T.shellSource j X‖ ≤
          Mwind * dyadicSourceTerm (1 / 2) c wind j)) →
    ∃ Nterm : Finset CoefficientRgEdge → ℕ,
    PhysicalT3SourceAt hβ hξ i.val D Δ (fun E => (B E).limit) R
      (fun E => Cp * (Real.exp ((2 + Cscalar) + C₀ + Ccmp E) * ‖(berezin 2).toContinuousLinearMap‖ * Ccmp E))
      (fun E => max (N E) (Nterm E)) S.H.val) := by
  classical
  intro cg Lline hKRegCap
  obtain ⟨KUV, cUV, hKUV, hcUV, β₀, hUV⟩ :=
    s8Stopped_comparisonUVRows_at_explicitRate S hL hP hlo pressure.property hFree hGuards.uvScale S.star hGuards.outer hGuards.spatial
  have hUV E := hUV E (hrResponse E)
  choose rUVRows hrUV _ hUV using hUV
  let c := min cMax cUV
  have hc : 0 < c := lt_min hcMax hcUV
  have hIpos : 0 < I := zero_lt_one.trans_le hI
  have hcg : 0 < cg := hcΓ.trans_le (le_max_left ..)
  have hρpos : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  obtain ⟨e₀, Cchart, he₀, hCchart, ε, hε, Dterm, Ccmp, hDterm, hCcmp, hExport⟩ :=
    physicalT3SourceAt_of_signedScaleCap_and_selectedStop_uniformSmallness S hd hlo hIpos hc hScalar hκ.le hρ hCdet M Berr hM hBerr
  obtain ⟨eVac, Ckin, Creg, εVac, CchartVac, ηterm, Cterm, heVac,
    hCkin, hCreg, hεVac, hCchartVac, hηterm, hCterm, hVac⟩ :=
    s8Stopped_comparisonRawVacuum_of_selectedScaleCaps S hL hP hlo hI hκ hc₁ hcΓ
      hgap hMOrd hBuv hRate hρpos hρ hcg hDegree
  let init := s8Stopped_sampledInitializer_on_comparisonFrame_withVacuumExponent
    S hL hP hlo preflight C hκ.le hκS hρS
  have hCpack : 0 < Cpack := init.choose_spec.1.trans_le hPack
  have hInit := init.choose_spec.2
  let eSmall := min (min e₀ eVac) (Real.sqrt (η / (2 * Ckin)))
  have heSmall : 0 < eSmall := lt_min (lt_min he₀ heVac) (Real.sqrt_pos.2 (by positivity))
  refine ⟨eSmall, Cchart, heSmall, hCchart, ε, hε, Dterm,
    Ccmp, hDterm, hCcmp, c, KUV, hc, min_le_left .., hKUV, rUVRows, hrUV, hCpack, ?_⟩
  obtain ⟨Cuv, hCuv, hVac⟩ := hVac (le_min hGuards.kineticScale hGuards.vacuumScale)
  obtain ⟨Ngeom, hNgeom⟩ := exists_nat_gt (max (S.H.val ^ 2 / 4) (2 * S.H.val))
  let cold β := coefficientRgMovingScale S.Cd S.cd β
  have hCold : Tendsto cold atTop (nhds 0) := firstBulkRate_tendsto_zero S.Cd S.cd S.cd.property
  have hLinear (a b : ℝ) (hb : 0 < b) : ∀ᶠ β : ℝ in atTop, a * cold β ≤ b :=
    (by simpa only [mul_zero] using (tendsto_const_nhds (x := a)).mul hCold :
      Tendsto (fun β => a * cold β) atTop (nhds 0)).eventually_le_const hb
  filter_upwards [hInit Buv rate, eventually_ge_atTop β₀, hVac, hCold.eventually_le_const hεVac,
    hLinear (Cchart * Mterm) ε hε,
    hLinear (CchartVac * Mterm) ηterm hηterm, hLinear (Cuv + Creg + Cterm * Mterm) (η / 2) (by positivity)]
    with β hInit hβ₀ hVac hColdSmall hOrdSmall hTermSmall hBudget
  intro hβ
  obtain ⟨Nseed, hInit⟩ := hInit hβ
  obtain ⟨Nvac, hVac⟩ := hVac hβ
  refine ⟨max Nseed (max Nvac Ngeom), ?_⟩
  intro ξ i z htuned sites hξ cert hm critical hw V O A native u D Cp δ tr cg' Δ hZero hHist e he heBound
    hQuartic hFloor hInv hInvNative hMatch hShell hShellPoint hMass A₀ U g Cr Cu Cq K₀ L N₀ Nwin
    hComp hWin input s hInput B N hRadius hTail hNseed join R C₀ hRows
  have hE0 : e ≤ e₀ := heBound.trans ((min_le_left ..).trans (min_le_left ..))
  have hEVac : e ≤ eVac := heBound.trans ((min_le_left ..).trans (min_le_right ..))
  have hKin : Ckin * e ^ 2 ≤ η / 2 := by
    have hE : e ≤ Real.sqrt (η / (2 * Ckin)) := heBound.trans (min_le_right ..)
    have hn : 0 ≤ η / (2 * Ckin) := by positivity
    have hsquare : e ^ 2 ≤ η / (2 * Ckin) := by
      rw [← Real.sq_sqrt hn]
      exact pow_le_pow_left₀ he hE 2
    calc
      _ ≤ Ckin * (η / (2 * Ckin)) := mul_le_mul_of_nonneg_left hsquare hCkin.le
      _ = η / 2 := by field_simp
  have hThreshold E := s8Stopped_terminalError_eventually_le (Dterm := Dterm E) (hε)
  choose Nterm hNterm using hThreshold
  have hUVAt E := hUV E β hβ₀ hβ
  choose Nuv hUVAt using hUVAt
  refine ⟨fun E => max (Nterm E) (Nuv E), ?_⟩
  let Nt E := max (N E) (max (Nterm E) (Nuv E))
  let K E := (join E (hRadius E)).choose_spec.choose
  have hPacking E := (join E (hRadius E)).choose_spec.choose_spec
  have hR E : 0 ≤ R E := (hPacking E).1.le
  apply hExport hGuards.berezinScale hβ ξ i z htuned sites hm critical hZero hHist e he hE0 hQuartic
    hFloor hInv Δ B R K Nt C₀ hR
  intro E hE
  refine ⟨(hPacking E).2.1.le, (hPacking E).2.2.1, hTail E, ?_⟩
  intro T hT hShape hSize y hy hUnit
  have hBaseN : N ∅ ≤ T.scale := (le_max_left ..).trans ((le_max_left ..).trans hSize)
  have hNinit : max Nseed (max N₀ Nwin) ≤ T.scale :=
    (max_le_max (le_max_left ..) le_rfl).trans (hNseed.trans hBaseN)
  have hNV : Nvac ≤ T.scale := (le_max_left ..).trans
    ((le_max_right ..).trans ((le_max_left ..).trans (hNseed.trans hBaseN)))
  have hNG : Ngeom ≤ T.scale := (le_max_right ..).trans
    ((le_max_right ..).trans ((le_max_left ..).trans (hNseed.trans hBaseN)))
  have hGeom : max (S.H.val ^ 2 / 4) (2 * S.H.val) < (T.scale : ℝ) :=
    hNgeom.trans_le (Nat.cast_le.mpr hNG)
  have hNE : N E ≤ T.scale := (le_max_left ..).trans ((le_max_right ..).trans hSize)
  have hNT : Nterm E ≤ T.scale :=
    (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hSize))
  have hNU : Nuv E ≤ T.scale :=
    (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hSize))
  obtain ⟨G, frame, hf, selected, rUV, h₀, U₀, hTwist, hMember, hr, hGeo, hLow, hHigh,
    _, hConn, hEven, hExp, hBal, hRead, hSeed, hVacOrders⟩ :=
    hInit ξ i z htuned sites hw hComp hWin hInput hT hShape hNinit y ⟨hy, hUnit 1, hUnit 2⟩ E hE Cpack hPack
  have hUnitG : IsUnitTwist G.twist := hTwist.symm ▸ (show IsUnitTwist y from ⟨hy, hUnit 1, hUnit 2⟩)
  let p := S8SelectorPoint.ofComparisonFrame hβ ξ i z htuned sites hT hSize hShape G hUnitG frame hf hMember
  obtain ⟨hV, Q, hs, hHalf, hOrdinary, hOrd, hPrefix, hQ, hUVeq,
    hUVAnalytic, hShellEq, hAnalytic, hDiag⟩ :=
    hRows E hE p rfl rfl HEq.rfl rfl hNE hm rUV hr selected h₀ U₀ hGeo hLow hHigh
      hEven hExp hBal hRead hSeed hVacOrders
  obtain ⟨hz, _⟩ := s8Stopped_comparisonVacuumGuards_of_matched_and_degree p hm critical hρpos hDegree hMatch
  obtain ⟨hChart, hAug⟩ := s8Stopped_comparisonTerminal_of_supportScale_and_balancedPrefix
    hsSupport p selected rUV Q V u hHist hz hGeo hOrd hs (fun X hX => by
      obtain ⟨hEven, P, chart, hPrefix⟩ := hPrefix X hX
      exact ⟨hEven, P, chart, fun j hj => (hPrefix j hj).2.2⟩)
  have hSmall : Cchart * ‖Q frame.J‖ ≤ ε :=
    ((mul_le_mul_of_nonneg_left hQ hCchart).trans_eq (mul_assoc ..).symm).trans hOrdSmall
  have hQSmall : CchartVac * ‖Q frame.J‖ ≤ ηterm :=
    ((mul_le_mul_of_nonneg_left hQ hCchartVac).trans_eq (mul_assoc ..).symm).trans hTermSmall
  have hRawBudget : Cuv * δ + Creg * δ + Ckin * e ^ 2 + Cterm * ‖Q frame.J‖ ≤ η := by
    change ‖Q frame.J‖ ≤ Mterm * δ at hQ
    have hQ' := mul_le_mul_of_nonneg_left hQ hCterm
    dsimp only [cold] at hBudget
    change (Cuv + Creg + Cterm * Mterm) * δ ≤ η / 2 at hBudget
    nlinarith only [hQ', hBudget, hKin]
  have hδ : 0 ≤ δ := mul_nonneg S.Cd.property.le (Real.exp_pos _).le
  have hRaw :=
    hVac p hNV hw hm critical rUV hr selected E (Q frame.J) hMatch hInvNative hInv
      ((le_max_left ..).trans hGeom.le) ((le_max_right ..).trans_lt hGeom)
      hδ hColdSmall he hEVac hQuartic hShell hMass h₀ U₀ hEven hBal hRead hSeed
      hChart hQSmall hRawBudget hLow hHigh
  have hShellEq' (j : ℕ) :
      PhysicalT2BulkHistory.shells A V j = (p.toNativeTrajectory hm critical).shells j :=
    (p.toNativeTrajectory hm critical).nativeShells_eq_shells hMatch j
  have hRegRows := s8Stopped_comparisonRegularRows_of_prefix_and_diagonal p hm critical
    hH hI hlo hκ.le hc₁ hcΓ ha hPointCap hRateGap hρpos (hM E) (hBerr E) hBulk hWind
    hc.le le_rfl le_rfl (hrReg E).le (hrRegChart E) le_rfl (hArea E) _ (B E)
    hDegree hs hMatch hShape hInvNative selected hGeo
    (fun j _ => by rw [← hShellEq' j]; exact hShell j)
    (fun j _ => by rw [← hShellEq' j]; exact hShellPoint j)
    (hKRegCap E) hHalf hShellEq hV Q (fun j hj => hOrd j hj.le) (fun j hj => (hOrdinary j hj).1)
    (fun j hj => (hOrdinary j hj).2) hRaw.2.2.1
    (fun X hX => by
      obtain ⟨hUV, hShell⟩ := hAnalytic X hX
      obtain ⟨hEven, hAugX⟩ := hAug X hX.le
      exact ⟨hUV, hShell, hEven, hAugX 0 (Nat.zero_le _)⟩) hDiag
    (fun j hj X hX => by
      obtain ⟨_, P, chart, hRows⟩ := hPrefix X hX.le
      obtain ⟨hDecode, hMass, hPlane, _, hSupport, hRead, hError⟩ := hRows j hj.le
      exact ⟨chart j, P j, hDecode, hSupport, hRead, hMass, hPlane, hError⟩)
  have hUVRows := hUVAt E p hNU hm critical rUV hr selected (B E) (c := c) hGeo hUVeq (min_le_right cMax cUV)
    (fun X hX => hUVAnalytic X (hX.trans (by linarith [hrResponse E])))
  have hUVBound : ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ rResponse E → ‖(B E).ultraviolet X‖ ≤ 2 := by
    intro X hX
    rw [hUVeq]
    exact (hUVAnalytic X (hX.trans_lt (by linarith [hrResponse E]))).2
  have hJoined := s8Stopped_comparisonCallback_of_discRows p hw E rUV selected (Q frame.J) (B E) Δ
    (hrUV E) (hrReg E) (hrChart E) (hrResponse E) hc.le hKUV (hKReg E) (hRadius E)
    (hz frame.J) hChart (fun _ => hRaw) hSmall (hNterm E T hNT) hUVRows hRegRows hConn hAug hUVBound
  exact ⟨G, frame, hf, selected, rUV, Q frame.J, hTwist, hMember, hr, hJoined⟩

end

end TiltedIsing.Impl.RG.Packet3

end
