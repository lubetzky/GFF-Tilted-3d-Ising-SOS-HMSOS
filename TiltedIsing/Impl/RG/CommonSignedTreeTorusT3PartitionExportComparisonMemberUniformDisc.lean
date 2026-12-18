-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonUniformInitializedRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonSourceUniformDisc
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedProducerSource
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonResponseOnMember
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedComparison
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonGramTransport
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridRatio
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSpectrum
import TiltedIsing.Impl.Transfer.CoefficientRgWeakSanity

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

local instance comparisonMemberUniformDiscOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local instance comparisonMemberUniformDiscBerezinRing : IsTopologicalRing (Algebra 2) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra 2) inferInstance

local instance comparisonMemberUniformDiscBerezinSMul : ContinuousSMul ℂ (Algebra 2) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra 2).norm_smul_le).continuousSMul

noncomputable local instance comparisonMemberUniformDiscBerezinNorm : Norm (Algebra 2 →L[ℂ] ℂ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ)

/-- Choose the comparison radius and error profile before temperature.
Retain the disc inclusion and both normalization bounds on the stopped
readout at the support-indexed size floor, including its native vacuum formula. -/
theorem s8Stopped_memberReadout_of_uniformComparisonRows_withUniformDiscAndVacuum
    {F : Family} (hF : Admissible F) {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (hW : Nonempty W.weights)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    {a : ℝ} {pressure : {x : ℝ // 0 < x}}
    (hShort : S8SelectedShortCaps S a pressure.val) (hG : S8SelectedReceiverGuards S pressure)
    (hScaleCaps : S8SelectedSourcedPrefixScaleCaps S hL hP pressure)
    (hMarked : S8SelectedPositiveMarkedRadius S) (C : JetFlowConstants)
    (hκS : C.κ ≤ S.κ.val) (hρS : C.ρ ≤ S.ρ) (hρ : 2 ≤ C.ρ)
    {I lo Cp cPlanar MOrd Buv rate BFlow Etrim ci cg : ℝ}
    (hH : 1 ≤ S.H.val) (hI : 1 ≤ I) (hInv : 16 * S.support.val ≤ I)
    (hlo : 0 < lo) (hCp : 0 < Cp) (hPlanar : 0 < cPlanar)
    (hCost : lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar ≤ C.cΓ)
    (hDegree : 50 * Real.sqrt (lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar) ≤ C.ρ)
    (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hMOrd : 0 ≤ MOrd) (hBuv : 0 ≤ Buv) (hRate : 0 < rate)
    (hBFlow : 0 < BFlow) (hEtrim : 0 ≤ Etrim) (hcg : 0 < cg)
    (hPreflight : S8SelectedStoppedPreflightLegacy S hL hP lo hlo)
    (hScalarScale : S.s.val ≤ (s8StoppedScalarSupportScale S.support).val)
    {extBound : ℝ} {hExt : 0 < extBound}
    {hFree : ∀ i : W.weights, pressure.val ≤ freeDimerPressure i.val}
    (hComparison : S8SelectedExplicitComparisonCaps S hL hP pressure hlo
      hExt (zero_lt_one.trans_le C.rho_ge_one) hFree)
    (hNative : S8SelectedNativeComparison S lo I ci cg)
    (hWindows : ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.D.slice β).betaRange), ∃ Nwin : ℕ,
        ∀ (ξ : F.K) (i : W.weights)
          (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
          ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
          ∀ hw : S8MarkedAt hβ ξ i y sites, S8NativeWindowsAt hβ ξ i y sites hw Nwin Buv rate) :
    ∃ (lower upper : ℝ) (radius error : Finset CoefficientRgEdge → ℝ),
      0 < lower ∧ 0 < upper ∧ (∀ E, 0 < radius E) ∧ ∀ᶠ β : ℝ in atTop,
      ∃ floor : Finset CoefficientRgEdge → ℕ,
      ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
      (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
      ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
      let cert := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ
        ξ.val (coefficientRgSlopeMemSlice F.range ξ.property β))
      ∀ (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel cert (S.P.K i)
        S.P.packingSize (S.P.packing i) sites y) S.A S.markDegree 0 ≤
          ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
        (critical : SourceCriticalCoordinates),
      let δ := coefficientRgMovingScale S.Cd S.cd β
      let T : Packet8NativeTrajectoryAt hβ ξ.property i.val δ :=
        ⟨W, S.support.val, S.s, S.b, S.P, i, rfl, sites, S.A, S.ε, y, hm, critical⟩
      let s := infraredScale T.native.shell
      let input := PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated
      T.IsMatched →
      (input 0).FiniteAt S.κ S.ρ (s 0) →
      (∀ j, |T.normalization.z j| ≤ 1 / 192) →
      (∀ j, SourceRGShellBounds T.native j C.κ C.c₁ cPlanar (T.shells j)) →
      (∀ j (l m : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
          jetKernelOneStepLineWeight C.κ (s j) z ≤ Cp * (s j) ^ (1 + (l.2.order + m.2.order))) →
      (∀ j, (input j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal (MOrd * δ)) →
      (∀ j, (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt
        C.κ C.ρ (s j) ≤ ENNReal.ofReal (MOrd * δ)) →
      (∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
        flow.initialInteraction = T.compensated ∧ flow.FlowIsCausal ∧
        flow.UniformBounds BFlow criticalHistoryExponent ∧ flow.dBeta ≤ δ ∧
        T.history = flow.flow.history ∧ T.normalization.Z = flow.referenceNormalization ∧
        (@JetKernel.trim (jetF54SamplingKernel T.native) _ T.compensated T.native.shell 0).normAt
          C.κ C.ρ (s 0) ≤ ENNReal.ofReal (Etrim * δ)) →
      let D := rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter)
      let V := s8NativeKernel hβ ξ i y sites (hm.trans_lt ENNReal.ofReal_lt_top)
      let u := PhysicalT2BulkHistory.state (movingNativeChart (S.P.O i y)) V
      let cGram := lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar
      ∃ R : Packet10SectorStoppedNativeReadout T,
        R.error = error ∧ R.size = floor ∧
        R.vacuum = physicalT3NativeVacuumDensity (F.D.slice β) β ξ.val S.P i y V u S.ρ cGram ∧
        (∀ E, radius E ≤ R.radius E ∧ radius E < (R.response E).radius) ∧
        HmsosTunedBulkNormalizationAt hβ (coefficientRgSlopeMemSlice F.range ξ.property β)
          i.val (floor ∅) lower upper (hmsosCanonicalBulkExponent D R.vacuum) ∧
        PhysicalT3SourceAt hβ (coefficientRgSlopeMemSlice F.range ξ.property β) i.val
          D R.vacuum (fun E => (R.response E).limit) R.radius error floor S.H.val := by
  classical
  obtain ⟨κ, hκ, hκ', growth, hGrowth, b, M, Berr, Mwind, cMax, Mterm, Cpack,
    rReg, rChart, rResponse, KReg, hRateGap, hPack, hb, hM, hBerr, hMwind, hcMax, hMterm,
    hArea, hRadii, hRows⟩ :=
    s8Stopped_uniformInitializedRows_of_selectedCaps S hW hL hP hShort hG hScaleCaps
      hMarked C hκS hρS hH hI hInv hlo hCp le_rfl hPlanar hCost hDegree hC
      hMOrd hBuv hRate hBFlow hEtrim hPreflight hComparison
  obtain ⟨Cdet, A, U, g, Cr, Cu, Cq, K, L, hCdet, hA, hU, hg, _, _, _, _, _, _, hNative⟩ :=
    hNative.of_gramCost hcg hPlanar Buv rate BFlow criticalHistoryExponent
      hBuv hRate hBFlow.le (by norm_num [criticalHistoryExponent])
  let gap := C.κ - κ
  have hGap : 0 < gap := by
    have := mul_pos hGrowth (Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))
    dsimp only [gap]
    linarith only [hRateGap, this]
  have hRateEq : κ + gap = C.κ := by dsimp only [gap]; ring
  have hd : 0 < S.s.val / 2 := half_pos S.s.property
  let Cscalar := 2 * (1 - coefficientRgSourceRatio)⁻¹
  have hScalar : 0 ≤ Cscalar :=
    mul_nonneg (by norm_num) coefficientRgSourceRatio_one_sub_inv_pos.le
  have hChart E := (hRadii E).1.trans (hRadii E).2.1
  obtain ⟨e₀, Cchart, he₀, hCchart, ε, hε, Dterm, Ccmp, hDterm, hCcmp, c, KUV,
    hc, hcCap, hKUV, rUV, hrUV, hCpack, hApply⟩ :=
    physicalT3SourceAt_of_explicitComparisonCaps_and_preparedRows_uniformDisc
      S hL hP (d := S.s.val / 2) (η := 1) (gap := gap) (base := 2 * b) (bulkError := 1)
      hd hlo hI hH hcMax hScalar hκ hCdet one_pos C.c₁_pos hPlanar hGap hMOrd hBuv hRate
      hScalarScale hPreflight hComparison C hκ' hρS Cpack hPack hGrowth hCp.le
      zero_le_one hMwind (hRateEq ▸ hRateGap) hρ hDegree
      (fun _ => M) (fun _ => Berr) rReg rChart rResponse KReg
      (fun _ => hM.le) (fun _ => hBerr) (fun E => (hRadii E).1) hChart
      (fun E => (hRadii E).2.2.1) (fun E => (hRadii E).2.2.2.1)
      (fun E => (hRadii E).2.1) (fun _ => hArea)
      (fun E => by simpa only [mul_one] using (hRadii E).2.2.2.2)
  obtain ⟨_, _, _, _, _, _, _, hZero⟩ :=
    physicalT3_nativeSpectrum_of_exactZeroGuards S.P S.H.val S.H.property hG.exactScale hG.exactParameter
  let quartic := 24 * MOrd / C.ρ ^ 4
  let cold β := coefficientRgMovingScale S.Cd S.cd β
  have hCold : Tendsto cold atTop (nhds 0) :=
    firstBulkRate_tendsto_zero S.Cd S.cd S.cd.property
  have hQuarticCold : ∀ᶠ β : ℝ in atTop, quartic * cold β ≤ e₀ :=
    (by simpa only [mul_zero] using (tendsto_const_nhds (x := quartic)).mul hCold :
      Tendsto (fun β => quartic * cold β) atTop (nhds 0)).eventually_le_const he₀
  have hTori : ∀ᶠ β : ℝ in atTop, ∀ ξ : F.K, ∀ n : ℕ,
      ∃ T ∈ (F.D.slice β).tori, n ≤ (T.scale : ℕ) := by
    by_cases hK : F.K.Nonempty
    · filter_upwards [eventually_exists_torus_ge_scale hF.1 hK hF.2.2.2] with β hAt
      exact fun _ => hAt
    · exact Eventually.of_forall fun _ ξ => (hK ⟨ξ.val, ξ.property⟩).elim
  let prefactor := Cdet * Real.exp 1
  let lower := prefactor⁻¹ * (g ^ 2 / 8)
  let upper := 4 * (prefactor * ((A + U) ^ 2 + U) + 1)
  let C₀ := max ‖pair (n := 2) 0 0‖ (max ‖pair (n := 2) 1 1‖
    ‖pair (n := 2) 0 0 * pair 1 1‖) * (2 * A + U)
  let error E := prefactor *
    (Real.exp ((2 + Cscalar) + C₀ + Ccmp E) * ‖(berezin 2).toContinuousLinearMap‖ * Ccmp E)
  let disc E := s8Stopped_commonDisc_of_chartAndTaylorRadii E
    (hrUV E) (hRadii E).1 (hChart E) (lt_min (hChart E) (hRadii E).2.2.1) hKUV (hRadii E).2.2.2.1
  have hDiscPos E : 0 < (disc E).choose := (disc E).choose_spec.choose_spec.1
  refine ⟨lower, upper, (fun E => (disc E).choose), error, ?_, ?_, hDiscPos, ?_⟩
  · dsimp only [lower, prefactor]
    positivity
  · dsimp only [upper, prefactor]
    positivity
  filter_upwards [hNative, hWindows, hRows, hApply, hQuarticCold, hTori]
    with β hNative hWindows hRows hApply hQuarticCold hTori
  by_cases hβ : β ∈ (F.D.slice β).betaRange
  · obtain ⟨Nwin, hWindows⟩ := hWindows hβ
    obtain ⟨Nseed, Nterm, hApply⟩ := hApply hβ
    obtain ⟨N₀, _, hNative⟩ := hNative hβ Nwin
    obtain ⟨hResponse, hRows⟩ := hRows
    obtain ⟨rowSize, hRows⟩ := hRows hβ
    let size E := max (max Nseed (max N₀ Nwin)) (rowSize E)
    let floor E := max (size E) (Nterm E)
    refine ⟨floor, ?_⟩
    intro _ ξ i y sites hy cert hm critical δ T s input hMatch hFinite hZ hShell hPoint hInput hOrd
      ⟨κFlow, ρFlow, flow, hInitial, hCausal, hFlow, hFlowD, hHist, hNormZ, hTrim⟩ D V u gram
    have hw : S8MarkedAt hβ ξ i y sites := hm.trans_lt ENNReal.ofReal_lt_top
    have hWindow : S8NativeWindowsAt hβ ξ i y sites hw Nwin Buv rate := hWindows ξ i y sites hy hw
    have hNativeAt := s8Stopped_nativeComparison_of_selectedFlow_and_windows hm critical hMatch
      ⟨κFlow, ρFlow, flow, hInitial, hCausal, hFlow, hFlowD⟩ hWindow
      (hNative ξ i y sites hy)
    have hMemberResponse (p : S8SelectorPoint S Nwin β)
        (hp : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
          S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤ ENNReal.ofReal δ)
        (hξ : p.ξ = ξ) (hi : p.i = i) (hy : p.y = y) (hsites : p.sites = sites) :
        let Tp := p.toNativeTrajectory hp critical
        ∀ E : Finset CoefficientRgEdge, ∃ Φ : CoefficientRgFiniteSourceFunctional E,
          Φ.ultraviolet = Tp.uvSource ∧ Φ.scaleTerm = Tp.shellSource ∧ Φ.limit = Tp.sourceLimit ∧
          Φ.smallerRadius = rResponse E ∧ Φ.tailConstant = Cscalar := by
      rcases p with ⟨hβ', ξ', i', y', _, sites', L, hL, hN, hShape, G, hUnit, frame, hf, hMember, m, ix⟩
      dsimp only at hξ hi hy hsites
      subst ξ' i' y' sites'
      exact hResponse _ hp critical hMatch hZ hShell hPoint hOrd
    have hResponses := s8Stopped_comparisonResponse_of_nativeWindows hβ ξ i y hy sites hm critical
      hWindow (hTori ξ Nwin) rResponse hMemberResponse
    choose B hUV hShellEq hLimit hRadius hTail using hResponses
    have hRadius' E : rResponse E ≤ (B E).smallerRadius := (hRadius E).ge
    have hReference := PhysicalT3ReferenceHistory.generated (movingNativeChart T.outer) T.compensated
    have hδ : 0 < δ := mul_pos S.Cd.property (Real.exp_pos _)
    have hρpos : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
    have hFn (j : ℕ) : (input j).FiniteAt C.κ C.ρ (s j) :=
      (hInput j).trans_lt ENNReal.ofReal_lt_top
    have hRealMass (j : ℕ) : ((input j).normAt C.κ C.ρ (s j)).toReal ≤ MOrd * δ :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg hMOrd hδ.le) (hInput j)
    have hQuartic := hReference.quartic_le_of_inputNorm C.κ_pos hρpos hMOrd hδ.le hFn hRealMass
    have hInverses := s8Stopped_memberInverse_le_of_support S.P i y
    have hInvA := hInverses.1.trans
      ((mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 16) S.support.property.le).trans hInv)
    have hInvD := hInverses.2.trans hInv
    have hFloor : S.s.val / 2 ≤ (movingNativeChart T.outer).shell.dStar.val :=
      T.movingNativeChart_outer_shell_dStar.ge
    have hExport := hApply ξ i y hy sites hm critical (hZero i y).1 hReference _ hQuartic.1 hQuarticCold
      hQuartic.2 hFloor hInvA hInvD hMatch
      (by
        intro j
        change SourceRGShellBounds T.native j (κ + gap) C.c₁ cPlanar
          (PhysicalT2BulkHistory.shells (movingNativeChart T.outer) T.compensated j)
        rw [hRateEq, T.nativeShells_eq_shells hMatch j]
        exact hShell j)
      (by
        intro j l m z
        change ‖(sourceRGShellPairing T.native
          (PhysicalT2BulkHistory.shells (movingNativeChart T.outer) T.compensated j)).value
            (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + gap) (s j) z ≤
              Cp * (s j) ^ (1 + (l.2.order + m.2.order))
        rw [hRateEq, T.nativeShells_eq_shells hMatch j]
        exact hPoint j l m z)
      (by
        intro j
        change (input j).normAt (κ + gap) C.ρ (s j) ≤ ENNReal.ofReal (MOrd * δ)
        rw [hRateEq]
        exact hInput j)
      hNativeAt hWindow hFinite B size hRadius' (fun E => (hTail E).le) (le_max_left ..)
    have hFiniteSource := hExport (by
      intro E hE Nall p hξ hi hy' hsites hN hp _ rUV hrUV selected h₀ U₀
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hGeo _ _ hEven hExp hBal hRead hUVSeed hVac
      have hRowSize : rowSize E ≤ p.T.scale := (le_max_right ..).trans hN
      rcases p with ⟨hβ', ξ', i', y', _, sites', Lt, hLt, hNall, hShape, G, hUnit, frame, hf, hMember, m, ix⟩
      dsimp only at hξ hi hy' hsites
      subst ξ' i' sites'
      have hyEq := eq_of_heq hy'
      subst y
      exact (hRows E hE _ hRowSize hp critical (B E) rUV hrUV hMatch hZ hShell hPoint hOrd hInput
        flow (by norm_num [criticalHistoryExponent]) hFlowD hHist hNormZ hFlow hTrim
        selected hGeo hEven hExp h₀ U₀ hBal hRead hUVSeed hVac (hUV E) (hShellEq E) c hcCap).2.2)
    have hSize : N₀ ≤ floor ∅ :=
      ((le_max_left N₀ Nwin).trans ((le_max_right Nseed _).trans (le_max_left ..))).trans
        (le_max_left ..)
    let R := packet10_stoppedNativeReadout_of_nativeComparison hm critical hNativeAt
      (fun E => (disc E).choose) error floor hDiscPos hSize B hUV (fun E j => congrFun (hShellEq E) j)
    refine ⟨R, rfl, rfl, rfl, ?_, ?_, hFiniteSource⟩
    · intro E
      have hSmall : (disc E).choose ≤ min (rChart E) (rResponse E) :=
        (disc E).choose_spec.choose_spec.2.2.2.1
      exact ⟨le_rfl, ((hSmall.trans (min_le_right ..)).trans (hRadius' E)).trans_lt
        (B E).smallerRadius_lt⟩
    have hNorm := hNativeAt.2.2.1
    rw [hmsosCanonicalBulkExponent_eq_of_tunedDispersion (sourceFastSetup (S.P.fast i) y)
      _ R.vacuum (fun k _ => rgDressedFourierDispersion_projection _ k)]
    exact fun Utor hUtor hN => hNorm Utor hUtor (hSize.trans hN)
  · exact ⟨fun _ => 0, fun h => (hβ h).elim⟩

/-- Choose the comparison radius and error profile before temperature.
Retain the disc inclusion and both normalization bounds on the stopped
readout at the support-indexed size floor. -/
theorem s8Stopped_memberReadout_of_uniformComparisonRows_withUniformDisc
    {F : Family} (hF : Admissible F) {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (hW : Nonempty W.weights)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    {a : ℝ} {pressure : {x : ℝ // 0 < x}}
    (hShort : S8SelectedShortCaps S a pressure.val) (hG : S8SelectedReceiverGuards S pressure)
    (hScaleCaps : S8SelectedSourcedPrefixScaleCaps S hL hP pressure)
    (hMarked : S8SelectedPositiveMarkedRadius S) (C : JetFlowConstants)
    (hκS : C.κ ≤ S.κ.val) (hρS : C.ρ ≤ S.ρ) (hρ : 2 ≤ C.ρ)
    {I lo Cp cPlanar MOrd Buv rate BFlow Etrim ci cg : ℝ}
    (hH : 1 ≤ S.H.val) (hI : 1 ≤ I) (hInv : 16 * S.support.val ≤ I)
    (hlo : 0 < lo) (hCp : 0 < Cp) (hPlanar : 0 < cPlanar)
    (hCost : lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar ≤ C.cΓ)
    (hDegree : 50 * Real.sqrt (lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar) ≤ C.ρ)
    (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hMOrd : 0 ≤ MOrd) (hBuv : 0 ≤ Buv) (hRate : 0 < rate)
    (hBFlow : 0 < BFlow) (hEtrim : 0 ≤ Etrim) (hcg : 0 < cg)
    (hPreflight : S8SelectedStoppedPreflightLegacy S hL hP lo hlo)
    (hScalarScale : S.s.val ≤ (s8StoppedScalarSupportScale S.support).val)
    {extBound : ℝ} {hExt : 0 < extBound}
    {hFree : ∀ i : W.weights, pressure.val ≤ freeDimerPressure i.val}
    (hComparison : S8SelectedExplicitComparisonCaps S hL hP pressure hlo
      hExt (zero_lt_one.trans_le C.rho_ge_one) hFree)
    (hNative : S8SelectedNativeComparison S lo I ci cg)
    (hWindows : ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.D.slice β).betaRange), ∃ Nwin : ℕ,
        ∀ (ξ : F.K) (i : W.weights)
          (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
          ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
          ∀ hw : S8MarkedAt hβ ξ i y sites, S8NativeWindowsAt hβ ξ i y sites hw Nwin Buv rate) :
    ∃ (lower upper : ℝ) (radius error : Finset CoefficientRgEdge → ℝ),
      0 < lower ∧ 0 < upper ∧ (∀ E, 0 < radius E) ∧ ∀ᶠ β : ℝ in atTop,
      ∃ floor : Finset CoefficientRgEdge → ℕ,
      ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
      (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
      ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
      let cert := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ
        ξ.val (coefficientRgSlopeMemSlice F.range ξ.property β))
      ∀ (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel cert (S.P.K i)
        S.P.packingSize (S.P.packing i) sites y) S.A S.markDegree 0 ≤
          ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
        (critical : SourceCriticalCoordinates),
      let δ := coefficientRgMovingScale S.Cd S.cd β
      let T : Packet8NativeTrajectoryAt hβ ξ.property i.val δ :=
        ⟨W, S.support.val, S.s, S.b, S.P, i, rfl, sites, S.A, S.ε, y, hm, critical⟩
      let s := infraredScale T.native.shell
      let input := PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated
      T.IsMatched →
      (input 0).FiniteAt S.κ S.ρ (s 0) →
      (∀ j, |T.normalization.z j| ≤ 1 / 192) →
      (∀ j, SourceRGShellBounds T.native j C.κ C.c₁ cPlanar (T.shells j)) →
      (∀ j (l m : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
          jetKernelOneStepLineWeight C.κ (s j) z ≤ Cp * (s j) ^ (1 + (l.2.order + m.2.order))) →
      (∀ j, (input j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal (MOrd * δ)) →
      (∀ j, (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt
        C.κ C.ρ (s j) ≤ ENNReal.ofReal (MOrd * δ)) →
      (∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
        flow.initialInteraction = T.compensated ∧ flow.FlowIsCausal ∧
        flow.UniformBounds BFlow criticalHistoryExponent ∧ flow.dBeta ≤ δ ∧
        T.history = flow.flow.history ∧ T.normalization.Z = flow.referenceNormalization ∧
        (@JetKernel.trim (jetF54SamplingKernel T.native) _ T.compensated T.native.shell 0).normAt
          C.κ C.ρ (s 0) ≤ ENNReal.ofReal (Etrim * δ)) →
      let D := rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter)
      ∃ R : Packet10SectorStoppedNativeReadout T,
        R.error = error ∧ R.size = floor ∧
        (∀ E, radius E ≤ R.radius E ∧ radius E < (R.response E).radius) ∧
        HmsosTunedBulkNormalizationAt hβ (coefficientRgSlopeMemSlice F.range ξ.property β)
          i.val (floor ∅) lower upper (hmsosCanonicalBulkExponent D R.vacuum) ∧
        PhysicalT3SourceAt hβ (coefficientRgSlopeMemSlice F.range ξ.property β) i.val
          D R.vacuum (fun E => (R.response E).limit) R.radius error floor S.H.val := by
  obtain ⟨lower, upper, radius, error, hLower, hUpper, hRadius, hRead⟩ :=
    s8Stopped_memberReadout_of_uniformComparisonRows_withUniformDiscAndVacuum
      hF S hW hL hP hShort hG hScaleCaps hMarked C hκS hρS hρ hH hI hInv hlo hCp hPlanar
      hCost hDegree hC hMOrd hBuv hRate hBFlow hEtrim hcg hPreflight hScalarScale hComparison
      hNative hWindows
  refine ⟨lower, upper, radius, error, hLower, hUpper, hRadius, ?_⟩
  filter_upwards [hRead] with β hRead
  obtain ⟨floor, hAt⟩ := hRead
  refine ⟨floor, ?_⟩
  intro hb ξ i y sites hy cert hm critical δ T s input hMatch hFinite hZ hShell hPoint hInput hOrd
    hFlow D
  obtain ⟨R, hError, hSize, _, hDisc, hNorm, hSource⟩ :=
    hAt hb ξ i y sites hy hm critical hMatch hFinite hZ hShell hPoint hInput hOrd hFlow
  exact ⟨R, hError, hSize, hDisc, hNorm, hSource⟩

end TiltedIsing.Impl.RG.Packet3
