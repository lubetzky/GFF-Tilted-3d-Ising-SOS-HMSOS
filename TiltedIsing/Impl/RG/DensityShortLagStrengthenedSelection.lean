-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicDensityShortLagSupply
public import TiltedIsing.Impl.RG.DensityShortLagPreselectionUnitDegree
public import TiltedIsing.Impl.RG.DensityShortLagOrdinaryUVScaleCap

/-! # Short-lag selection retaining the finite-unit degree and ordinary UV ceilings -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Metric Packet3 Set Transfer Weak51.FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Reference.GMT17Printed

/-- Fix both additional guards before selecting the member, and retain the
original short-lag conclusions on the same member and causal constants. -/
theorem packet8_shortLagSelected_of_approvedInputs_withUnitDegreeAndOrdinaryUV
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ P : Packet10SectorLawStoppedProducerInputsForP8On F hF,
      P.weights = s8PreparedWeightSet_exactChart F hF ∧ P.hRun.cutoff = 0 ∧
      P.hRun.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap P.hRun.support hPrinted).val ∧
      P.hRun.selection.s.val ≤
        (selectedNativeReceivingVacua_of_proposition10 P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      Packet8AtomicQuarticOn P ∧ Packet8AtomicCorrectedOn P ∧
      (Packet8AtomicEventuallyOn P (fun A _ => Nonempty (CoefficientRgBulkSourceResponseData
        ((P.pressureChart _ A.stopped _ _ _ _).data.law A.point.val A.point.property)))) ∧
      Packet9SelectedNativeSourceShellByEdgeSetOn P ∧
      P.hRun.selection.s.val ≤
        (packet8C3OrdinaryHistoryMarkOn_of_uniformFlowBounds_and_proposition10
          P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      (∃ B : ℝ, 0 < B ∧ P188.Along P.hRun.selection (fun d T =>
        ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
          flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta ≤ d ∧
            T.history = flow.flow.history)) ∧
      Packet8C3OrdinaryHistoryMarkOn P ∧
      Packet9SelectedP188SeedFirstClauseOn P ∧
      P.hRun.selection.InitialDensityCalibration ∧
      Packet9SelectedScaleBelowTerminalShellCapOn P hPrinted ε hε hsmall ∧
      Packet8AtomicEventuallyOn P (fun A _ => ∃ B : HmsosCanonicalAnalyticBulkResponse,
        (∀ E, (B.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E)) ∧
        ∀ E j, (B.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j) ∧
      Packet8SelectedCausalFlowCapsAlongWithRunningDisc P.hRun.selection ∧
      P.hRun.selection.s.val ≤ (packet8AtomicDensityShortLagScaleCap P.hRun.support hPrinted).val ∧
      Packet8ShortLagCountedFlowOn P ∧
      P.hRun.selection.s.val ≤ (selectedNativeMovingMarkedMassScale
        P.hRun.support.val P.hRun.support.property hPrinted).val ∧
      P.hRun.selection.s.val ≤ (selectedNativeAllDepthComparison_of_proposition10
        P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      ∃ C : JetFlowConstants,
        packet8RouteBItem5FloorAt P.hRun.support (packet8RouteBEndpointRate P.hRun.support)
          ⟨C.κ, C.κ_pos⟩ ⟨C.c₁, C.c₁_pos⟩ ⟨C.cΓ, C.cΓ_pos⟩ ≤ C.ρ ∧
        P.hRun.selection.CorrectedDensityEnvelope C ∧
        Packet8SelectedCausalFlowCapsAlongWithRunningDisc P.hRun.selection ∧
        P188.Along P.hRun.selection (fun _ T => Packet8SelectedRunningDisc T C) ∧
        (∃ B M K cPlanar Cp : ℝ, 0 < B ∧ 0 < M ∧ 0 < K ∧ 0 < cPlanar ∧ 0 < Cp ∧
          50 * Real.sqrt cPlanar ≤ C.ρ ∧
          P188.Along P.hRun.selection
            (fun _ T => T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)) ∧
        packet8ShortLagPreselectionUnitDegree P.hRun.support
          (packet8RouteBEndpointRate P.hRun.support)
          ⟨C.κ, C.κ_pos⟩ ⟨C.c₁, C.c₁_pos⟩ ⟨C.cΓ, C.cΓ_pos⟩ ≤ C.ρ ∧
        P.hRun.selection.s.val ≤ (packet8ShortLagOrdinaryUVScaleCap P.hRun.support).val := by
  let read := p8YPhysical_memory_eq_unitMatrix_of_projectedOperators_uniform
  let spatialCap : P188.Pos := ⟨read.choose, read.choose_spec.1⟩
  let extraCap (support : P188.Pos) : P188.Pos :=
    let short := packet8AtomicDensityShortLagScaleCap support hPrinted
    let birth := selectedNativeMovingMarkedMassScale support.val support.property hPrinted
    let carry := selectedNativeAllDepthComparison_of_proposition10 support.val support.property hPrinted
    let ordinary := packet8ShortLagOrdinaryUVScaleCap support
    ⟨min short.val (min birth.val (min carry.choose ordinary.val)),
      lt_min short.property (lt_min birth.property (lt_min carry.choose_spec.1 ordinary.property))⟩
  let operatorCap (support : P188.Pos) := (packet8CenteredOperatorReserve_of_support support).choose
  let limited (κCap : P188.Pos) : P188.Pos :=
    ⟨min (κCap.val / 8) spatialCap.val, lt_min (by positivity [κCap.property]) spatialCap.property⟩
  let narrow (support κCap : P188.Pos) :=
    Classical.choice ((packet8CenteredOperatorReserve_of_support support).choose_spec (limited κCap))
  let reserve (support κCap : P188.Pos) :
      Packet8CenteredOperatorReserve support (operatorCap support) κCap :=
    { narrow support κCap with spatial_le :=
        (narrow support κCap).spatial_le.trans ((min_le_left ..).trans (by
          linarith only [κCap.property])) }
  let centeredCap (support : P188.Pos) : P188.Pos :=
    let H := (packet8NativeCenteredShell_along_withScaleCap support).choose_spec.choose_spec
    ⟨H.choose, H.choose_spec.2.2.1⟩
  let combined (support : P188.Pos) : P188.Pos :=
    ⟨min (operatorCap support).val (min (centeredCap support).val (extraCap support).val),
      lt_min (operatorCap support).property (lt_min (centeredCap support).property (extraCap support).property)⟩
  obtain ⟨P, hw, hcut, hrem, hvac, hq, hc, hResponse, hs, hHistoryCap, hUniform, hMark, hMarkSeed,
      hCalibration, hterm, hPrepared, hflow, hcap⟩ :=
    packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndTerminalCapWithSeedAndDegreeFloorAndEnvelope
      hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall combined
      (fun support κCap c₁ cΓ => max (reserve support κCap).degreeFloor.val
        (max (packet8RouteBItem5FloorAt support (packet8RouteBEndpointRate support) κCap c₁ cΓ)
          (packet8ShortLagPreselectionUnitDegree support (packet8RouteBEndpointRate support) κCap c₁ cΓ)))
  obtain ⟨C, B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hGram, hDegree, hAlong, hSeed, hExact, hEnvelope, hDisc⟩ :=
    hflow
  let κCap : P188.Pos := ⟨C.κ, C.κ_pos⟩
  have hJointDegree := (le_max_right ..).trans hDegree
  let R := reserve P.hRun.support κCap
  have hCountedDegree : R.degreeFloor.val ≤ C.ρ := (le_max_left ..).trans hDegree
  have hItem5Degree : packet8RouteBItem5FloorAt P.hRun.support
      (packet8RouteBEndpointRate P.hRun.support) κCap ⟨C.c₁, C.c₁_pos⟩
      ⟨C.cΓ, C.cΓ_pos⟩ ≤ C.ρ := (le_max_left ..).trans hJointDegree
  have hUnitDegree : packet8ShortLagPreselectionUnitDegree P.hRun.support
      (packet8RouteBEndpointRate P.hRun.support) κCap ⟨C.c₁, C.c₁_pos⟩
      ⟨C.cΓ, C.cΓ_pos⟩ ≤ C.ρ := (le_max_right ..).trans hJointDegree
  have hScale : P.hRun.selection.s.val ≤ (operatorCap P.hRun.support).val :=
    hcap.trans (min_le_left ..)
  have hOperators :=
    R.operatorsAlong_of_exactScale hScale hB hM hK hPlanar hCp hGram R.spatial_le hCountedDegree hAlong hExact
  have hGeometry : P188.Along P.hRun.selection fun _ T => ∀ j,
      ‖jetAdaptedMomentumInverse T.native‖ * (4 * infraredScale T.native.shell j) < Real.pi := by
    let hCentered := packet8NativeCenteredShell_along_withScaleCap P.hRun.support
    let cap₀ := hCentered.choose_spec.choose_spec.choose
    have hSmallCap : P.hRun.selection.s.val ≤ cap₀ :=
      hcap.trans ((min_le_right ..).trans (min_le_left ..))
    obtain ⟨_, _, _, _, _, _, _, _, _, hRows⟩ :=
      hCentered.choose_spec.choose_spec.choose_spec.2.2.2 spatialCap.val spatialCap.property
    have hFlow : Packet8SelectedCausalFlowCapsAlong P.hRun.selection :=
      ⟨C, B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hGram, hAlong⟩
    have h := hRows P.hRun.selection hSmallCap hFlow
    unfold P188.Along at h ⊢
    filter_upwards [h] with β hAt
    intro hb ξ i sites j
    exact ((hAt hb ξ i sites).2.2.2 j).1
  have hExtra : P.hRun.selection.s.val ≤ (extraCap P.hRun.support).val :=
    hcap.trans ((min_le_right ..).trans (min_le_right ..))
  have hSmall := hExtra.trans (min_le_right ..)
  have hCarryOrdinary := hSmall.trans (min_le_right ..)
  obtain ⟨Cstep, hStep, hOperators⟩ := hOperators
  obtain ⟨Q, hQ, hCounted⟩ := R.physicalFlowAlong_of_countedEnvelope hScale hB hM hK hPlanar
    hCp hGram ((narrow _ _).spatial_le.trans (min_le_left ..)) hCountedDegree hStep hAlong
    hOperators hGeometry (hSeed R.κ.val R.κ.property R.spatial_le) hEnvelope
    ((narrow _ _).spatial_le.trans (min_le_right ..))
  have hCausal : Packet8SelectedCausalFlowCapsAlongWithRunningDisc P.hRun.selection :=
    ⟨C, B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hGram, hAlong, hDisc⟩
  exact ⟨P, hw, hcut, hrem, hvac, hq, hc, hResponse, hs, hHistoryCap, hUniform, hMark, hMarkSeed,
    hCalibration, hterm, hPrepared, hCausal, hExtra.trans (min_le_left ..),
    ⟨R.κ.val, C.ρ, B, Q, hQ, hCounted⟩, hSmall.trans (min_le_left ..),
    hCarryOrdinary.trans (min_le_left ..), C, hItem5Degree, hEnvelope, hCausal, hDisc,
    ⟨B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hGram, hAlong⟩,
    hUnitDegree, hCarryOrdinary.trans (min_le_right ..)⟩

end TiltedIsing.Impl.RG.Weak51
