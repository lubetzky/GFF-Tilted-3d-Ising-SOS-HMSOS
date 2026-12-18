-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.RouteBCalibrationStoppedAdmissionAtPrices
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceRouteBCalibrationCanonicalDifference
public import TiltedIsing.Impl.V2.TraceRouteBCalibrationCanonicalPhysicalAdmission
public import TiltedIsing.Impl.V2.TraceRouteBCalibrationStoppedReferenceAdmission

public import TiltedIsing.Impl.RG.RouteBCalibrationReceivingPrices

public import TiltedIsing.Impl.RG.RouteBCalibrationStoppedReferenceAdmission

public import TiltedIsing.Impl.RG.RouteBCalibrationCanonicalDifference

import TiltedIsing.Impl.RG.RouteBCalibrationCanonicalPhysicalAdmission

import TiltedIsing.Impl.RG.RouteBCalibrationCommonActivity

import TiltedIsing.Impl.RG.RouteBCalibrationPointwiseAdmission

import TiltedIsing.Impl.RG.RouteBCalibrationStoppedChartBounds

import all TiltedIsing.Impl.RG.AtomicCovarianceOn

import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Set Dimers Packet3 Packet3.Item5PrescribedExpansion FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference.GMT17Printed

open scoped BigOperators ENNReal

/-- Trace selection variant of the declaration at `RouteBCalibrationStoppedAdmissionAtPrices.lean`. -/
theorem packet9RouteB_calibrationStoppedAdmissionAtPrices_of_shortLag_forTrace
    (F : Family) (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hSelected : P = (traceShortLagPickV2_1_of_approvedInputs
      hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall).choose) :
    ∃ (C : JetFlowConstants) (p : P188.Pos × P188.Pos × P188.Pos),
      p = packet8RouteBItem5PricesAt P.hRun.support (packet8RouteBEndpointRate P.hRun.support)
        ⟨C.κ, C.κ_pos⟩ ⟨C.c₁, C.c₁_pos⟩ ⟨C.cΓ, C.cΓ_pos⟩ ∧
      ∃ κ rate τ b δ₀ B₀ CU : ℝ,
        0 < κ ∧ κ ≤ p.2.2.val ∧ 1 ≤ b ∧ 1 ≤ B₀ ∧ 0 < δ₀ ∧
        0 < rate ∧ rate ≤ physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors.choose ∧
        0 ≤ τ ∧ 4 * (Real.sqrt p.2.1.val / b) ≤ 9 / 100 ∧
        ∀ δRec : ℝ, 0 < δRec → ∀ Cd : ℝ,
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ min δ₀ δRec ∧ Packet8AtomicEventuallyOn P (fun A J =>
          ∃ i : P.weights.weights × DressedSourceParameter P.hRun.selection.s.val P.hRun.selection.b,
            movingNativeChart A.trajectory.outer = movingNativeChart (P.hRun.selection.P.O i.1 i.2) ∧
            rate + 12 * τ ≤ κ ∧ (rate + τ) * Real.sqrt (Real.sqrt 2) ≤ κ ∧
            Item5FiniteUnitBound (physicalKernelChart (movingNativeChart A.trajectory.outer) false) κ 1 1 1 1 p.1.val p.2.1.val 1 rate τ b (2 * b) δ₀ CU ∧
            (∀ m, ∃ E ET S ST : ℝ, 0 ≤ S ∧ 0 ≤ ST ∧
              Item5CommonPredecessorBounds (physicalKernelChart (movingNativeChart A.trajectory.outer) false) κ 1 1 1 1 p.1.val p.2.1.val 1 rate τ b δ₀ B₀ m E ET S ST) ∧
            ∀ (S : Packet8NativeSelectedDensityAt A.matched
              (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse (packet8_stoppedReference_of_packet5On P).ρ (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos) Cd),
              ∃ V : RouteBReferenceOrders, V.PinnedViaUV A.trajectory.native ∧
              ∃ hfin : ∀ f m hf χ α, (∑' r, (((J.inverse A.trajectory.quarticLimit : ℂ) /
                (packet7C3Parameters (physicalNativeShellChart (movingNativeChart A.trajectory.outer))).discriminant)^r •
                V f m hf χ α r).variation univ) ≠ ⊤,
                ∃ yScale pScale : ℝ, 0 < yScale ∧ 0 < pScale ∧
                  (∀ ell : ℝ, 0 < ell → ell ≤ yScale → ∀ j,
                    ((packet8NativeRunYPhysical A.trajectory).withoutLocalMass.routeBAllOrderScale ell).Admissible κ (2 * b) 1 1 1 1 p.1.val p.2.1.val 1 δ 0 j) ∧
                  (∀ ell : ℝ, 0 < ell → ell ≤ pScale → ∀ j,
                    ((packet9RouteBReferenceAllOrderRun (movingNativeChart A.trajectory.outer) 1 (J.inverse A.trajectory.quarticLimit) S.c V hfin).routeBAllOrderScale
                      ell).Admissible κ (2 * b) 1 1 1 1 p.1.val p.2.1.val 1 δ 0 j) ∧
                  ∀ ell : ℝ, 0 < ell →
                    ((routeBRestoreInitialOrdinaryQuartic (movingNativeChart A.trajectory.outer)
                      (J.inverse A.trajectory.quarticLimit)
                      (routeBOrientedTaylorRun (movingNativeChart A.trajectory.outer) 1
                        (J.inverse A.trajectory.quarticLimit) S.c V hfin)).routeBScale ell).Admissible κ (2 * b) 1 1 1 1 p.1.val p.2.1.val 1 δ 0 0 →
                    ((packet8NativeRunYPhysical A.trajectory).withoutLocalMass.routeBScale ell).Admissible κ (2 * b) 1 1 1 1 p.1.val p.2.1.val 1 δ 0 0 →
                    ∃ Q, Packet8RouteBDifferenceAt ((routeBRestoreInitialOrdinaryQuartic (movingNativeChart A.trajectory.outer)
                      (J.inverse A.trajectory.quarticLimit)
                      (routeBOrientedTaylorRun (movingNativeChart A.trajectory.outer) 1
                        (J.inverse A.trajectory.quarticLimit) S.c V hfin)).routeBScale ell) ((packet8NativeRunYPhysical A.trajectory).withoutLocalMass.routeBScale ell) p.1.val p.2.1.val 1 κ (2 * b) Q) := by
  have hCanonicalPhysical := packet9RouteB_projectedPhysicalAdmissionOn_of_shortLag_forTrace
    hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall
  dsimp only at hCanonicalPhysical
  rw [← hSelected] at hCanonicalPhysical
  obtain ⟨C, hDegree, hPhysical⟩ := hCanonicalPhysical
  let sp := P.hRun.support
  let q : P188.Pos := ⟨C.κ, C.κ_pos⟩
  let i : P188.Pos := ⟨C.c₁, C.c₁_pos⟩
  let gPrice : P188.Pos := ⟨C.cΓ, C.cΓ_pos⟩
  let p := packet8RouteBItem5PricesAt sp (packet8RouteBEndpointRate sp) q i gPrice
  obtain ⟨κ, rate, τ, b, δ₀, B₀, CU, hκ, hκle, _, hWide, hb, hB₀, _, hδ₀, _,
    hrate, hrateMax, hτ, hGramDegree, _, hPrices⟩ :=
    packet9RouteB_calibrationReceivingPrices_of_unitDegree sp (packet8RouteBEndpointRate sp)
      q i gPrice hDegree
  refine ⟨C, p, rfl, κ, rate, τ, b, δ₀, B₀, CU, hκ, hκle, hb, hB₀, hδ₀, hrate, hrateMax,
    hτ, hGramDegree, ?_⟩
  intro δRec hδRec Cd
  have hbWide : 0 < 2 * b := mul_pos (by norm_num) (zero_lt_one.trans_le hb)
  have hCanonicalReference :=
    @packet9RouteB_calibrationReferenceAdmissionOn_of_shortLag_forTrace
      F hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall C κ (2 * b)
  dsimp only at hCanonicalReference
  rw [← hSelected] at hCanonicalReference
  have referenceAdmission (cap : ℝ) (hcap : 0 < cap) :=
    @hCanonicalReference cap hκ hκle hbWide hcap
  have physicalAdmission (δ : ℝ) (hδ : 0 < δ) :=
    hPhysical hκ.le hκle hbWide hWide hδ
  have hCanonicalDifference :=
    @packet9RouteB_calibrationDifferenceOn_of_shortLag_forTrace
      F hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall C Cd κ (2 * b)
  dsimp only at hCanonicalDifference
  rw [← hSelected] at hCanonicalDifference
  have difference (δ : ℝ) (hδ : 0 < δ) :=
    @hCanonicalDifference δ hκ.le hκle hbWide.le hδ.le
  obtain ⟨δ, hδ, hδle, hReferenceAt, hPhysicalAt, hDifferenceAt⟩ :=
    packet9RouteB_calibrationCommonActivity_of_stoppedEstimates F hF P _ _ _ δ₀ δRec
      hδ₀ hδRec referenceAdmission physicalAdmission difference
  have hChartAt := packet9RouteB_calibrationStoppedChartBounds_of_receivingPrices
    F hF P κ rate τ b δ₀ B₀ CU p.1.val p.2.1.val (fun AD hJet => by
      obtain ⟨hSpace, hGram, _, hUnit, hPred⟩ := hPrices AD hJet
      exact ⟨hSpace, hGram, hUnit, hPred⟩)
  refine ⟨δ, hδ, hδle, ?_⟩
  filter_upwards [hChartAt, hReferenceAt, hPhysicalAt, hDifferenceAt]
    with β₀ hChart hRef hPhys hDiff
  intro hbase β hβ hbβ x y hx
  obtain ⟨member, hMember, hSpace, hGram, hUnit, hPred⟩ := hChart hbase β hβ hbβ x y hx
  refine ⟨member, hMember, hSpace, hGram, hUnit, hPred, ?_⟩
  intro S
  obtain ⟨_, _, hReferenceAtDensity⟩ := hRef hbase β hβ hbβ x y hx
  exact packet9RouteB_pointwiseAdmissions_of_reference_physical_difference
    _ _ S.c _ κ (2 * b) p.1.val p.2.1.val δ
    (hReferenceAtDensity S) (hPhys hbase β hβ hbβ x y hx S)
    (hDiff hbase β hβ hbβ x y hx S 1)

end TiltedIsing.Impl.RG.Weak51
