-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.RouteBReferenceFixedPriceRowsSelectedExponent
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceStoppedRemergeShortLagInnerR0Cap

public import TiltedIsing.Impl.RG.RouteBReferenceFixedPriceRowsOnExponent

public import TiltedIsing.Impl.RG.RouteBSelectedScaleBound

public import TiltedIsing.Impl.RG.StoppedRemergeShortLagInnerR0Cap

import all TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChart

public section

open Filter Set

open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 FiniteWindow.TwoRun

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference.GMT17Printed

/-- Trace selection variant of the declaration at `RouteBReferenceFixedPriceRowsSelectedExponent.lean`. -/
theorem packet8RouteBReferenceFixedPriceRowsOn_withExponent_selectedShortLag_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F)
    (q iPrice gPrice : P188.Pos) (C : ℝ) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected := traceShortLagPickV2_1_of_approvedInputs
      hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let P := hSelected.choose
    let S := P.hRun.selection
    let K := Icc (S.s.val / (4 * (1 + S.b*S.s.val))) (1/2)
    let prices := packet8RouteBItem5PricesAt P.hRun.support
      (packet8RouteBEndpointRate P.hRun.support) q iPrice gPrice
    let c₁ := prices.1.val
    let cΓ := prices.2.1.val
    let κ₀ := prices.2.2.val
    let d := packet8RouteBItem5FloorAt P.hRun.support
      (packet8RouteBEndpointRate P.hRun.support) q iPrice gPrice
    ∃ κ ε δ κVac bVac : ℝ,
      0 < κ ∧ κ ≤ κ₀ ∧ 0 < κVac ∧ 8 * Real.sqrt cΓ ≤ bVac ∧ 0 < ε ∧ 0 < δ ∧ δ ≤ ε ∧
      ∃ V : K → RouteBReferenceOrders,
      Packet8AtomicEventuallyOn P (fun A J =>
        ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched
          (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
            (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos) C),
        ∃ i : P.weights.weights × DressedSourceParameter S.s.val S.b,
          let Ac := movingNativeChart (S.P.O i.1 i.2)
          let D := packet7C3SelectedChart S.P i
          Ac = movingNativeChart A.trajectory.outer ∧
          Packet8RouteBItem5CostAt (physicalKernelChart Ac false) c₁ cΓ κ₀ 1 1 1 1 κ d ε ∧
          ∃ hw : packet7InitialRadius D / 2 ∈ K, (V ⟨_, hw⟩).PinnedViaUV D ∧
          ∃ hfin, ∃ E M : ℝ, 0 ≤ M ∧
            let g := J.inverse A.trajectory.quarticLimit
            let X := routeBRestoreInitialOrdinaryQuartic Ac g
              (routeBOrientedTaylorRun Ac 1 g (Classical.choice hd).c (V ⟨_, hw⟩) hfin)
            0 ≤ E ∧ Packet8RouteBReferenceRowsAt X c₁ cΓ 1 E 1 M κ d δ ∧
              ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 → ℓ * E ≤ 1 → ℓ * M ≤ 1 →
              let Z := X.routeBScale ℓ
              Packet8RouteBReferenceRowsAt Z c₁ cΓ 1 1 1 1 κ d δ ∧
              ∀ j, ∃ C : ℝ≥0∞, C < ⊤ ∧
                let s := infraredScale D.shell j
                Env (fun u (a : Item5RelativeSourceSlot 1) =>
                  let p := a.atAnchor u
                  a.weight κVac bVac s s u *
                    ‖Z.toPrimitive.sourcePrepared j p.word p.degree p.legs p.positions‖ₑ) C) := by
  intro ε hε hsmall hSelected P
  have hCap : P.hRun.selection.s.val ≤
      (packet8RouteBReferenceCompactScaleCap P.hRun.support hPrinted).val :=
    packet10_selectedShortLagFamily_scale_le_routeBCompactCap_forTrace hBulk hL hksw hPrinted F hF
  have hWeights : Nonempty P.weights.weights := by
    rw [hSelected.choose_spec.1, s8PreparedWeightSet_exactChart_weights]
    have hDensity : (s8ExactChartDensitySet F hF).Nonempty := by
      unfold s8ExactChartDensitySet
      exact Set.insert_nonempty _ _
    obtain ⟨ρ₀, hρ₀⟩ := hDensity
    have hr := fixedZeroExactChartRadius_pos _ (s8ExactChartDensitySet_compact F hF)
    exact ⟨⟨_, ⟨(⟨ρ₀, hρ₀⟩, ⟨0, Metric.mem_closedBall_self hr.le⟩), rfl⟩⟩⟩
  have hCurv := packet10_selectedShortLagFamily_scale_le_routeBCurvatureCap_forTrace
    hBulk hL hksw hPrinted F hF
  have hCurv' : P.hRun.selection.s.val ≤
      (routeB_curvatureShells_on_compactNativeCharts P.hRun.support.val P.hRun.support.property).choose_spec.choose := by
    simpa only [packet8RouteBCurvatureScaleCap] using hCurv
  have hScale := routeB_selectedScale_half_le_one P.hRun.selection.P hWeights
  exact packet8RouteBReferenceRowsOn_withExponent_of_fixedPreselectionPrices P hPrinted
    hSelected.choose_spec.2.2.2.2.1 hCap hWeights q iPrice gPrice hCurv' hScale C

end TiltedIsing.Impl.RG.Weak51
