-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBUniformItem5Cost

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalUniformPreparation
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import Mathlib.Tactic

/-! # Chart-uniform cost on the selected stopped Route B trajectory -/

public section

open Filter
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51

open Packet3

/-- The four linear slopes of the moving member are bounded by the packet's
support constant. The forward coordinate-map estimate holds throughout
the member's parameter domain. -/
theorem packet8RouteB_unitJetSum_le_of_member
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b)
    (i : W.weights) (y : DressedSourceParameter s.val b) :
    let D := physicalKernelChart (movingNativeChart (P.O i y)) false
    (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ 16 * support := by
  intro D
  let O := P.O i y
  let F := P.fast i
  have hPhysical : S2PhysicalChart F y O := P.chart i y
  have hchart : O.A = dressedSourceAdaptedCoordinateEquiv F.toSmall y := by
    apply ContinuousLinearEquiv.ext
    funext q
    rw [hPhysical.2.2.2.2.1 q]
    change physicalDispersionCoordinateMap
        (dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily
          (F.toSmall.sourceParameter y)) q =
      dressedSourceAdaptedCoordinateMap F.toSmall y q
    rw [show F.toSmall.sourceParameter y = y from Subtype.ext rfl]
    simp [physicalDispersionCoordinateMap, dressedSourceAdaptedCoordinateMap,
      physicalDispersionLinearPlusCLM_apply]
  have hMatrix : (dressedSourceChartControl F.source).matrixBound ≤ support :=
    (le_add_of_nonneg_right (dressedSourcePointEstimate F.source).pointBound_pos.le).trans
      (P.support_eq i).le
  have hSupport : 0 ≤ support :=
    (dressedSourceChartControl F.source).matrixBound_pos.le.trans hMatrix
  have hMap : ‖O.A.toContinuousLinearMap‖ ≤ 2 * support := by
    rw [hchart]
    exact (F.toSmall.adaptedCoordinateEquiv_norm_le y).trans
      (mul_le_mul_of_nonneg_left hMatrix (by norm_num))
  calc
    _ ≤ ∑ _wa : Fin 2 × Fin 2, 4 * support := by
      apply Finset.sum_le_sum
      intro wa _
      change ‖linearDispersion O.shell wa.1 (jetMomentumBasis wa.2)‖ ≤ 4 * support
      have hBasis : ‖jetMomentumBasis wa.2‖ ≤ 1 := by
        have h (k : Fin 2) : ‖jetMomentumBasis k‖ ≤ 1 := by
          fin_cases k <;> simp [jetMomentumBasis, Prod.norm_def]
        exact h wa.2
      rw [adaptedLinearDispersion_norm O]
      refine (momentumNorm_le_sqrt_two_mul_productNorm _).trans ?_
      have hCoord : ‖O.A (jetMomentumBasis wa.2)‖ ≤ 2 * support :=
        (O.A.toContinuousLinearMap.le_opNorm _).trans
          ((mul_le_mul_of_nonneg_right hMap (norm_nonneg _)).trans
            (mul_le_of_le_one_right (by positivity) hBasis))
      exact (mul_le_mul_of_nonneg_left hCoord (Real.sqrt_nonneg _)).trans
        (by have h := mul_le_mul_of_nonneg_right (show Real.sqrt 2 ≤ 2 by norm_num)
              (show 0 ≤ 2 * support by positivity)
            linarith only [h])
    _ = _ := by norm_num [Fintype.card_prod] <;> ring

/-- The exact stopped trajectory inherits the forward coordinate-map bound
of the fixed member. Consequently H₁ holds at one activity threshold
and one pair of input weights before the cold cutoff. -/
theorem packet8RouteBItem5CostOn_selected
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    {c₁ cΓ κ₀ ρ Cend Cz Cs : ℝ} (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hκ₀ : 0 < κ₀)
    (hρ : 0 < ρ) (hE : 0 < Cend) (hz : 0 ≤ Cz) (hs : 0 < Cs) :
    ∃ k b ε : ℝ, 0 < ε ∧ Packet8AtomicEventuallyOn P (fun A _ =>
      Packet8RouteBItem5CostAt (physicalKernelChart (movingNativeChart A.trajectory.outer) false)
        c₁ cΓ κ₀ ρ Cend Cz Cs k b ε) := by
  have hUjet : 0 ≤ 16 * P.hRun.support.val := by positivity [P.hRun.support.property]
  obtain ⟨k, b, ε, hε, hCost⟩ :=
    packet8RouteBItem5CostAt_of_uniformUnitJet h₁ hΓ hκ₀ hρ hE hz hs hUjet
  refine ⟨k, b, ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop P.hRun.cutoff] with β₀ hCutAt
  intro hbase β hβ hb x y hx
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx
  have hβG : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF Q P.hRun.cutoff).threshold ≤ β :=
    (max_le_max le_rfl hCutAt).trans hβ
  let Aref := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q
    P.hRun.cutoff hβG hb hx
  have hSame : A.trajectory = Aref.trajectory :=
    (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q β₀ hβ hb hx).trans
      (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q P.hRun.cutoff hβG hb hx).symm
  let chart := Q.pressureChart β Aref.stopped hb x y hx
  let w : Q.weights.weights :=
    ⟨chart.data.weights Aref.point.val Aref.point.property, chart.weights_mem Aref.point.val Aref.point.property⟩
  obtain ⟨hStart, sites, hd, hRun⟩ := P.hRun.run_eq β hβG hb x y hx
  let T := P188.run P.hRun.selection β hStart ⟨(x, y), hx⟩ w sites
  have hRun' : Aref.trajectory = (hd ▸ T) :=
    (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q P.hRun.cutoff hβG hb hx).trans hRun
  have hOuter (d : ℝ) (e : coefficientRgMovingScale P.hRun.selection.B.val P.hRun.selection.q.val β = d) :
      (e ▸ T : Packet8NativeTrajectoryAt hb hx w.val d).outer = T.outer := by
    cases e
    rfl
  have hO : A.trajectory.outer = T.outer :=
    (congrArg Packet8NativeTrajectoryAt.outer (hSame.trans hRun')).trans (hOuter _ hd)
  exact hCost (movingNativeChart A.trajectory.outer)
    (by rw [hO]; exact packet8RouteB_unitJetSum_le_of_member P.hRun.selection.P w T.parameter)

end TiltedIsing.Impl.RG.Weak51
