-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCalibrationReceivingPrices
public import TiltedIsing.Impl.RG.AtomicCovarianceOn
import TiltedIsing.Impl.RG.RouteBReferenceShortLagDensity
import TiltedIsing.Impl.RG.RouteBUniformItem5SelectedCost

/-! # Finite-unit and predecessor bounds on the stopped calibration chart -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 Packet3.Item5PrescribedExpansion TiltedIsing.Impl.Reference
open scoped BigOperators

/-- The compact stopped chart satisfies the finite-unit and predecessor bounds at
the fixed receiving prices supplied by the unit-degree certificate. -/
theorem packet9RouteB_calibrationStoppedChartBounds_of_receivingPrices
    (F : Family) (hF : Admissible F)
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (κ rate τ b δ₀ B₀ CU c₁ cΓ : ℝ)
    (hPrices : ∀ AD : AdaptedInfraredCutoffData,
      (∑ wa : Fin 2 × Fin 2, ‖(physicalKernelChart AD false).unitJet wa.1 wa.2‖) ≤
        16 * P.hRun.support.val →
      rate + 12 * τ ≤ κ ∧ (rate + τ) * Real.sqrt (Real.sqrt 2) ≤ κ ∧
      Item5FiniteUnitBound (physicalKernelChart AD false) κ 1 1 1 1 c₁ cΓ 1
        rate τ b (2 * b) δ₀ CU ∧
      ∀ m : ℕ, ∃ E ET S ST : ℝ, 0 ≤ S ∧ 0 ≤ ST ∧
        Item5CommonPredecessorBounds (physicalKernelChart AD false) κ 1 1 1 1 c₁ cΓ 1
          rate τ b δ₀ B₀ m E ET S ST) :
    Packet8AtomicEventuallyOn P (fun A _ =>
      ∃ i : P.weights.weights × DressedSourceParameter P.hRun.selection.s.val P.hRun.selection.b,
        movingNativeChart A.trajectory.outer = movingNativeChart (P.hRun.selection.P.O i.1 i.2) ∧
        rate + 12 * τ ≤ κ ∧ (rate + τ) * Real.sqrt (Real.sqrt 2) ≤ κ ∧
        Item5FiniteUnitBound (physicalKernelChart (movingNativeChart A.trajectory.outer) false)
          κ 1 1 1 1 c₁ cΓ 1 rate τ b (2 * b) δ₀ CU ∧
        ∀ m : ℕ, ∃ E ET S ST : ℝ, 0 ≤ S ∧ 0 ≤ ST ∧
          Item5CommonPredecessorBounds
            (physicalKernelChart (movingNativeChart A.trajectory.outer) false)
            κ 1 1 1 1 c₁ cΓ 1 rate τ b δ₀ B₀ m E ET S ST) := by
  filter_upwards [routeBSelected_outer_mem_compact_on_stoppedTrace P] with β₀ hChart
  intro hbase β hβ hb x y hx
  obtain ⟨i, hi⟩ := hChart hbase β hβ hb x y hx
  refine ⟨i, hi, hPrices _ ?_⟩
  rw [hi]
  exact packet8RouteB_unitJetSum_le_of_member P.hRun.selection.P i.1 i.2

end TiltedIsing.Impl.RG.Weak51
