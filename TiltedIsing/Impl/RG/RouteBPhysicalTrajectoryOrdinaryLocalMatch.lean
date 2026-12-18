-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryLocalRows
public import TiltedIsing.Impl.RG.RouteBReferenceQuadraticReceiverMatch
public import TiltedIsing.Impl.RG.RouteBReferenceGroupedCutQuartic
import TiltedIsing.Impl.RG.RouteBReferencePreparedExterior
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Local reads of the prepared ordinary table

The prepared table has the local read of the table divided by the outgoing divisor, plus the
kinetic subtraction, which at degree two is the negative of the kinetic contacts. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The local read of a prepared table in receiving degree two. -/
theorem ordPrepared_localTwo (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (W : SelectedPlaneWords)
    (α : Fin 2 → Bool × Bool) (μ : Slots 2 0 → Plane)
    (C : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2) → ℂ)
    (hm : ∀ (β : ReceiverLegs 2) a b, Integrable (fun x => ‖x a - x b‖)
      (W 2 0 β Fin.elim0).variation)
    (hRaw : receiverLocalAction D W Fin.elim0 α μ =
      ∑ l, C l * packet9RouteB_quadraticContactTest D α μ l) :
    receiverLocalAction D (prepared D g j W) Fin.elim0 α μ =
      (nativeDivisor D g j)⁻¹ * ∑ l, C l * packet9RouteB_quadraticContactTest D α μ l -
        ∑ l, nativePositionKineticContacts D g j 0 (.inl l) *
          packet9RouteB_quadraticContactTest D α μ l := by
  let K := selectedP180KineticSubtraction D g j
  have hPrep : receiverLocalAction D (prepared D g j W) Fin.elim0 α μ =
      (nativeDivisor D g j)⁻¹ * receiverLocalAction D W Fin.elim0 α μ +
        receiverLocalAction D K Fin.elim0 α μ := by
    have hEval (β : ReceiverLegs 2) (q : Slots 2 0 → Plane) :=
      packet9RouteB_preparedReceiverLocal_eq D g j W β Fin.elim0 q (hm β)
    unfold receiverLocalAction receiverAlt
    simp_rw [hEval, Nat.reduceDiv, pow_one, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    apply congrArg₂ (fun a b : ℂ => a + b)
    · refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun β _ => ?_
      ring
    · rfl
  rw [hPrep, hRaw, packet9RouteB_kineticSubtractionLocal_eq_quadraticContacts]
  simp only [packet9RouteB_quadraticContactTest]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
