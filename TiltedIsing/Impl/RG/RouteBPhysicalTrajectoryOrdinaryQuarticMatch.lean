-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryLocalMatch
import TiltedIsing.Impl.RG.RouteBReferencePreparedExterior
import all TiltedIsing.Impl.RG.RouteBReferenceQuarticContactRead
import all TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedQuarticContact
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Quartic local reads of the prepared ordinary table

At receiving degree four the kinetic subtraction vanishes, preparation divides the local read
by the square of the outgoing divisor, and only the canonical quartic contact is nonzero. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The local read of a prepared table in receiving degree four. -/
theorem ordPrepared_localFour (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (W : SelectedPlaneWords)
    (α : Fin 4 → Bool × Bool) (μ : Slots 4 0 → Plane)
    (hm : ∀ (β : ReceiverLegs 4) a b, Integrable (fun x => ‖x a - x b‖)
      (W 4 0 β Fin.elim0).variation) :
    receiverLocalAction D (prepared D g j W) Fin.elim0 α μ =
      (nativeDivisor D g j)⁻¹ ^ 2 * receiverLocalAction D W Fin.elim0 α μ := by
  have hEval (β : ReceiverLegs 4) (q : Slots 4 0 → Plane) :
      receiverLocal D (selectedPlaneDirections ∘ β) (prepared D g j W 4 0 β Fin.elim0) q =
        (nativeDivisor D g j)⁻¹ ^ 2 *
          receiverLocal D (selectedPlaneDirections ∘ β) (W 4 0 β Fin.elim0) q := by
    rw [packet9RouteB_preparedReceiverLocal_eq D g j W β Fin.elim0 q (hm β)]
    have hK : selectedP180KineticSubtraction D g j 4 0 β Fin.elim0 = 0 := by
      simp [selectedP180KineticSubtraction, prepared] <;> (ext E hE; simp)
    rw [hK]
    simp [receiverLocal, planeTrimLocal]
  unfold receiverLocalAction receiverAlt
  simp_rw [hEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun β _ => ?_
  ring

/-- Only the canonical quartic label survives the colour alternation, with its orientation. -/
theorem ordLocalRows_four_eq (D : AdaptedInfraredCutoffData) (α : Fin 4 → Bool × Bool)
    (μ : Slots 4 0 → Plane) (a : (Fin 4 → Bool × Bool) → ℂ) (c C4 : ℂ)
    (ha : ∀ β, a β = if β = nativePositionLocalQuarticColors then c * C4 else 0) :
    ∑ β : Fin 4 → Bool × Bool, a β *
      ∑ π : Equiv.Perm (Fin 4), (π.sign : ℂ) *
        ((if β = α ∘ π then (1 : ℂ) else 0) *
          ∏ k : Fin 4, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
            (μ (.inl (π k))) []) =
    c * (nativePositionQuarticContactSign α nativePositionLocalQuarticColors * C4) := by
  classical
  rw [Finset.sum_eq_single nativePositionLocalQuarticColors]
  · rw [ha, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    have hprod : ∀ π : Equiv.Perm (Fin 4), (∏ k : Fin 4, planeDerivFactor (packet7C3Parameters D)
        (packet7C3PositionScale_pos D) (μ (.inl (π k))) []) = 1 := by
      intro π
      simp [planeDerivFactor]
    simp_rw [hprod, mul_one]
    have h := quarticAlternatingIndicator α nativePositionLocalQuarticColors
    have h1 : (∑ π : Equiv.Perm (Fin 4), (π.sign : ℂ) *
        (if nativePositionLocalQuarticColors = α ∘ π then (1 : ℂ) else 0)) =
        ∑ σ : Equiv.Perm (Fin 4), if nativePositionLocalQuarticColors = α ∘ σ then (σ.sign : ℂ) else 0 :=
      Finset.sum_congr rfl fun π _ => by split_ifs <;> simp
    have h2 : nativePositionQuarticContactSign nativePositionLocalQuarticColors
        nativePositionLocalQuarticColors = 1 := by
      have := quarticOrientation_of_perm (1 : Equiv.Perm (Fin 4))
      simpa using this
    rw [h1, h, h2]
    ring
  · intro β _ hβ
    rw [ha, ite_eq_right_iff.mpr (fun h => absurd h hβ), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
