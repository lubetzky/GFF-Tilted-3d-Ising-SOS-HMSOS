-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingNormalization
public import TiltedIsing.Impl.RG.RouteBReferenceContractedRegroup
import all TiltedIsing.Impl.RG.RouteBReferenceReceiverExteriorAverage

/-! # Outgoing native trim under the conserved exterior read -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Every branch of an ordinary trim keeps the same ordered colours.
Summing its exterior reads therefore gives the untrimmed exterior
remainder multiplied by the outgoing field normalization once. -/
theorem packet9RouteB_exterior_normalizedTrim_sum
    {f n : ℕ} {d : Fin n → List (Fin 2)}
    (D : AdaptedInfraredCutoffData) (ζ : ℂ) (t : NativePositionTrim n 0 d)
    (U : VM n 0) (β : ReceiverLegs n) (branch : t.Branch → ReceiverLegs n)
    (hColor : ∀ b k, (branch b k).1 = (β k).1)
    (hm : ∀ a b, Integrable (fun x : Pos n 0 => ‖x a - x b‖ ^ 2) U.variation)
    (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane) (hμ : ∑ k, μ k = 0) :
    (∑ b : t.Branch, packet9RouteB_retainedCutReceiver D α μ (branch b) (t.directions b)
      (nativePositionTrimFamily (fun _ : Unit => t) nativePositionTrimGeometryP ζ (fun _ => U) ⟨(),b⟩)) =
      ζ⁻¹ ^ (f/2) * packet9RouteB_retainedCutReceiver D α μ β d U := by
  classical
  by_cases hn : n = f
  · subst n
    simp only [packet9RouteB_retainedCutReceiver, dite_true, cast_eq]
    have h (b : t.Branch) : (fun k => (branch b k).1) = fun k => (β k).1 := funext (hColor b)
    have hLocal (b : t.Branch) (A : VM f 0) (p : Slots f 0 → Plane) :
        receiverLocal D (t.directions b) A p = 0 :=
      planeTrimLocal_of_keep (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        _ A p (t.irrelevant b)
    simp_rw [receiverAlt_singleWord, h, hLocal, sub_zero]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    let e := Equiv.sumCongr π (Equiv.refl (Fin 0))
    let c : ℂ := (π.sign : ℂ) * (if (fun k => (β k).1) = α ∘ π then 1 else 0)
    have hsum : (∑ b : t.Branch, (π.sign : ℂ) *
        ((if (fun k => (β k).1) = α ∘ π then 1 else 0) *
          receiverLeaf D (nativePositionTrimFamily (fun _ : Unit => t)
            nativePositionTrimGeometryP ζ (fun _ => U) ⟨(),b⟩) (t.directions b) (μ ∘ e))) =
        c * (∑ b : t.Branch, receiverLeaf D
          (nativePositionTrimFamily (fun _ : Unit => t) nativePositionTrimGeometryP ζ (fun _ => U) ⟨(),b⟩)
          (t.directions b) (μ ∘ e)) := by simp only [c, Finset.mul_sum, mul_assoc]
    rw [hsum]
    rw [packet9RouteB_receiver_normalizedTrim_sum D ζ t U hm (μ ∘ e)
      ((Equiv.sum_comp e μ).trans hμ)]
    ring
  · simp [packet9RouteB_retainedCutReceiver, hn]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
