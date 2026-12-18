-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
import TiltedIsing.Impl.Reference.PlaneTrimLabel

/-! # Outgoing field normalization on the ordinary receiver -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem receiverLeaf_complex_smul
    {f : ℕ} (D : AdaptedInfraredCutoffData) (U : VM f 0) (a : ℂ)
    (d : Fin f → List (Fin 2)) (q : Slots f 0 → Plane) :
    receiverLeaf D (a • U) d q = a * receiverLeaf D U d q := by
  let : IsFiniteMeasure U.variation := complexMeasure_isFiniteMeasure_variation U
  exact planeLeafSymbolTerm_smul (packet7C3Parameters D) (packet7C3PositionScale_pos D) U a d q

/-- A native ordinary trim column at the outgoing divisor reads the
Taylor-subtracted receiver with exactly one field normalization. -/
theorem packet9RouteB_receiver_normalizedTrim_sum
    {f : ℕ} {d : Fin f → List (Fin 2)} (D : AdaptedInfraredCutoffData)
    (ζ : ℂ) (t : NativePositionTrim f 0 d) (U : VM f 0)
    (hm : ∀ a b, Integrable (fun x : Pos f 0 => ‖x a - x b‖ ^ 2) U.variation)
    (q : Slots f 0 → Plane) (hq : ∑ a, q a = 0) :
    (∑ b : t.Branch, receiverLeaf D
      (nativePositionTrimFamily (fun _ : Unit => t) nativePositionTrimGeometryP ζ (fun _ => U) ⟨(),b⟩)
      (t.directions b) q) =
      ζ⁻¹ ^ (f/2) * (receiverLeaf D U d q - receiverLocal D d U q) := by
  let : IsFiniteMeasure U.variation := complexMeasure_isFiniteMeasure_variation U
  simp only [nativePositionTrimFamily, receiverLeaf_complex_smul, ← Finset.mul_sum]
  rw [receiverTrim_leaf D t U hm q hq]

/-- Store the grouped prepared ordinary track in the units of the 
state. The kinetic Dirac is restored before undoing field normalization.
The positive source orders are the prescribed unprepared measures. -/
@[expose] noncomputable def packet9RouteB_storeOrdinaryOfPrepared
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (A : ∀ f, ReceiverLegs f → VM f 0) (V : SelectedPlaneWords) : SelectedPlaneWords :=
  fun f m => match m with
    | 0 => fun β col => (1 + nativeStepRatio D g j)^ (f/2) •
        (A f β - prepared D g j 0 f 0 β col)
    | m+1 => V f (m+1)

/-- Preparing the stored ordinary component returns exactly its grouped
native word, including in the degree-two kinetic fibre. -/
theorem packet9RouteB_prepared_storeOrdinaryOfPrepared
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hζ : 1 + nativeStepRatio D g j ≠ 0)
    (A : ∀ f, ReceiverLegs f → VM f 0) (V : SelectedPlaneWords)
    (f : ℕ) (β : ReceiverLegs f) (col : Fin 0 → Fin 3) :
    prepared D g j (packet9RouteB_storeOrdinaryOfPrepared D g j A V) f 0 β col = A f β := by
  let ζ : ℂ := 1 + nativeStepRatio D g j
  have hScale : ζ⁻¹ ^ (f/2) * ζ ^ (f/2) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hζ, one_pow]
  simp only [prepared, packet9RouteB_storeOrdinaryOfPrepared, Pi.zero_apply, smul_zero, zero_sub]
  change (ζ⁻¹ ^ (f/2)) • ((ζ ^ (f/2)) • _) - _ = _
  rw [smul_smul, hScale, one_smul, sub_neg_eq_add, add_sub_cancel_right]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
