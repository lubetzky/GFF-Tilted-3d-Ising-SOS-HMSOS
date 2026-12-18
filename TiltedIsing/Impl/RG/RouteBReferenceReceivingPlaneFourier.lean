-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOccurrenceFourier
public import TiltedIsing.Impl.RG.SelectedOrdinaryKineticContact
import TiltedIsing.Impl.Reference.W4B1OrdinarySector

/-! # Signed plane Fourier readout after Route B receiving normalization -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- At every receiving shell the prepared plane symbol is the normalized
untrimmed symbol plus the signed ordinary kinetic contact. The contact
vanishes in every positive source sector. -/
theorem packet9RouteBReference_preparedPlaneLeaf_eq
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (V : SelectedPlaneWords) {f m : ℕ}
    (β : ReceiverLegs f) (col : Fin m → Fin 3) (p : Slots f m → Plane)
    [IsFiniteMeasure (V f m β col).variation] :
    receiverLeaf D (prepared D g j V f m β col) (selectedPlaneDirections ∘ β) p =
      (1 + nativeStepRatio D g j)⁻¹ ^ (f / 2) *
        receiverLeaf D (V f m β col) (selectedPlaneDirections ∘ β) p +
      receiverLeaf D (selectedP180KineticSubtraction D g j f m β col)
        (selectedPlaneDirections ∘ β) p := by
  classical
  let c := (1 + nativeStepRatio D g j)⁻¹ ^ (f / 2)
  let K := selectedP180KineticSubtraction D g j f m β col
  let μ := V f m β col
  have hPrep : prepared D g j V f m β col = c • μ + K := by
    simp [K, selectedP180KineticSubtraction, prepared, c, μ, sub_eq_add_neg]
  have hK : IsFiniteMeasure K.variation := by
    rcases f with _ | _ | _ | f <;> cases m <;>
      simp only [K, selectedP180KineticSubtraction, prepared, smul_zero, zero_sub,
        neg_zero, VectorMeasure.variation_neg, VectorMeasure.variation_zero] <;> infer_instance
  let F := planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0)
    (packet7C3Parameters D) (packet7C3PositionScale_pos D) p
  have hF : Measurable F := measurable_planeLeafPhase _ _ _
  have hBound (x) : ‖F x‖ ≤ 1 :=
    (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0)
      (packet7C3Parameters D) (packet7C3PositionScale_pos D) p x).le
  haveI : IsFiniteMeasure (c • μ).variation := by
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hI (ν : VM f m) [IsFiniteMeasure ν.variation] : ν.Integrable F :=
    Integrable.of_bound (C := 1) hF.aestronglyMeasurable
      (Filter.Eventually.of_forall hBound)
  rw [hPrep]
  unfold receiverLeaf planeLeafSymbolTerm planeLeafReadout
  rw [VectorMeasure.integral_add_vectorMeasure (hI _) (@hI _ hK),
    integral_complex_smul_vectorMeasure μ c F hF hBound]
  ring

/-- At positive source order the prepared plane Fourier sum has the
same routed terms as the setwise successor, with one common divisor. -/
theorem packet9RouteBReference_preparedSourced_hasSum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (V : SelectedPlaneWords) {f m : ℕ} (hm : 0 < m)
    (β : ReceiverLegs f) (col : Fin m → Fin 3) (p : Slots f m → Plane)
    [IsFiniteMeasure (V f m β col).variation]
    {ι : Type*} (F : ι → ℂ)
    (hSum : HasSum F (receiverLeaf D (V f m β col) (selectedPlaneDirections ∘ β) p)) :
    HasSum (fun d => (1 + nativeStepRatio D g j)⁻¹ ^ (f / 2) * F d)
      (receiverLeaf D (prepared D g j V f m β col) (selectedPlaneDirections ∘ β) p) := by
  have hK : selectedP180KineticSubtraction D g j f m β col = 0 := by
    rcases m with _ | m
    · omega
    · rcases f with _ | _ | _ | f <;> simp [selectedP180KineticSubtraction, prepared]
  rw [packet9RouteBReference_preparedPlaneLeaf_eq, hK]
  have hZero : receiverLeaf D (0 : VM f m) (selectedPlaneDirections ∘ β) p = 0 := by
    simp [receiverLeaf, planeLeafSymbolTerm, planeLeafReadout]
  rw [hZero, add_zero]
  exact hSum.mul_left _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
