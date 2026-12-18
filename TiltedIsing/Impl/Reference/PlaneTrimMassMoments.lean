-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMassMoments
import Mathlib.Tactic

/-! # Trim moment hypotheses from a labelled plane mass -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- A finite incoming Steiner mass for every positive-degree label supplies the finite variation and
the first and second pair-displacement moments required by the plane trim identity. -/
theorem planeTrimMoments_of_scaledSteinerMass {I : Type*} (deg : I → ℕ)
    (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (κ r : ℝ) (hκ : 0 ≤ κ) (hr : 0 < r) (hdeg : ∀ ℓ, 0 < deg ℓ)
    (hMass : ∀ ℓ, ∫⁻ x, referencePlanar_steinerWeight κ (fun i => r • x i)
      ∂(U ℓ).variation < ⊤) :
    (∀ ℓ, IsFiniteMeasure (U ℓ).variation) ∧
    (∀ ℓ (i j : Fin (deg ℓ) ⊕ Fin 0),
      Integrable (fun x => ‖x i - x j‖) (U ℓ).variation) ∧
    (∀ ℓ (i j : Fin (deg ℓ) ⊕ Fin 0),
      Integrable (fun x => ‖x i - x j‖ ^ 2) (U ℓ).variation) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ
    letI nonemptyDegree : Nonempty (Fin (deg ℓ) ⊕ Fin 0) := ⟨Sum.inl ⟨0, hdeg ℓ⟩⟩
    exact ⟨variation_univ_lt_top_of_scaledSteinerMass κ r hκ (U ℓ) (hMass ℓ)⟩
  · intro ℓ i j
    letI nonemptyDegree : Nonempty (Fin (deg ℓ) ⊕ Fin 0) := ⟨Sum.inl ⟨0, hdeg ℓ⟩⟩
    exact integrable_pair_norm_of_scaledSteinerMass κ r hκ hr (U ℓ) (hMass ℓ) i j
  · intro ℓ i j
    letI nonemptyDegree : Nonempty (Fin (deg ℓ) ⊕ Fin 0) := ⟨Sum.inl ⟨0, hdeg ℓ⟩⟩
    exact integrable_pair_sq_of_scaledSteinerMass κ r hκ hr (U ℓ) (hMass ℓ) i j

end TiltedIsing.Impl.Reference.Packet7R1
