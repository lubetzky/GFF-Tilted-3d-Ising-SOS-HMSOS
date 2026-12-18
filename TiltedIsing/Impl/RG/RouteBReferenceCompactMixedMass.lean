-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactSampledSourceMass

/-! # The mixed sampled mass from the UV coefficient budget -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The sampled fixed-order rows, with the degree and label prices left
outside the position sum. -/
noncomputable def routeBReferenceSampledSourceRows (G : AdaptedInfraredCutoffData)
    (b κ : ℝ) (m : ℕ) (f : ℕ) (hf : 2 ≤ f)
    (W : (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) : ℝ≥0∞ :=
  ∑ χ, ∑ α, ∑' y : RGAnchoredPositionTuple (f+m-1),
    referencePlanar_steinerWeight κ (fun i => rgIntegerDisplacement (y.val i)) *
      ‖routeBReferenceMixedSample G f m hf b (W χ α) y.val‖ₑ

/-- Assemble the mixed sampled rows at the desired field price using
the compact plane bound and the slotwise sampler estimate. -/
theorem routeBReferenceSampledSourceRows_le_of_planeMass
    (G : AdaptedInfraredCutoffData) (b κ η γ : ℝ) (m : ℕ)
    (V : RouteBReferenceOrders)
    (W : ∀ (f : ℕ), 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    {a B L : ℝ} (ha : 0 < a) (hB : 0 < B) :
    let plane (f : ℕ) := ∑' r : ℕ, ENNReal.ofReal (γ^r) *
      (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight η)
        (fun χ α => V f m hf χ α r) else 0)
    (∀ f hf χ α,
      (∑' y : RGAnchoredPositionTuple (f+m-1),
        referencePlanar_steinerWeight κ (fun i => rgIntegerDisplacement (y.val i)) *
          ‖routeBReferenceMixedSample G f m hf b (W f hf χ α) y.val‖ₑ) ≤
        (ENNReal.ofReal (B^(f+m)) * ENNReal.ofReal (L^2)) *
          (∑' r : ℕ, ENNReal.ofReal (γ^r) *
            ∫⁻ u, referencePlanar_steinerWeight η u ∂(V f m hf χ α r).variation)) →
    ∀ C : ℝ≥0∞, (∑' f : ℕ, ENNReal.ofReal ((a*B)^f) * plane f) ≤ C →
      (∑' f : ℕ, ENNReal.ofReal (a^f) *
        if hf : 2 ≤ f then routeBReferenceSampledSourceRows G b κ m f hf (W f hf) else 0) ≤
          (ENNReal.ofReal (B^m) * ENNReal.ofReal (L^2)) * C := by
  intro plane hSlot C hPlane
  let sample (f : ℕ) :=
    if hf : 2 ≤ f then routeBReferenceSampledSourceRows G b κ m f hf (W f hf) else 0
  have hRow (f : ℕ) :
      sample f ≤ ENNReal.ofReal (B^(f+m)) * (ENNReal.ofReal (L^2) * plane f) := by
    by_cases hf : 2 ≤ f
    · simp only [sample, plane, dif_pos hf, ← mul_assoc]
      exact routeBReference_sampledSourceOrderRows_le_of_slotBounds _ (fun χ α => V f m hf χ α)
        η _ _ (hSlot f hf)
    · simp only [sample, dif_neg hf, zero_le]
  exact (routeBReference_sampledSourceOrderMass_le_of_slotBounds ha hB m sample plane hRow).trans
    (mul_le_mul' le_rfl hPlane)

end TiltedIsing.Impl.RG.Packet3
