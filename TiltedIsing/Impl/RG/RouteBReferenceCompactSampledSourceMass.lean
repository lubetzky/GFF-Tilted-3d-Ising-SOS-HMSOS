-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMixedSampleMass
public import TiltedIsing.Impl.RG.RouteBReferenceCompactSourceOrderReserve

/-! # Sampled mass of the fixed source orders on the Route B endpoint -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

/-- Sum the sampling estimate over the fixed source order and all
field degrees. The field price on the plane absorbs one sampling factor
per field, leaving only a constant for the fixed source slots. -/
theorem routeBReference_sampledSourceOrderMass_le_of_slotBounds
    {a B L : ℝ} (ha : 0 < a) (hB : 0 < B) (m : ℕ)
    (sample plane : ℕ → ℝ≥0∞)
    (h : ∀ f, sample f ≤ ENNReal.ofReal (B^(f+m)) * (ENNReal.ofReal (L^2) * plane f)) :
    (∑' f : ℕ, ENNReal.ofReal (a^f) * sample f) ≤
      (ENNReal.ofReal (B^m) * ENNReal.ofReal (L^2)) *
        (∑' f : ℕ, ENNReal.ofReal ((a*B)^f) * plane f) := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun f => (mul_le_mul' le_rfl (h f)).trans_eq ?_
  simp only [pow_add, mul_pow, ENNReal.ofReal_mul (pow_nonneg hB.le _),
    ENNReal.ofReal_mul (pow_nonneg ha.le _)]
  simp only [mul_assoc, mul_left_comm, mul_comm]

/-- Sum over all chirality words and ordered field labels at one field
degree. Each mixed sample still carries all its relative positions. -/
theorem routeBReference_sampledSourceOrderRows_le_of_slotBounds
    {f m : ℕ} (sample : (Fin m → Bool) → (Fin f → Bool × Bool) → ℝ≥0∞)
    (V : (Fin m → Bool) → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (η : ℝ) (price : ℕ → ℝ≥0∞) (K : ℝ≥0∞)
    (h : ∀ χ α, sample χ α ≤ K * ∑' r : ℕ, price r *
      ∫⁻ u, referencePlanar_steinerWeight η u ∂(V χ α r).variation) :
    (∑ χ, ∑ α, sample χ α) ≤
      K * ∑' r : ℕ, price r * nativeUVFamilyMass (referencePlanar_steinerWeight η)
        (fun χ α => V χ α r) := by
  refine (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ => h χ α).trans_eq ?_
  simp only [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  congr 1

end TiltedIsing.Impl.RG.Packet3
