-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkReservedMass
public import TiltedIsing.Impl.RG.TorusFirstTreesCombinedRootMass
import TiltedIsing.Impl.RG.TorusFirstTreesOrdinaryChartEnvelope

/-! # Rooted all-order summation with a reserved input-size exponent -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal

/-- An input-size reserve shifts the interaction's rooting exponent.
For a free source it contributes the single factor for its two
vertices. The same factorial tree bound then controls all orders
(the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_combinedReservedSeries_le_of_interactionRooted
    {T : RGTorusShape} (F : Finset (RGTorusEdgeOrbit T)) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (hy : ∀ j, ‖y j‖ = 1)
    (A : RGTorusEdgeOrbit T → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hA : ∀ e ∈ F, ‖A e‖ ≤ ρ)
    (interaction : RGTorusPattern T → ℝ≥0∞)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (v η : ℝ) (hv : 0 < v) (hη : 0 ≤ η) (G δ K : ℝ≥0∞)
    (hrow : ∀ x, (∑' z, k x z) ≤ G)
    (hi : ∀ x, (∑' P, if x ∈ rgTorusPatternSupport P then
      interaction P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (v + η))
        (rgTorusPatternSupport P) else 0) ≤ δ) :
    let support := torusFirstTreesInputSupport (T := T) (F := F)
    let reserve (x : TorusFirstTreesInput T F) :=
      ENNReal.ofReal (Real.exp (η * (support x).card)) *
        torusFirstTreesCombinedActivity w y A interaction K x
    let E := (ENNReal.ofReal (Real.exp (2 * η)) * K) *
      ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (Real.exp (2 * v))
    ∀ x, firstTreePatternSeries support reserve k x ≤
      (δ + 3 * E) / (1 - 4 * (G * (δ + 3 * E) / ENNReal.ofReal v)) := by
  intro support reserve E
  let activity (P : RGTorusPattern T) :=
    ENNReal.ofReal (Real.exp (η * (rgTorusPatternSupport P).card)) * interaction P
  let K' := ENNReal.ofReal (Real.exp (2 * η)) * K
  have hreserve : reserve = torusFirstTreesCombinedActivity w y A activity K' := by
    funext x
    cases x with
    | inl P => rfl
    | inr e =>
      have hcard : (support (.inr e)).card = 2 := by
        change (rgTorusEdgeOrbitSupport e.val).card = 2
        rw [← torusFirstTrees_freeSourcePattern_support, rgTorusPatternSupport_card,
          torusFirstTrees_freeSourcePattern_size]
      unfold reserve torusFirstTreesCombinedActivity K'
      rw [hcard]
      push_cast
      rw [mul_comm η 2, mul_assoc]
  have hi' x : (∑' P, if x ∈ rgTorusPatternSupport P then
      activity P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
        (rgTorusPatternSupport P) else 0) ≤ δ := by
    have h := torusFirstTrees_rootMass_sizeReserve_le interaction 0 η v le_rfl hη hv.le x
    simp only [mul_zero, zero_mul, add_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one] at h
    exact h.trans (hi x)
  rw [hreserve]
  exact torusFirstTrees_combinedRootedSeries_le_of_interactionRooted F w y hy A ρ hρ hρ₁ hA
    activity k v hv G δ K' hrow hi'

end TiltedIsing.Impl.RG
