-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSupportNorm
import Mathlib.Tactic

/-! # The full spatial weight of a phased ordered coefficient

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The same original support carries both
the first-step degree/tree weight and the ordered infrared spatial weight.
The comparison is pointwise before summing any degree or label.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
variable [LinearOrder FieldOccurrence]

/-- The positive support bound pays the full physical ordered spatial
weight, at the same support and with its original coefficient. -/
theorem initialEndpoint_fermiSpatialWeight_le
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (k : ℕ) (α : Fin (k + 1) → Fin 4) (x : Fin (k + 1) → ℤ × ℤ)
    (s κ a η c : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (hκ : 0 ≤ κ)
    (hη : 0 < η) (hc : 0 < c) (hmargin : 2 * κ * Real.sqrt s + η ≤ a) :
    ‖initialEndpoint_fermiKernel K p (k + 1) α x‖ *
        ((1 + s * conditionalRGTupleDiameter x) ^ 2 *
          Real.exp (2 * κ * conditionalRGPositionTreeLength s x)) ≤
      ((1 + 4 / η ^ 2 + 24 / η ^ 4) / c ^ (k + 1)) *
        (if Function.Injective (initialEndpoint_originalTuple α x) then
          ‖K (Finset.univ.image (initialEndpoint_originalTuple α x))‖ *
            c ^ (Finset.univ.image (initialEndpoint_originalTuple α x)).card *
            Real.exp (a * anchoredTreeLength (Finset.univ.image (initialEndpoint_originalTuple α x)))
          else 0) := by
  rw [initialEndpoint_fermiKernel_norm]
  by_cases hi : Function.Injective (initialEndpoint_originalTuple α x)
  · simp only [hi, ite_true]
    have hsp := initialEndpoint_supportSpatialWeight_le (Nat.succ_pos k)
      (initialEndpoint_originalTuple α x) hi s κ a η hs hs₁ hκ hη hmargin
    have hcard : (Finset.univ.image (initialEndpoint_originalTuple α x)).card = k + 1 := by
      rw [Finset.card_image_of_injective _ hi, Finset.card_fin]
    have hbound := mul_le_mul_of_nonneg_left hsp
      (norm_nonneg (K (Finset.univ.image (initialEndpoint_originalTuple α x))))
    apply hbound.trans_eq
    rw [hcard]
    have hp : c ^ (k + 1) ≠ 0 := pow_ne_zero _ hc.ne'
    field_simp [hp] <;> ring
  · simp only [hi, ite_false, zero_mul, mul_zero, le_refl]

end TiltedIsing.Impl.RG

/-!
## Statement — internal FermiWeights helpers

These declarations are internal proof ingredients for the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. They are not the endpoint-verification source node.

Verbatim statements:

```lean
theorem initialEndpoint_fermiSpatialWeight_le
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (k : ℕ) (α : Fin (k + 1) → Fin 4) (x : Fin (k + 1) → ℤ × ℤ)
    (s κ a η c : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (hκ : 0 ≤ κ)
    (hη : 0 < η) (hc : 0 < c) (hmargin : 2 * κ * Real.sqrt s + η ≤ a) :
    ‖initialEndpoint_fermiKernel K p (k + 1) α x‖ *
        ((1 + s * conditionalRGTupleDiameter x) ^ 2 *
          Real.exp (2 * κ * conditionalRGPositionTreeLength s x)) ≤
      ((1 + 4 / η ^ 2 + 24 / η ^ 4) / c ^ (k + 1)) *
        (if Function.Injective (initialEndpoint_originalTuple α x) then
          ‖K (Finset.univ.image (initialEndpoint_originalTuple α x))‖ *
            c ^ (Finset.univ.image (initialEndpoint_originalTuple α x)).card *
            Real.exp (a * anchoredTreeLength (Finset.univ.image (initialEndpoint_originalTuple α x)))
          else 0)
```

- Ambient `[LinearOrder FieldOccurrence]` is the exterior coordinate order of K.
- The kernel includes the full Fermi phases and exact ordering sign.
- The original support is used in both sides, and repetitions vanish.
- The spatial reserve, degree weight, and all numerical constants are explicit and chosen before β.
-/
