-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferCoupling
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionTailPlane

/-! # Quantitative tails and a deterministic logarithmic coefficient

Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Integer tails of the actual displacement law give
real-radius tails without an additional moment or tail assumption.
-/
@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Positive temperature makes both decay rates in the source tail positive. -/
theorem hmsosWitnessBudget_pos {β : ℝ} (hβ : 0 < β) : 0 < witnessBudget β := by
  unfold witnessBudget witnessPowerScale
  exact_mod_cast (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hβ (1/2)))

/-- The exact integer displacement bound implies a real exponential tail. -/
theorem hmsosLimitingDisplacementBounds_real_tail
    (β : ℝ) (hβ : 0 < β) (ν : ProbabilityMeasure ℤ)
    (C c c' : ℝ) (Cp : ℝ → ℝ) (hC : 0 < C) (hc : 0 < c)
    (hb : HmsosLimitingDisplacementBounds β ν C c c' Cp) :
    ∀ r : ℝ, 0 ≤ r →
      ((ν : Measure ℤ) {x | r ≤ |(x : ℝ)|}).toReal ≤
        max 1 (2*C) * Real.exp (-(min (c*β) (c*witnessBudget β))*r) := by
  intro r hr
  let a := min (c*β) (c*witnessBudget β)
  have ha : 0 < a := lt_min (mul_pos hc hβ) (mul_pos hc (hmsosWitnessBudget_pos hβ))
  by_cases hz : r = 0
  · subst r
    simp only [mul_zero,neg_zero,Real.exp_zero,mul_one]
    exact (measureReal_le_one).trans (le_max_left _ _)
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  let n := Nat.ceil r
  have hn : 1 ≤ n := Nat.ceil_pos.mpr hrp
  have hrn : r ≤ (n : ℝ) := Nat.le_ceil r
  have he : {x : ℤ | r ≤ |(x : ℝ)|} ⊆ {x : ℤ | (n : ℤ) ≤ |x|} := by
    intro x hx
    change r ≤ |(x : ℝ)| at hx
    have heq : (x.natAbs : ℝ) = |(x : ℝ)| := by
      calc
        (x.natAbs : ℝ) = ((x.natAbs : ℤ) : ℝ) := by simp
        _ = ((|x| : ℤ) : ℝ) := congrArg (fun k : ℤ => (k : ℝ)) (Int.natCast_natAbs x)
        _ = |(x : ℝ)| := Int.cast_abs
    have hh : n ≤ x.natAbs := Nat.ceil_le.mpr (heq.symm ▸ hx)
    change (n : ℤ) ≤ |x|
    rw [← Int.natCast_natAbs]
    exact_mod_cast hh
  have ht := hb.1 n hn
  have h₁ : -c*β*(n : ℝ) ≤ -a*r := by
    have hlow := min_le_left (c*β) (c*witnessBudget β)
    dsimp only [a] at *
    nlinarith
  have h₂ : -c*witnessBudget β*(n : ℝ) ≤ -a*r := by
    have hlow := min_le_right (c*β) (c*witnessBudget β)
    dsimp only [a] at *
    nlinarith
  calc
    _ ≤ ((ν : Measure ℤ) {x | (n : ℤ) ≤ |x|}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono he)
    _ ≤ C*Real.exp (-c*β*n)+C*Real.exp (-c*witnessBudget β*n) := ht
    _ ≤ (2*C)*Real.exp (-a*r) := by
      nlinarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₁) hC.le,
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) hC.le]
    _ ≤ max 1 (2*C)*Real.exp (-a*r) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end
end TiltedIsing.Impl.Transfer
end

/-!
## Continuation statements

The declarations below are construction results or conditional helpers.
They do not register an unconditional source theorem. The source locations
and mathematical objects are specified in this provider's module docstring
and declaration docstrings. Verbatim Lean statements follow.

* Object hypotheses: the explicitly named reference, full fiber/family,
 measure, or matching arguments have their source carrier meanings.
* Dependency hypotheses: exactly the named source statement Props, or
 the displayed hypotheses of the construction helper; no construction
 helper is substituted for an unconditional source node.
* Quantifiers: every parameter preceding the colon is universal; all
 existential witnesses and their scope appear after the colon.
* Conclusions: the displayed type is the entire claimed construction
 result, including both observation branches where applicable.

### `hmsosWitnessBudget_pos`

```lean
theorem hmsosWitnessBudget_pos {β : ℝ} (hβ : 0 < β): 0 < witnessBudget β
```

### `hmsosLimitingDisplacementBounds_real_tail`

```lean
theorem hmsosLimitingDisplacementBounds_real_tail
 (β : ℝ) (hβ : 0 < β) (ν : ProbabilityMeasure ℤ)
 (C c c' : ℝ) (Cp: ℝ → ℝ) (hC: 0 < C) (hc: 0 < c)
 (hb: HmsosLimitingDisplacementBounds β ν C c c' Cp):
 ∀ r: ℝ, 0 ≤ r →
 ((ν : Measure ℤ) {x | r ≤ |(x: ℝ)|}).toReal ≤
 max 1 (2*C) * Real.exp (-(min (c*β) (c*witnessBudget β))*r)
```

-/
