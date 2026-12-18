-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesCarriers
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Spatial reserve for initial endpoints

Internal helpers for `thm:conditional-renormalized-trees#endpoint-verification`,
the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. A strictly positive unused exponential rate pays every
fixed polynomial moment. Constants depend on that rate and the moment order,
and are chosen before the temperature. Unit Fermi phases preserve the exact
endpoint norm, including the label sum and the nonroot factorial.

These helpers do not identify finite-support first-step coefficients with
physical ordered Fermi kernels and are not the endpoint-verification node.
-/

public section
open scoped ENNReal BigOperators
namespace TiltedIsing.Impl.RG

/-- Any positive reserve in the tree-length exponent pays a spatial moment.
The constant is explicit and independent of the kernel and temperature. -/
theorem initialEndpoint_polynomialMoment (r : ℕ) (η t : ℝ)
    (hη : 0 < η) (ht : 0 ≤ t) :
    t ^ r ≤ ((Nat.factorial r : ℝ) / η ^ r) * Real.exp (η * t) := by
  have h := Real.pow_div_factorial_le_exp (η * t) (mul_nonneg hη.le ht) r
  have hf : (0 : ℝ) < Nat.factorial r := by positivity
  have hp : 0 < η ^ r := pow_pos hη r
  rw [div_le_iff₀ hf, mul_pow] at h
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    η ^ r * t ^ r ≤ Real.exp (η * t) * (Nat.factorial r : ℝ) := h
    _ = η ^ r * ((Nat.factorial r : ℝ) / η ^ r * Real.exp (η * t)) := by
      field_simp

/-- The reserved positive exponent pays a polynomial while retaining the
requested smaller tree-length exponential weight. -/
theorem initialEndpoint_weightedMoment (r : ℕ) (η b t : ℝ)
    (hη : 0 < η) (ht : 0 ≤ t) :
    t ^ r * Real.exp (b * t) ≤
      ((Nat.factorial r : ℝ) / η ^ r) * Real.exp ((b + η) * t) := by
  calc
    _ ≤ (((Nat.factorial r : ℝ) / η ^ r) * Real.exp (η * t)) *
        Real.exp (b * t) :=
      mul_le_mul_of_nonneg_right (initialEndpoint_polynomialMoment r η t hη ht)
        (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The diameter's squared localization weight is a fourth-degree
polynomial in its square-root distance. -/
theorem initialEndpoint_secondMoment (t : ℝ) (ht : 0 ≤ t) :
    (1 + t ^ 2) ^ 2 ≤ 29 * Real.exp t := by
  have h₂ := Real.pow_div_factorial_le_exp t ht 2
  have h₄ := Real.pow_div_factorial_le_exp t ht 4
  have h₀ : 1 ≤ Real.exp t := Real.one_le_exp ht
  norm_num at h₂ h₄
  nlinarith

/-- Multiplication by unit phases leaves the source endpoint norm unchanged.
This includes all ordered label choices, coincident positions and degrees. -/
theorem initialEndpoint_unitPhase_norm
    (ε : ConditionalRGDegreeParameter) (s₀ κ : {x : ℝ // 0 < x})
    (W phase : ConditionalRGOrderedKernelFamily)
    (hphase : ∀ n α x, ‖phase n α x‖ = 1) :
    conditionalRGInfraredEndpointNorm ε s₀ κ
        (fun n α x => phase n α x * W n α x) =
      conditionalRGInfraredEndpointNorm ε s₀ κ W := by
  simp only [conditionalRGInfraredEndpointNorm, norm_mul, hphase, one_mul]

end TiltedIsing.Impl.RG

/-!
## Statement — internal endpoint helpers (not a source node)

Source: the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`] and the norm.

```lean
theorem initialEndpoint_polynomialMoment (r : ℕ) (η t : ℝ)
    (hη : 0 < η) (ht : 0 ≤ t) :
    t ^ r ≤ ((Nat.factorial r : ℝ) / η ^ r) * Real.exp (η * t)

theorem initialEndpoint_weightedMoment (r : ℕ) (η b t : ℝ)
    (hη : 0 < η) (ht : 0 ≤ t) :
    t ^ r * Real.exp (b * t) ≤
      ((Nat.factorial r : ℝ) / η ^ r) * Real.exp ((b + η) * t)

theorem initialEndpoint_secondMoment (t : ℝ) (ht : 0 ≤ t) :
    (1 + t ^ 2) ^ 2 ≤ 29 * Real.exp t

theorem initialEndpoint_unitPhase_norm
    (ε : ConditionalRGDegreeParameter) (s₀ κ : {x : ℝ // 0 < x})
    (W phase : ConditionalRGOrderedKernelFamily)
    (hphase : ∀ n α x, ‖phase n α x‖ = 1) :
    conditionalRGInfraredEndpointNorm ε s₀ κ
        (fun n α x => phase n α x * W n α x) =
      conditionalRGInfraredEndpointNorm ε s₀ κ W
```

- `η > 0` is the unused spatial exponent, fixed before β.
- `r` is any finite moment order; `t` is a nonnegative tree length.
- The second helper retains exponent `b`; no positivity of b is needed.
- The second localization moment is fourth order in square-root distance.
- The phase helper preserves the entire original norm before subtraction.
  It asserts no translation invariance of the phased coefficient.
- No GMT theorem or first-step estimate is an assumed proof ingredient.

## Helper statements (verbatim)

```lean
theorem initialEndpoint_polynomialMoment (r : ℕ) (η t : ℝ)
    (hη : 0 < η) (ht : 0 ≤ t) :
    t ^ r ≤ ((Nat.factorial r : ℝ) / η ^ r) * Real.exp (η * t)
```

```lean
theorem initialEndpoint_weightedMoment (r : ℕ) (η b t : ℝ)
    (hη : 0 < η) (ht : 0 ≤ t) :
    t ^ r * Real.exp (b * t) ≤
      ((Nat.factorial r : ℝ) / η ^ r) * Real.exp ((b + η) * t)
```

```lean
theorem initialEndpoint_secondMoment (t : ℝ) (ht : 0 ≤ t) :
    (1 + t ^ 2) ^ 2 ≤ 29 * Real.exp t
```

```lean
theorem initialEndpoint_unitPhase_norm
    (ε : ConditionalRGDegreeParameter) (s₀ κ : {x : ℝ // 0 < x})
    (W phase : ConditionalRGOrderedKernelFamily)
    (hphase : ∀ n α x, ‖phase n α x‖ = 1) :
    conditionalRGInfraredEndpointNorm ε s₀ κ
        (fun n α x => phase n α x * W n α x) =
      conditionalRGInfraredEndpointNorm ε s₀ κ W
```

## Supporting modules

The `ConditionalRenormalizedTreesOrderedSupport`,
`ConditionalRenormalizedTreesFermiSupport`, and
`ConditionalRenormalizedTreesSupportCounting` modules provide the signed
algebraic lift, Fermi-phase norm identity, and ordering multiplicities.
`ConditionalRenormalizedTreesEndpointDegree` and
`ConditionalRenormalizedTreesEndpointWeights` give explicit numerical reserves.
These are internal helpers. They do not assert the full assigned source node.
-/
