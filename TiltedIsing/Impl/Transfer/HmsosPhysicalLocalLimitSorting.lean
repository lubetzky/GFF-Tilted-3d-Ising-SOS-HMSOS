-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalReconstructionTailPlane
public import TiltedIsing.Impl.Tetris.Charge

import Mathlib.Tactic

/-! # Sorting ends of the limiting HMSOS height

The deterministic implication in the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The plane is
uniform on physical balls, as in `HasUniformPhysicalPlane`; no monotonicity in the first
coordinate is needed. This module does not assert existence of the HMSOS limit.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Tetris

/-- A height with plane `-a x₁-b x₂`, with `a > 0`, has occupied lower and vacant upper
ends on every first-coordinate sorting fiber (the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]). -/
theorem hmsosPhysicalLocalLimit_sortingColumnEnds
    (H : ℤ × ℤ → ℤ) (a b : ℝ) (ha : 0 < a)
    (hplane : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ z : ℤ × ℤ, physicalBaseRadius z ≤ R →
        |(H z : ℝ) + a * (z.1 : ℝ) + b * (z.2 : ℝ)| ≤ ε * R) :
    HasFiberEnds 0 (fun c => decide (c.2.2 < H (c.1, c.2.1))) := by
  obtain ⟨R₀, hR₀, hbound⟩ := hplane (a / 2) (by positivity)
  intro c
  let C : ℝ := R₀ + |(c.2.1 : ℝ)|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have herror (x : ℤ) :
      |(H (x, c.2.1) : ℝ) + a * (x : ℝ) + b * (c.2.1 : ℝ)| ≤
        (a / 2) * (C + |(x : ℝ)|) := by
    apply hbound
    · dsimp [C]; linarith [abs_nonneg (x : ℝ), abs_nonneg (c.2.1 : ℝ)]
    · unfold physicalBaseRadius
      apply max_le
      · linarith
      · dsimp [C]; linarith [abs_nonneg (x : ℝ)]
  obtain ⟨N, hN⟩ := exists_int_gt
    (max 0 ((2 / a) * ((a / 2) * C + |b * (c.2.1 : ℝ)| + |(c.2.2 : ℝ)| + 1)))
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNbig : (a / 2) * C + |b * (c.2.1 : ℝ)| + |(c.2.2 : ℝ)| + 1 <
      (a / 2) * (N : ℝ) := by
    have hh := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_right _ _) hN)
      (show 0 < a / 2 by positivity)
    field_simp at hh
    nlinarith
  constructor
  · refine ⟨-N, ?_⟩
    intro x hx
    have hx' : (x : ℝ) < -(N : ℝ) := by exact_mod_cast hx
    have hxneg : (x : ℝ) ≤ 0 := by linarith
    have he := (abs_le.mp (herror x)).1
    rw [abs_of_nonpos hxneg] at he
    have hb := le_abs_self (b * (c.2.1 : ℝ))
    have hk := le_abs_self (c.2.2 : ℝ)
    have hh : (c.2.2 : ℝ) < (H (x, c.2.1) : ℝ) := by nlinarith
    have hh' : c.2.2 < H (x, c.2.1) := by exact_mod_cast hh
    simpa [fiber, setCubeCoord] using (decide_eq_true hh')
  · refine ⟨N, ?_⟩
    intro x hx
    have hx' : (N : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hxpos : (0 : ℝ) ≤ x := by linarith
    have he := (abs_le.mp (herror x)).2
    rw [abs_of_nonneg hxpos] at he
    have hb := neg_abs_le (b * (c.2.1 : ℝ))
    have hk := neg_abs_le (c.2.2 : ℝ)
    have hh : (H (x, c.2.1) : ℝ) ≤ (c.2.2 : ℝ) := by nlinarith
    have hh' : ¬c.2.2 < H (x, c.2.1) := by exact_mod_cast not_lt.mpr hh
    simpa [fiber, setCubeCoord] using (decide_eq_false hh')

/-- Almost-sure version of the sorting-ends step, simultaneously on every column,
using the exact plane predicate delivered by physical reconstruction. -/
theorem hmsosPhysicalLocalLimit_sortingColumnEnds_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → ℤ × ℤ → ℤ) (a b : ℝ) (ha : 0 < a)
    (hplane : HasUniformPhysicalPlane μ (fun z ω => (H ω z : ℝ)) a b) :
    ∀ᵐ ω ∂μ, HasFiberEnds 0 (fun c => decide (c.2.2 < H ω (c.1, c.2.1))) := by
  filter_upwards [hplane] with ω hω
  exact hmsosPhysicalLocalLimit_sortingColumnEnds (H ω) a b ha hω

end TiltedIsing.Impl.Transfer

end

/-!
## Statements

### `hmsosPhysicalLocalLimit_sortingColumnEnds`

Lean statement, verbatim:

```lean
theorem hmsosPhysicalLocalLimit_sortingColumnEnds
    (H : ℤ × ℤ → ℤ) (a b : ℝ) (ha : 0 < a)
    (hplane : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ z : ℤ × ℤ, physicalBaseRadius z ≤ R →
        |(H z : ℝ) + a * (z.1 : ℝ) + b * (z.2 : ℝ)| ≤ ε * R) :
    HasFiberEnds 0 (fun c => decide (c.2.2 < H (c.1, c.2.1)))
```

### `hmsosPhysicalLocalLimit_sortingColumnEnds_ae`

Lean statement, verbatim:

```lean
theorem hmsosPhysicalLocalLimit_sortingColumnEnds_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → ℤ × ℤ → ℤ) (a b : ℝ) (ha : 0 < a)
    (hplane : HasUniformPhysicalPlane μ (fun z ω => (H ω z : ℝ)) a b) :
    ∀ᵐ ω ∂μ, HasFiberEnds 0 (fun c => decide (c.2.2 < H ω (c.1, c.2.1)))
```

- Source premise: the limiting physical height is `H`; `hplane` is precisely the uniform-on-balls plane conclusion, with coefficients `a,b`.
- Source positive first slope: `ha : 0 < a`.
- Every sorting column, occupied lower and vacant upper ends: `HasFiberEnds 0` of the actual graph spin of `H`.
- Almost-sure and simultaneous quantification: the `_ae` declaration consumes `HasUniformPhysicalPlane` and returns `∀ᵐ ω, HasFiberEnds ...`, whose definition quantifies over every cube.
- These declarations establish the sorting-ends implication in the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]; they make no assertion that an HMSOS limiting law has been constructed. No additional proof ingredient is assumed for this implication.

-/
