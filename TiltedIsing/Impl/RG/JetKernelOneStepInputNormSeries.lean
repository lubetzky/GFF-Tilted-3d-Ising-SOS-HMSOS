-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepEngineering
public import TiltedIsing.Impl.RG.JetKernelNormSummability
import Mathlib.Tactic

/-! # Complete-degree input norm series

 The abstract counted sum indexes complete degrees,
whereas the concrete norm indexes `degree-2`. The first two masses
are zero and no nonconstant degree is omitted.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Dimensionless input mass indexed by the complete original degree. -/
@[expose] noncomputable def JetKernel.oneStepInputDegreeMass
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ ρ s : ℝ) (f : ℕ) : ℝ :=
  if 2 ≤ f then
    (ENNReal.ofReal (ρ ^ f * s ^ ((f : ℝ) / 2 - 2)) * K.degreeNorm κ s (f - 2)).toReal
  else 0

/-- The exact shift from complete degrees to the concrete norm index. -/
theorem JetKernel.oneStepInputDegreeMass_add_two
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ ρ s : ℝ) (n : ℕ) :
    K.oneStepInputDegreeMass κ ρ s (n + 2) =
      (ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        K.degreeNorm κ s n).toReal := by
  simp [oneStepInputDegreeMass]

/-- Nonnegative input degree masses. -/
theorem JetKernel.oneStepInputDegreeMass_nonneg
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ ρ s : ℝ) (f : ℕ) :
    0 ≤ K.oneStepInputDegreeMass κ ρ s f := by
  unfold oneStepInputDegreeMass
  split_ifs <;> positivity

/-- Finiteness of the original norm gives summability of the complete
input-degree masses, before any contraction or datum summation. -/
theorem JetKernel.FiniteAt.oneStepInputDegreeMass_summable
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) : Summable (K.oneStepInputDegreeMass κ ρ s) := by
  have hh := ENNReal.summable_toReal (ne_of_lt hK)
  change Summable (fun n : ℕ =>
    (ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) * K.degreeNorm κ s n).toReal) at hh
  apply (summable_nat_add_iff 2).mp
  simpa only [JetKernel.oneStepInputDegreeMass_add_two] using hh

/-- Summing all complete-degree input masses gives exactly the
original finite concrete norm, with no degree cutoff. -/
theorem JetKernel.FiniteAt.tsum_oneStepInputDegreeMass
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) :
    (∑' f, K.oneStepInputDegreeMass κ ρ s f) = (K.normAt κ ρ s).toReal := by
  have hsum := hK.oneStepInputDegreeMass_summable
  have hshift := hsum.sum_add_tsum_nat_add 2
  have hzero : (∑ f ∈ Finset.range 2, K.oneStepInputDegreeMass κ ρ s f) = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    have hf' := Finset.mem_range.mp hf
    simp [oneStepInputDegreeMass, show ¬2 ≤ f by omega]
  rw [hzero, zero_add] at hshift
  rw [← hshift]
  simp_rw [JetKernel.oneStepInputDegreeMass_add_two]
  exact (ENNReal.tsum_toReal_eq
    (ENNReal.ne_top_of_tsum_ne_top (ne_of_lt hK))).symm

/-- Complete-input engineering scalars yield precisely the concrete
dimensional factor for every even complete degree. -/
theorem jetKernelOneStep_input_engineering (f : ℕ) (hf : Even f)
    (ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    (s ^ 2)⁻¹ * ‖((ρ ^ f * (Real.sqrt s) ^ f : ℝ) : ℂ)‖ =
      ρ ^ f * s ^ ((f : ℝ) / 2 - 2) := by
  obtain ⟨k, rfl⟩ := hf
  have he : ((k + k : ℕ) : ℝ) / 2 - 2 = (k : ℝ) - 2 := by push_cast; ring
  rw [he, Real.rpow_sub hs, Real.rpow_natCast, Real.rpow_two]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_pos hρ, abs_of_nonneg (Real.sqrt_nonneg s)]
  have hp : (Real.sqrt s) ^ (k + k) = s ^ k := by
    rw [← two_mul k, pow_mul, Real.sq_sqrt hs.le]
  rw [hp]
  ring

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `JetKernel.oneStepInputDegreeMass_add_two`

```lean
theorem JetKernel.oneStepInputDegreeMass_add_two
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (κ ρ s: ℝ) (n: ℕ):
 K.oneStepInputDegreeMass κ ρ s (n + 2) =
 (ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
 K.degreeNorm κ s n).toReal
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernel.oneStepInputDegreeMass_nonneg`

```lean
theorem JetKernel.oneStepInputDegreeMass_nonneg
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (κ ρ s: ℝ) (f: ℕ):
 0 ≤ K.oneStepInputDegreeMass κ ρ s f
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernel.FiniteAt.oneStepInputDegreeMass_summable`

```lean
theorem JetKernel.FiniteAt.oneStepInputDegreeMass_summable
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s: ℝ}
 (hK: K.FiniteAt κ ρ s): Summable (K.oneStepInputDegreeMass κ ρ s)
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernel.FiniteAt.tsum_oneStepInputDegreeMass`

```lean
theorem JetKernel.FiniteAt.tsum_oneStepInputDegreeMass
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s: ℝ}
 (hK: K.FiniteAt κ ρ s):
 (∑' f, K.oneStepInputDegreeMass κ ρ s f) = (K.normAt κ ρ s).toReal
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `jetKernelOneStep_input_engineering`

```lean
theorem jetKernelOneStep_input_engineering (f: ℕ) (hf: Even f)
 (ρ s: ℝ) (hρ : 0 < ρ) (hs: 0 < s):
 (s ^ 2)⁻¹ * ‖((ρ ^ f * (Real.sqrt s) ^ f: ℝ): ℂ)‖ =
 ρ ^ f * s ^ ((f: ℝ) / 2 - 2)
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
