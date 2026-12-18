-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepEngineering
public import TiltedIsing.Impl.RG.JetKernelOneStepInputScaling
import Mathlib.Tactic

/-! # Physical-to-primitive datum comparison

 The signed coefficient identity is combined with the
engineering identity before the external position and jet sums.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Complete-word engineering scalars, for an arbitrary actual
occurrence family, multiply to the scalar for its total degree. -/
theorem jetKernelOneStep_complete_input_scalars
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin r) (q + q + n)) (ρ s : ℝ) :
    (∏ i, (((ρ ^ (a.words i).length * (Real.sqrt s) ^ (a.words i).length : ℝ)) : ℂ)) =
      (((ρ ^ (q + q + n) * (Real.sqrt s) ^ (q + q + n) : ℝ)) : ℂ) := by
  have hsum : (∑ i, (a.words i).length) = q + q + n := by
    simpa using jetKernelOneStep_sum_occurrences a (fun _ => (1 : ℕ))
  push_cast
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, hsum]

/-- Pointwise comparison of actual physical and unit-Gram signed
coefficients. The scalar costs include the branching factorial and
normalization; no convergence or output bound is a hypothesis. -/
theorem jetKernelOneStep_physical_coefficient_le
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (ρ s cΓ : ℝ) (ζ : ℂ)
    (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (ρ ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ (n / 2)‖ * ‖(r.factorial : ℂ)⁻¹‖) *
      (s / 2) ^ jetWordOrder α *
        ‖jetKernelOneStepNormalizedContraction a g (jetKernelOneStepMaskedInput a mask K) α x‖ ≤
    (4 / (r.factorial : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) ^ n *
      (Real.sqrt cΓ / ρ) ^ (q + q)) * (s ^ 2)⁻¹ *
      ‖jetKernelOneStepNormalizedContraction a (jetKernelOneStepUnitPairing s cΓ g)
        (jetKernelOneStepMaskedInput a mask (fun i => ((K i).rescaleJets s).smul
          (((ρ ^ (a.words i).length * (Real.sqrt s) ^ (a.words i).length : ℝ)) : ℂ))) α x‖ := by
  rw [jetKernelOneStep_masked_scaled_unit_transport a heven mask K _ g s cΓ hs,
    jetKernelOneStep_complete_input_scalars]
  obtain ⟨k, hk⟩ := jetKernelOneStep_output_even a heven
  have hn : n = 2 * k := by omega
  subst n
  have hdiv : 2 * k / 2 = k := by omega
  simp only [show k + k = 2 * k by omega, show q + q = 2 * q by omega]
  rw [hdiv]
  convert jetKernelOneStep_engineering_jet_le r q k (jetWordOrder α) ρ s cΓ ζ
    (jetKernelOneStepNormalizedContraction a g (jetKernelOneStepMaskedInput a mask K) α x)
    hρ hs hcΓ hζ using 1 <;> congr 2 <;> omega

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `jetKernelOneStep_complete_input_scalars`

```lean
theorem jetKernelOneStep_complete_input_scalars
 {r q n: ℕ} (a: GaussianOccurrenceFamily (Fin r) (q + q + n)) (ρ s: ℝ):
 (∏ i, (((ρ ^ (a.words i).length * (Real.sqrt s) ^ (a.words i).length: ℝ)): ℂ)) =
 (((ρ ^ (q + q + n) * (Real.sqrt s) ^ (q + q + n): ℝ)): ℂ)
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `jetKernelOneStep_physical_coefficient_le`

```lean
theorem jetKernelOneStep_physical_coefficient_le
 {p: Fin 2 → ℝ × ℝ} {r q n: ℕ} [Nonempty (Fin r)]
 (a: GaussianOccurrenceFamily (Fin r) (q + q + n))
 (heven: ∀ i, Even (a.words i).length)
 (mask: (i: Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
 (K: Fin r → JetKernel p)
 (g: (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
 (ρ s cΓ : ℝ) (ζ : ℂ)
 (hρ : 0 < ρ) (hs: 0 < s) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0)
 (α : Fin n → JetLeg) (x: Fin n → ℤ × ℤ):
 (ρ ^ n * (s / 2) ^ ((n: ℝ) / 2 - 2) *
 ‖ζ⁻¹ ^ (n / 2)‖ * ‖(r.factorial: ℂ)⁻¹‖) *
 (s / 2) ^ jetWordOrder α *
 ‖jetKernelOneStepNormalizedContraction a g (jetKernelOneStepMaskedInput a mask K) α x‖ ≤
 (4 / (r.factorial: ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) ^ n *
 (Real.sqrt cΓ / ρ) ^ (q + q)) * (s ^ 2)⁻¹ *
 ‖jetKernelOneStepNormalizedContraction a (jetKernelOneStepUnitPairing s cΓ g)
 (jetKernelOneStepMaskedInput a mask (fun i => ((K i).rescaleJets s).smul
 (((ρ ^ (a.words i).length * (Real.sqrt s) ^ (a.words i).length: ℝ)): ℂ))) α x‖
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
