-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepColorUnitData
import Mathlib.Tactic

/-! # Disjoint canonical input color masks

 The color mask restricts complete original input words;
flavors and derivative labels are still summed inside each sector.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The mask on one complete original word. -/
@[expose] def jetKernelOneStepWordColorMask {n : ℕ} (b : Fin n → Bool)
    (α : Fin n → JetLeg) : Prop := ∀ j, ((α j).1.val % 2 = 0 ↔ b j = true)

/-- Each complete label word belongs to exactly one color mask. -/
theorem jetKernelOneStepWordColorMask_iff {n : ℕ} (b : Fin n → Bool)
    (α : Fin n → JetLeg) :
    jetKernelOneStepWordColorMask b α ↔ (fun j => decide ((α j).1.val % 2 = 0)) = b := by
  constructor
  · intro h
    funext j
    specialize h j
    cases hb : b j <;> simp_all
  · intro h j
    rw [← congrFun h j]
    simp

/-- Summing all complete-word color masks recovers the degree norm
exactly, including infinite masses, with no color entropy factor. -/
theorem JetKernel.sum_wordColorMask_degreeNorm {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (n : ℕ) :
    (∑ b : Fin (n + 2) → Bool,
      K.maskedDegreeNorm κ s n (jetKernelOneStepWordColorMask b)) = K.degreeNorm κ s n := by
  simp only [maskedDegreeNorm, degreeNorm, tsum_fintype,
    jetKernelOneStepWordColorMask_iff]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  simp

/-- The mask transported through the canonical complete-word length
is precisely the original-word color mask. -/
theorem JetKernelOneStepColorDatum.mask_original {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (i : Fin r) (α : Fin (d.degree i + 2) → JetLeg) :
    d.mask i (fun j => α (Fin.cast (d.length i) j)) ↔
      jetKernelOneStepWordColorMask (d.color i) α := by
  unfold mask jetKernelOneStepWordColorMask
  constructor
  · intro h j
    simpa using h (Fin.cast (d.length i).symm j)
  · intro h j
    exact h (Fin.cast (d.length i) j)

/-- The same disjoint partition in real masses, justified by the
original finite input norm rather than a contracted-output assumption. -/
theorem JetKernel.FiniteAt.sum_wordColorMask_toReal
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hρ : 0 < ρ) (hs : 0 < s) (n : ℕ) :
    (∑ b : Fin (n + 2) → Bool,
      (K.maskedDegreeNorm κ s n (jetKernelOneStepWordColorMask b)).toReal) =
        (K.degreeNorm κ s n).toReal := by
  rw [← K.sum_wordColorMask_degreeNorm κ s n, ENNReal.toReal_sum]
  intro b _
  exact ne_of_lt (lt_of_le_of_lt (K.maskedDegreeNorm_le κ s n _)
    (hK.degreeNorm_lt_top hρ hs n))

/-- The complete joint color pattern partitions the product of the
real input masses. This is the partition used before selection counting. -/
theorem JetKernel.oneStep_wordColorMask_product_mass
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : Fin r → ℕ)
    (K : Fin r → JetKernel p) (κ ρ s : ℝ)
    (hK : ∀ i, (K i).FiniteAt κ ρ s) (hρ : 0 < ρ) (hs : 0 < s)
    (c : Fin r → ℂ) :
    (∑ b : (i : Fin r) → Fin (d i + 2) → Bool,
      ∏ i, ((s ^ 2)⁻¹ * ‖c i‖) *
        ((K i).maskedDegreeNorm κ s (d i) (jetKernelOneStepWordColorMask (b i))).toReal) =
      ∏ i, ((s ^ 2)⁻¹ * ‖c i‖) * ((K i).degreeNorm κ s (d i)).toReal := by
  trans ∏ i, ∑ b : Fin (d i + 2) → Bool,
    ((s ^ 2)⁻¹ * ‖c i‖) *
      ((K i).maskedDegreeNorm κ s (d i) (jetKernelOneStepWordColorMask b)).toReal
  · exact (Fintype.prod_sum (fun i (b : Fin (d i + 2) → Bool) =>
      ((s ^ 2)⁻¹ * ‖c i‖) *
        ((K i).maskedDegreeNorm κ s (d i) (jetKernelOneStepWordColorMask b)).toReal)).symm
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.mul_sum, (hK i).sum_wordColorMask_toReal hρ hs]

/-- The original complete degrees are partitioned into covariance
pairs and retained output occurrences, with no missing slots. -/
theorem JetKernelOneStepColorDatum.total_degree {r : ℕ}
    (d : JetKernelOneStepColorDatum r) :
    (∑ i, (d.degree i + 2)) = d.pairs + d.pairs + d.external := by
  simpa [d.length, JetKernelOneStepColorDatum.pairs, JetKernelOneStepColorDatum.external] using jetKernelOneStep_sum_occurrences d.family (fun _ => (1 : ℕ))

/-- The nonconstant output degree is even, as follows from complete
input evenness and the actual paired occurrence partition. -/
theorem JetKernelOneStepColorDatum.external_even {r : ℕ}
    (d : JetKernelOneStepColorDatum r) : Even d.external :=
  jetKernelOneStep_output_even d.family (fun i => (d.length i).symm ▸ d.even i)

/-- Complete-input engineering scalars transport with precisely the
number of original occurrences; they incur no color multiplicity. -/
theorem JetKernelOneStepColorDatum.input_scalar_product {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (ρ s : ℝ) :
    (∏ i, (((ρ ^ (d.degree i + 2) * (Real.sqrt s) ^ (d.degree i + 2) : ℝ)) : ℂ)) =
      (((ρ ^ (d.pairs + d.pairs + d.external) *
        (Real.sqrt s) ^ (d.pairs + d.pairs + d.external) : ℝ)) : ℂ) := by
  push_cast
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, d.total_degree]

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `jetKernelOneStepWordColorMask_iff`

```lean
theorem jetKernelOneStepWordColorMask_iff {n: ℕ} (b: Fin n → Bool)
 (α : Fin n → JetLeg):
 jetKernelOneStepWordColorMask b α ↔ (fun j => decide ((α j).1.val % 2 = 0)) = b
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernel.sum_wordColorMask_degreeNorm`

```lean
theorem JetKernel.sum_wordColorMask_degreeNorm {p: Fin 2 → ℝ × ℝ}
 (K: JetKernel p) (κ s: ℝ) (n: ℕ):
 (∑ b: Fin (n + 2) → Bool,
 K.maskedDegreeNorm κ s n (jetKernelOneStepWordColorMask b)) = K.degreeNorm κ s n
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernelOneStepColorDatum.mask_original`

```lean
theorem JetKernelOneStepColorDatum.mask_original {r: ℕ}
 (d: JetKernelOneStepColorDatum r) (i: Fin r) (α : Fin (d.degree i + 2) → JetLeg):
 d.mask i (fun j => α (Fin.cast (d.length i) j)) ↔
 jetKernelOneStepWordColorMask (d.color i) α
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernel.FiniteAt.sum_wordColorMask_toReal`

```lean
theorem JetKernel.FiniteAt.sum_wordColorMask_toReal
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s: ℝ}
 (hK: K.FiniteAt κ ρ s) (hρ : 0 < ρ) (hs: 0 < s) (n: ℕ):
 (∑ b: Fin (n + 2) → Bool,
 (K.maskedDegreeNorm κ s n (jetKernelOneStepWordColorMask b)).toReal) =
 (K.degreeNorm κ s n).toReal
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernel.oneStep_wordColorMask_product_mass`

```lean
theorem JetKernel.oneStep_wordColorMask_product_mass
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (d: Fin r → ℕ)
 (K: Fin r → JetKernel p) (κ ρ s: ℝ)
 (hK: ∀ i, (K i).FiniteAt κ ρ s) (hρ : 0 < ρ) (hs: 0 < s)
 (c: Fin r → ℂ):
 (∑ b: (i: Fin r) → Fin (d i + 2) → Bool,
 ∏ i, ((s ^ 2)⁻¹ * ‖c i‖) *
 ((K i).maskedDegreeNorm κ s (d i) (jetKernelOneStepWordColorMask (b i))).toReal) =
 ∏ i, ((s ^ 2)⁻¹ * ‖c i‖) * ((K i).degreeNorm κ s (d i)).toReal
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernelOneStepColorDatum.total_degree`

```lean
theorem JetKernelOneStepColorDatum.total_degree {r: ℕ}
 (d: JetKernelOneStepColorDatum r):
 (∑ i, (d.degree i + 2)) = d.pairs + d.pairs + d.external
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernelOneStepColorDatum.external_even`

```lean
theorem JetKernelOneStepColorDatum.external_even {r: ℕ}
 (d: JetKernelOneStepColorDatum r): Even d.external :=
 jetKernelOneStep_output_even d.family (fun i => (d.length i).symm ▸ d.even i)

/-- Complete-input engineering scalars transport with precisely the
number of original occurrences; they incur no color multiplicity. -/
theorem JetKernelOneStepColorDatum.input_scalar_product {r: ℕ}
 (d: JetKernelOneStepColorDatum r) (ρ s: ℝ):
 (∏ i, (((ρ ^ (d.degree i + 2) * (Real.sqrt s) ^ (d.degree i + 2): ℝ)): ℂ)) =
 (((ρ ^ (d.pairs + d.pairs + d.external) *
 (Real.sqrt s) ^ (d.pairs + d.pairs + d.external): ℝ)): ℂ)
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernelOneStepColorDatum.input_scalar_product`

```lean
theorem JetKernelOneStepColorDatum.input_scalar_product {r: ℕ}
 (d: JetKernelOneStepColorDatum r) (ρ s: ℝ):
 (∏ i, (((ρ ^ (d.degree i + 2) * (Real.sqrt s) ^ (d.degree i + 2): ℝ)): ℂ)) =
 (((ρ ^ (d.pairs + d.pairs + d.external) *
 (Real.sqrt s) ^ (d.pairs + d.pairs + d.external): ℝ)): ℂ)
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
