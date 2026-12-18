-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepFinite
public import TiltedIsing.Impl.RG.JetKernelOneStepNormalization
import Mathlib.Tactic

/-! # Factorial-normalized field-selected kernel operators

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
Complete input words carry `1/f_i!` and output kernels carry `1/n!`.
The resulting coefficient is `n! / Π f_i!`. Branching `1/s!` is separate.
This definition normalizes a selected ordered contraction. A global
canonical datum sum must still enumerate each selection once.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The exact input/output factorial conversion for a selected datum. -/
@[expose] noncomputable def jetKernelOneStepDatumNormalization
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) : ℂ :=
  (n.factorial : ℂ) / ∏ i, ((a.words i).length.factorial : ℂ)

/-- The field-selected output in the factorial-normalized kernel
convention. The old raw operator remains available for its exact BBF identity. -/
@[expose] noncomputable def jetKernelOneStepNormalizedContraction
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ) (α : Fin n → L) (x : Fin n → X) : ℂ :=
  jetKernelOneStepDatumNormalization a * jetKernelOneStepContraction a g K α x

/-- Normalization is a scalar multiple of the genuine finite multilinear
operator, rather than an assumed multihomogeneity law. -/
@[expose] noncomputable def jetKernelOneStepNormalizedFiniteContraction
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (S : Finset (Fin (q + q) → L × X)) :=
  jetKernelOneStepDatumNormalization a • jetKernelOneStepFiniteContraction a g S

/-- The output factorial cancels exactly in the norm, leaving precisely
the product of the input factorials. There is no degree-dependent loss.

The datum includes all original input word lengths;
`z` is its actual raw coefficient. The equality applies before the
external label and position sums, so it preserves datum-wise bounds. -/
theorem jetKernelOneStep_datum_normalization_norm {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (z : ℂ) :
    ‖jetKernelOneStepDatumNormalization a * z‖ / (n.factorial : ℝ) =
      ‖z‖ / ∏ i, ((a.words i).length.factorial : ℝ) := by
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : (∏ i, ((a.words i).length.factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast Nat.factorial_ne_zero _)
  simp only [jetKernelOneStepDatumNormalization, norm_mul, norm_div, norm_prod,
    Complex.norm_natCast]
  field_simp

/-- Normalization leaves the signed forest representation exact. -/
theorem jetKernelOneStepNormalizedContraction_eq_forest
    {L X : Type*} {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ) (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepNormalizedContraction a g K α x =
      jetKernelOneStepDatumNormalization a *
        ∑' z : Fin (q + q) → L × X,
          jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
            gaussianMarkedTreeCoefficient a id id (renormalizedExternalVectors n)
              (jetKernelOneStepCovariance g z) (renormalizedExternalMonomial n) := by
  unfold jetKernelOneStepNormalizedContraction
  rw [jetKernelOneStepContraction_eq_forest a heven]

/-- The normalized operator has the same spatial on-site support as the
raw operator. In particular normalization does not interfere with the
spatial part. -/
theorem jetKernelOneStepNormalizedContraction_onSite
    {L X : Type*} {q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin 1) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin 1) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (hK : JetKernelOneStepOnSite (K 0)) :
    JetKernelOneStepOnSite (jetKernelOneStepNormalizedContraction a g K) := by
  intro α x hx
  unfold jetKernelOneStepNormalizedContraction
  rw [jetKernelOneStepContraction_onSite a g K hK α x hx, mul_zero]

end TiltedIsing.Impl.RG
