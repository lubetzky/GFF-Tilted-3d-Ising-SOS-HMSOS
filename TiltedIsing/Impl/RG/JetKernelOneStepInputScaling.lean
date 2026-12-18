-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepMaskedRows
public import TiltedIsing.Impl.RG.JetKernelOneStepInputMass
import Mathlib.Tactic

/-! # Exact complete-input scalar transport

 The engineering powers multiply complete input words.
They are moved through the actual signed BBF coefficient before norms.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Scaling complete input words multiplies the actual normalized
signed coefficient by their product, with no selection multiplicity. -/
theorem jetKernelOneStepNormalizedContraction_input_smul
    {L X : Type*} {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin r) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (c : Fin r → ℂ) (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepNormalizedContraction a g (fun i β y => c i * K i β y) α x =
      (∏ i, c i) * jetKernelOneStepNormalizedContraction a g K α x := by
  unfold jetKernelOneStepNormalizedContraction jetKernelOneStepContraction
  simp only [jetKernelOneStepInputProduct, Finset.prod_mul_distrib]
  simp_rw [mul_assoc]
  rw [tsum_mul_left]
  ring

/-- A scalar on an actual carrier input commutes with its color mask. -/
theorem jetKernelOneStepMaskedInput_smul
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (c : Fin r → ℂ) :
    jetKernelOneStepMaskedInput a mask (fun i => (K i).smul (c i)) =
      fun i α x => c i * jetKernelOneStepMaskedInput a mask K i α x := by
  funext i α x
  unfold jetKernelOneStepMaskedInput
  split_ifs <;> simp [JetKernel.smul]

/-- Exact engineering/jet/Gram transport on the actual masked inputs.
All original factorials and signs are retained. -/
theorem jetKernelOneStep_masked_scaled_unit_transport
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (c : Fin r → ℂ)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (s cΓ : ℝ) (hs : 0 < s) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    jetKernelOneStepNormalizedContraction a (jetKernelOneStepUnitPairing s cΓ g)
      (jetKernelOneStepMaskedInput a mask (fun i => ((K i).rescaleJets s).smul (c i))) α x =
      (∏ i, c i) * (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α *
        jetKernelOneStepNormalizedContraction a g (jetKernelOneStepMaskedInput a mask K) α x := by
  rw [jetKernelOneStepMaskedInput_smul,
    jetKernelOneStepNormalizedContraction_input_smul,
    jetKernelOneStep_masked_unit_transport a heven mask K g s cΓ hs]
  ring

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetKernelOneStepNormalizedContraction_input_smul`

```lean
theorem jetKernelOneStepNormalizedContraction_input_smul
 {L X: Type*} {r q n: ℕ} [Nonempty (Fin r)]
 (a: GaussianOccurrenceFamily (Fin r) (q + q + n))
 (g: (L × X) → (L × X) → ℂ)
 (K: (i: Fin r) → (Fin (a.words i).length → L) →
 (Fin (a.words i).length → X) → ℂ)
 (c: Fin r → ℂ) (α : Fin n → L) (x: Fin n → X):
 jetKernelOneStepNormalizedContraction a g (fun i β y => c i * K i β y) α x =
 (∏ i, c i) * jetKernelOneStepNormalizedContraction a g K α x
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 

### `jetKernelOneStepMaskedInput_smul`

```lean
theorem jetKernelOneStepMaskedInput_smul
 {p: Fin 2 → ℝ × ℝ} {r q n: ℕ}
 (a: GaussianOccurrenceFamily (Fin r) (q + q + n))
 (mask: (i: Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
 (K: Fin r → JetKernel p) (c: Fin r → ℂ):
 jetKernelOneStepMaskedInput a mask (fun i => (K i).smul (c i)) =
 fun i α x => c i * jetKernelOneStepMaskedInput a mask K i α x
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 

### `jetKernelOneStep_masked_scaled_unit_transport`

```lean
theorem jetKernelOneStep_masked_scaled_unit_transport
 {p: Fin 2 → ℝ × ℝ} {r q n: ℕ} [Nonempty (Fin r)]
 (a: GaussianOccurrenceFamily (Fin r) (q + q + n))
 (heven: ∀ i, Even (a.words i).length)
 (mask: (i: Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
 (K: Fin r → JetKernel p) (c: Fin r → ℂ)
 (g: (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
 (s cΓ : ℝ) (hs: 0 < s) (α : Fin n → JetLeg) (x: Fin n → ℤ × ℤ):
 jetKernelOneStepNormalizedContraction a (jetKernelOneStepUnitPairing s cΓ g)
 (jetKernelOneStepMaskedInput a mask (fun i => ((K i).rescaleJets s).smul (c i))) α x =
 (∏ i, c i) * (((cΓ * s: ℝ): ℂ)⁻¹) ^ q * (s: ℂ) ^ jetWordOrder α *
 jetKernelOneStepNormalizedContraction a g (jetKernelOneStepMaskedInput a mask K) α x
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 
-/
