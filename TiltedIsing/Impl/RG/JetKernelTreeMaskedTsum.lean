-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeFiniteExpansion
public import TiltedIsing.Impl.RG.JetKernelTreeSeriesAlgebra
public import TiltedIsing.Impl.RG.JetKernelOneStepMaskedContraction
import Mathlib.Tactic

/-! # Exterior assembly of an ordered signed vertex series -/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- A proved ordered series identity passes through the actual exterior
projection and the fixed-degree kernel embedding. This helper keeps
the output degree abstract to avoid unfolding occurrence enumeration
when assembling a concrete canonical datum. -/
theorem jetKernelTreeMaskedContraction_tsum_of_ordered_series
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n)) (hn : 2 ≤ n)
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (I : Fin r → Type*) (K : (i : Fin r) → I i → JetKernel p)
    (hordered : ∀ (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ),
      Summable (fun t : (i : Fin r) → I i =>
        jetKernelOneStepNormalizedContraction a g.value
          (jetKernelOneStepMaskedInput a mask (fun i => K i (t i))) α x) ∧
      jetKernelOneStepNormalizedContraction a g.value
        (jetKernelOneStepMaskedInput a mask (fun i => JetKernel.tsum (K i))) α x =
        ∑' t : (i : Fin r) → I i,
          jetKernelOneStepNormalizedContraction a g.value
            (jetKernelOneStepMaskedInput a mask (fun i => K i (t i))) α x) :
    JetKernel.oneStepMaskedContraction g a hn heven mask (fun i => JetKernel.tsum (K i)) =
      JetKernel.tsum (fun t : (i : Fin r) → I i =>
        JetKernel.oneStepMaskedContraction g a hn heven mask (fun i => K i (t i))) := by
  apply JetKernel.ext_value
  funext m α x
  rw [jetKernelTree_tsum_value]
  by_cases hm : m = n
  · subst m
    rw [JetKernel.oneStepMaskedContraction_value]
    simp_rw [JetKernel.oneStepMaskedContraction_value]
    unfold jetKernelOneStepAlternatingContraction
    have he : jetKernelOneStepNormalizedContraction a g.value
        (jetKernelOneStepMaskedInput a mask (fun i => JetKernel.tsum (K i))) =
        (fun α x => ∑' t : (i : Fin r) → I i,
          jetKernelOneStepNormalizedContraction a g.value
            (jetKernelOneStepMaskedInput a mask (fun i => K i (t i))) α x) := by
      funext α x
      exact (hordered α x).2
    have heq := congrArg (fun F : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ =>
      jetKernelOneStepAlternating F α x) he
    let F : ((i : Fin r) → I i) → (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ :=
      fun t α x => jetKernelOneStepNormalizedContraction a g.value
        (jetKernelOneStepMaskedInput a mask (fun i => K i (t i))) α x
    have hF : ∀ (β : Fin n → JetLeg) (y : Fin n → ℤ × ℤ),
        Summable (fun t => F t β y) := fun β y => (hordered β y).1
    have halt := jetKernelTreeAlternating_tsum (L := JetLeg) (X := ℤ × ℤ)
      (I := (i : Fin r) → I i) (n := n) F hF α x
    exact heq.trans halt
  · simp only [JetKernel.oneStepMaskedContraction, JetKernel.oneStepSector, dite_eq_right hm,
      tsum_zero]

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTreeMaskedContraction_tsum_of_ordered_series`

```lean
theorem jetKernelTreeMaskedContraction_tsum_of_ordered_series
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n)) (hn : 2 ≤ n)
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (I : Fin r → Type*) (K : (i : Fin r) → I i → JetKernel p)
    (hordered : ∀ (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ),
      Summable (fun t : (i : Fin r) → I i =>
        jetKernelOneStepNormalizedContraction a g.value
          (jetKernelOneStepMaskedInput a mask (fun i => K i (t i))) α x) ∧
      jetKernelOneStepNormalizedContraction a g.value
        (jetKernelOneStepMaskedInput a mask (fun i => JetKernel.tsum (K i))) α x =
        ∑' t : (i : Fin r) → I i,
          jetKernelOneStepNormalizedContraction a g.value
            (jetKernelOneStepMaskedInput a mask (fun i => K i (t i))) α x) :
    JetKernel.oneStepMaskedContraction g a hn heven mask (fun i => JetKernel.tsum (K i)) =
      JetKernel.tsum (fun t : (i : Fin r) → I i =>
        JetKernel.oneStepMaskedContraction g a hn heven mask (fun i => K i (t i)))
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
