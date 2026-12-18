-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksPhysicalPolynomial
public import TiltedIsing.Impl.RG.JetKernelTreePhysicalTranslation
public import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import Mathlib.Tactic

/-!
# Polynomiality of the full alternating selected kernel
 Translation removes the temporary occurrence
pin, and the finite alternating projection preserves polynomial degree.
The result concerns the actual signed selected kernel on its whole carrier.
-/

public section
open Classical Polynomial
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Multiplication by a scalar does not increase polynomial degree. -/
theorem jetPropagatorMark_degree_C_mul_le (z : ℂ) (P : Polynomial ℂ) :
    (Polynomial.C z * P).degree ≤ P.degree := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [Polynomial.degree_C_mul hz]

set_option backward.isDefEq.respectTransparency false in
/-- The physical ordered coefficient is polynomial at arbitrary output
positions. The phase used to remove the occurrence pin is independent
of the perturbation parameter. -/
theorem jetPropagatorMark_physical_polynomial
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (g δg : JetKernelOneStepPairingData p) (κ ρ s c₁ cΓ d : ℝ)
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (T : JetKernelTreeShellControl δg κ s (d * c₁) (d * cΓ))
    (hd : 0 < d) (hρ : 0 < ρ)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ ρ s)
    (v : Fin (a.pairs + 1) → ℂ) (hv : Function.Injective v)
    (hvd : ∀ j, ‖v j‖ ≤ d⁻¹)
    (α : Fin a.external → JetLeg) (x : Fin a.external → ℤ × ℤ) :
    ∃ P : Polynomial ℂ, P.degree < (a.pairs + 1 : ℕ) ∧ ∀ θ,
      P.eval θ = jetKernelOneStepNormalizedContraction a.family (g.perturb δg θ).value
        (jetKernelOneStepMaskedInput a.family a.mask K) α x := by
  let pin : Fin a.external := ⟨0, by have hn := a.nonconstant; change 2 ≤ a.external at hn; omega⟩
  let y := fun i => x i - x pin
  obtain ⟨P, hP, he⟩ := jetPropagatorMark_physical_normalized_polynomial a g δg κ ρ s c₁ cΓ d
    S T hd hρ K hK v hv hvd α y (by change x pin - x pin = 0; exact sub_self _)
  let z := renormalizedLatticeCharacter (jetWordMomentum p α) (x pin)
  refine ⟨Polynomial.C z * P, (jetPropagatorMark_degree_C_mul_le z P).trans_lt hP, ?_⟩
  intro θ
  rw [Polynomial.eval_mul, Polynomial.eval_C, he]
  have hh := jetKernelTree_masked_normalized_translate (g.perturb δg θ) a.family
    (fun i => (a.length i).symm ▸ a.even i) a.mask K α y (x pin)
  have hy : (fun i => y i + x pin) = x := by funext i; dsimp [y]; abel
  simp only [y, sub_add_cancel] at hh
  exact (mul_comm _ _).trans hh.symm

set_option backward.isDefEq.respectTransparency false in
/-- Every coefficient of the actual color-masked alternating contraction
is a polynomial of degree at most the number of contracted pairs. -/
theorem jetPropagatorMark_colorContraction_polynomial
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (g δg : JetKernelOneStepPairingData p) (κ ρ s c₁ cΓ d : ℝ)
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (T : JetKernelTreeShellControl δg κ s (d * c₁) (d * cΓ))
    (hd : 0 < d) (hρ : 0 < ρ)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ ρ s)
    (v : Fin (a.pairs + 1) → ℂ) (hv : Function.Injective v)
    (hvd : ∀ j, ‖v j‖ ≤ d⁻¹)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    ∃ P : Polynomial ℂ, P.degree < (a.pairs + 1 : ℕ) ∧ ∀ θ,
      P.eval θ = (JetKernel.oneStepColorContraction (g.perturb δg θ) (r + 1) a K).value n α x := by
  by_cases hn : n = a.external
  · subst n
    have hp (π : Equiv.Perm (Fin a.external)) :=
      jetPropagatorMark_physical_polynomial a g δg κ ρ s c₁ cΓ d S T hd hρ K hK v hv hvd
        (α ∘ π) (x ∘ π)
    choose P hP he using hp
    let Q := ∑ π : Equiv.Perm (Fin a.external), Polynomial.C (Equiv.Perm.sign π : ℂ) * P π
    refine ⟨Polynomial.C ((a.external.factorial : ℂ)⁻¹) * Q, ?_, ?_⟩
    · apply (jetPropagatorMark_degree_C_mul_le _ _).trans_lt
      apply (Polynomial.degree_sum_le _ _).trans_lt
      exact (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr (fun π _ =>
        (jetPropagatorMark_degree_C_mul_le _ _).trans_lt (hP π))
    · intro θ
      rw [JetKernel.oneStepColorContraction_value]
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, he,
        jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating]
      rfl
  · refine ⟨0, by simp, ?_⟩
    intro θ
    unfold JetKernelOneStepColorDatum.external at hn
    simp [Polynomial.eval_zero, JetKernel.oneStepColorContraction,
      JetKernel.oneStepMaskedContraction, JetKernel.oneStepSector, hn]

set_option backward.isDefEq.respectTransparency false in
/-- Finite interpolation is an exact identity of the actual complete
selected kernels. It therefore survives normalization, trimming and beta
readout by their proved linearity. -/
theorem jetPropagatorMark_colorContraction_interpolation
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (g δg : JetKernelOneStepPairingData p) (κ ρ s c₁ cΓ d : ℝ)
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (T : JetKernelTreeShellControl δg κ s (d * c₁) (d * cΓ))
    (hd : 0 < d) (hρ : 0 < ρ)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ ρ s)
    (v : Fin (a.pairs + 1) → ℂ) (hv : Function.Injective v)
    (hvd : ∀ j, ‖v j‖ ≤ d⁻¹) (θ : ℂ) :
    JetKernel.oneStepColorContraction (g.perturb δg θ) (r + 1) a K =
      ∑ j : Fin (a.pairs + 1), (Lagrange.basis Finset.univ v j).eval θ •
        JetKernel.oneStepColorContraction (g.perturb δg (v j)) (r + 1) a K := by
  apply JetKernel.ext_value
  funext n α x
  let ev : JetKernel p →ₗ[ℂ] ℂ := {
    toFun := fun K => K.value n α x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change ev (JetKernel.oneStepColorContraction (g.perturb δg θ) (r + 1) a K) =
    ev (∑ j : Fin (a.pairs + 1), (Lagrange.basis Finset.univ v j).eval θ •
      JetKernel.oneStepColorContraction (g.perturb δg (v j)) (r + 1) a K)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  change (JetKernel.oneStepColorContraction (g.perturb δg θ) (r + 1) a K).value n α x =
    ∑ j : Fin (a.pairs + 1), (Lagrange.basis Finset.univ v j).eval θ *
      (JetKernel.oneStepColorContraction (g.perturb δg (v j)) (r + 1) a K).value n α x
  obtain ⟨P, hP, he⟩ := jetPropagatorMark_colorContraction_polynomial a g δg κ ρ s c₁ cΓ d
    S T hd hρ K hK v hv hvd n α x
  have hp := Lagrange.eq_interpolate (s := Finset.univ) (v := v) (f := P) hv.injOn (by simpa only [Finset.card_univ,
    Fintype.card_fin] using hP)
  have hh := congrArg (Polynomial.eval θ) hp
  simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, he, mul_comm] using hh

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_degree_C_mul_le`

```lean
theorem jetPropagatorMark_degree_C_mul_le (z: ℂ) (P: Polynomial ℂ):
 (Polynomial.C z * P).degree ≤ P.degree
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_physical_polynomial`

```lean
theorem jetPropagatorMark_physical_polynomial
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (a: JetKernelOneStepColorDatum (r + 1))
 (g δg: JetKernelOneStepPairingData p) (κ ρ s c₁ cΓ d: ℝ)
 (S: JetKernelTreeShellControl g κ s c₁ cΓ)
 (T: JetKernelTreeShellControl δg κ s (d * c₁) (d * cΓ))
 (hd: 0 < d) (hρ : 0 < ρ)
 (K: Fin (r + 1) → JetKernel p) (hK: ∀ i, (K i).FiniteAt κ ρ s)
 (v: Fin (a.pairs + 1) → ℂ) (hv: Function.Injective v)
 (hvd: ∀ j, ‖v j‖ ≤ d⁻¹)
 (α : Fin a.external → JetLeg) (x: Fin a.external → ℤ × ℤ):
 ∃ P: Polynomial ℂ, P.degree < (a.pairs + 1 : ℕ) ∧ ∀ θ,
 P.eval θ = jetKernelOneStepNormalizedContraction a.family (g.perturb δg θ).value
 (jetKernelOneStepMaskedInput a.family a.mask K) α x
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_colorContraction_polynomial`

```lean
theorem jetPropagatorMark_colorContraction_polynomial
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (a: JetKernelOneStepColorDatum (r + 1))
 (g δg: JetKernelOneStepPairingData p) (κ ρ s c₁ cΓ d: ℝ)
 (S: JetKernelTreeShellControl g κ s c₁ cΓ)
 (T: JetKernelTreeShellControl δg κ s (d * c₁) (d * cΓ))
 (hd: 0 < d) (hρ : 0 < ρ)
 (K: Fin (r + 1) → JetKernel p) (hK: ∀ i, (K i).FiniteAt κ ρ s)
 (v: Fin (a.pairs + 1) → ℂ) (hv: Function.Injective v)
 (hvd: ∀ j, ‖v j‖ ≤ d⁻¹)
 (n: ℕ) (α : Fin n → JetLeg) (x: Fin n → ℤ × ℤ):
 ∃ P: Polynomial ℂ, P.degree < (a.pairs + 1 : ℕ) ∧ ∀ θ,
 P.eval θ = (JetKernel.oneStepColorContraction (g.perturb δg θ) (r + 1) a K).value n α x
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_colorContraction_interpolation`

```lean
theorem jetPropagatorMark_colorContraction_interpolation
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (a: JetKernelOneStepColorDatum (r + 1))
 (g δg: JetKernelOneStepPairingData p) (κ ρ s c₁ cΓ d: ℝ)
 (S: JetKernelTreeShellControl g κ s c₁ cΓ)
 (T: JetKernelTreeShellControl δg κ s (d * c₁) (d * cΓ))
 (hd: 0 < d) (hρ : 0 < ρ)
 (K: Fin (r + 1) → JetKernel p) (hK: ∀ i, (K i).FiniteAt κ ρ s)
 (v: Fin (a.pairs + 1) → ℂ) (hv: Function.Injective v)
 (hvd: ∀ j, ‖v j‖ ≤ d⁻¹) (θ : ℂ):
 JetKernel.oneStepColorContraction (g.perturb δg θ) (r + 1) a K =
 ∑ j: Fin (a.pairs + 1), (Lagrange.basis Finset.univ v j).eval θ •
 JetKernel.oneStepColorContraction (g.perturb δg (v j)) (r + 1) a K
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
