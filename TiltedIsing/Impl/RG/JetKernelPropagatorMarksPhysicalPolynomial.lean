-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksPrimitivePolynomial
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksControl
public import TiltedIsing.Impl.RG.JetKernelTreePhysicalExpansion
import Mathlib.Tactic

/-!
# A physical selected datum is polynomial in the shell perturbation
 The finitely many interpolation nodes lie in
the closed shell-control disc. Their internal spatial convergence is
proved from the primitive Gram and line data, using the signed
unit-Gram transport. No convergence premise is added.
-/

public section
open Classical Polynomial
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Polynomiality of the actual normalized masked selected contraction,
including its infinite internal-position sum. This pinned coefficient
identity is the input to the alternating kernel and normed-chart bridge. -/
theorem jetPropagatorMark_physical_normalized_polynomial
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (g δg : JetKernelOneStepPairingData p) (κ ρ s c₁ cΓ d : ℝ)
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (T : JetKernelTreeShellControl δg κ s (d * c₁) (d * cΓ))
    (hd : 0 < d) (hρ : 0 < ρ)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ ρ s)
    (v : Fin (a.pairs + 1) → ℂ) (hv : Function.Injective v)
    (hvd : ∀ j, ‖v j‖ ≤ d⁻¹)
    (α : Fin a.external → JetLeg) (x : Fin a.external → ℤ × ℤ)
    (hx : x ⟨0, by have hn := a.nonconstant; change 2 ≤ a.external at hn; omega⟩ = 0) :
    ∃ P : Polynomial ℂ, P.degree < (a.pairs + 1 : ℕ) ∧ ∀ θ,
      P.eval θ = jetKernelOneStepNormalizedContraction a.family (g.perturb δg θ).value
        (jetKernelOneStepMaskedInput a.family a.mask K) α x := by
  let ug := jetKernelOneStepUnitPairing s (2 * cΓ) g.value
  let uδ := jetKernelOneStepUnitPairing s (2 * cΓ) δg.value
  let KU := fun i => ((K i).rescaleJets s).smul 1
  let FU := jetKernelOneStepMaskedInput a.family a.mask KU
  let pin : Fin a.external := ⟨0, by have hn := a.nonconstant; change 2 ≤ a.external at hn; omega⟩
  have heven := fun i => (a.length i).symm ▸ a.even i
  have hpencil (θ : ℂ) :
      jetKernelOneStepUnitPairing s (2 * cΓ) (g.perturb δg θ).value =
        fun l m => ug l m + θ * uδ l m := by
    funext l m
    dsimp [ug, uδ, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing,
      JetKernelOneStepPairingData.perturb]
    ring
  have hnodes (j : Fin (a.pairs + 1)) :
      Summable (fun z : Fin (a.pairs + a.pairs) → JetLeg × (ℤ × ℤ) =>
        jetKernelOneStepInputProduct a.family FU (jetKernelOneStepOccurrences z α x) *
          renormalizedVertexCumulant a.family
            (jetKernelOneStepCovariance (fun l m => ug l m + v j * uδ l m) z)) := by
    let R := S.perturb T hd (v j) (hvd j)
    letI := R.normedGroup
    letI := R.innerSpace
    let I := fun _ : Fin (r + 1) => Unit
    let KK := fun (i : Fin (r + 1)) (_ : Unit) => K i
    have hKK (i : Fin (r + 1)) : (∑' t : I i, (KK i t).normAt κ ρ s) < ⊤ := by
      simpa only [tsum_fintype, Fintype.sum_unique, KK, JetKernel.FiniteAt] using hK i
    have hfull := jetKernelTreePhysical_joint_complete_summable a (g.perturb δg (v j))
      R.left R.right κ ρ s (2 * c₁) (2 * cΓ) hρ R.kappa_nonneg R.scale_pos
      R.line_pos.le R.gram_pos R.gram R.left_bound R.right_bound R.line_summable R.line_bound
      I KK hKK
    have hgram := jetKernelOneStep_unit_gram s (2 * cΓ) R.scale_pos R.gram_pos
      (g.perturb δg (v j)).value R.left R.right R.gram R.left_bound R.right_bound
    have hjoint := jetKernelTreeContraction_joint_summable_of_complete_majorant a.family heven
      (jetKernelOneStepUnitPairing s (2 * cΓ) (g.perturb δg (v j)).value)
      (jetKernelOneStepUnitVector s (2 * cΓ) R.left)
      (jetKernelOneStepUnitVector s (2 * cΓ) R.right) 1 (by norm_num)
      hgram.1 hgram.2.1 hgram.2.2 I
      (fun i _ => jetKernelOneStepMaskedInput a.family a.mask KU i)
      (fun _ y => (s ^ 2)⁻¹ * jetPositionWeight κ s y) pin hfull α x hx
      (mul_pos (inv_pos.mpr (sq_pos_of_pos R.scale_pos)) (Real.exp_pos _))
    have hi : Function.Injective (fun z : Fin (a.pairs + a.pairs) → JetLeg × (ℤ × ℤ) =>
        ((fun _ : Fin (r + 1) => ()), z)) := by
      intro z w hz
      exact congrArg Prod.snd hz
    have hh := hjoint.of_norm.comp_injective hi
    simpa only [hpencil, Function.comp_def] using hh
  obtain ⟨Q, hQ, hQt⟩ := jetPropagatorMark_contraction_polynomial_of_node_summable
    a.family heven ug uδ FU v hv α x hnodes
  let c : ℂ := ((((2 * cΓ) * s : ℝ) : ℂ)⁻¹) ^ a.pairs *
    (s : ℂ) ^ jetWordOrder α
  have hc : c ≠ 0 := by
    dsimp [c]
    apply mul_ne_zero
    · apply pow_ne_zero
      exact inv_ne_zero (by exact_mod_cast (mul_pos (by linarith [S.gram_pos]) S.scale_pos).ne')
    · exact pow_ne_zero _ (by exact_mod_cast S.scale_pos.ne')
  refine ⟨Polynomial.C (c⁻¹ * jetKernelOneStepDatumNormalization a.family) * Q, ?_, ?_⟩
  · by_cases hz : c⁻¹ * jetKernelOneStepDatumNormalization a.family = 0
    · simp [hz]
    · rw [Polynomial.degree_C_mul hz]
      exact hQ
  · intro θ
    rw [Polynomial.eval_mul, Polynomial.eval_C, hQt]
    have hh := jetKernelOneStep_masked_scaled_unit_transport a.family heven a.mask K
      (fun _ => 1) (g.perturb δg θ).value s (2 * cΓ) S.scale_pos α x
    simp only [Finset.prod_const_one, one_mul, hpencil] at hh
    change jetKernelOneStepDatumNormalization a.family *
      jetKernelOneStepContraction a.family (fun l m => ug l m + θ * uδ l m) FU α x =
        c * jetKernelOneStepNormalizedContraction a.family (g.perturb δg θ).value
          (jetKernelOneStepMaskedInput a.family a.mask K) α x at hh
    calc
      _ = c⁻¹ * (jetKernelOneStepDatumNormalization a.family *
          jetKernelOneStepContraction a.family (fun l m => ug l m + θ * uδ l m) FU α x) := by ring
      _ = _ := by rw [hh, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_physical_normalized_polynomial`

```lean
theorem jetPropagatorMark_physical_normalized_polynomial
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (a: JetKernelOneStepColorDatum (r + 1))
 (g δg: JetKernelOneStepPairingData p) (κ ρ s c₁ cΓ d: ℝ)
 (S: JetKernelTreeShellControl g κ s c₁ cΓ)
 (T: JetKernelTreeShellControl δg κ s (d * c₁) (d * cΓ))
 (hd: 0 < d) (hρ : 0 < ρ)
 (K: Fin (r + 1) → JetKernel p) (hK: ∀ i, (K i).FiniteAt κ ρ s)
 (v: Fin (a.pairs + 1) → ℂ) (hv: Function.Injective v)
 (hvd: ∀ j, ‖v j‖ ≤ d⁻¹)
 (α : Fin a.external → JetLeg) (x: Fin a.external → ℤ × ℤ)
 (hx: x ⟨0, by have hn := a.nonconstant; change 2 ≤ a.external at hn; omega⟩ = 0):
 ∃ P: Polynomial ℂ, P.degree < (a.pairs + 1 : ℕ) ∧ ∀ θ,
 P.eval θ = jetKernelOneStepNormalizedContraction a.family (g.perturb δg θ).value
 (jetKernelOneStepMaskedInput a.family a.mask K) α x
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
