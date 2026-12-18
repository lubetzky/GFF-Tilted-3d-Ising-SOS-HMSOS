-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksConvexControl
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksPropositionFour
public import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic

/-! # Convex-interpolation propagator marks

The same doubled shell certificate works at every real interpolation
point. The affine difference is the insertion direction, and recentering
identifies its derivative with that of the original interpolation.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- Pairings are determined by their actual two-point values. -/
theorem jetPropagatorMark_pairing_ext
    {p : Fin 2 → ℝ × ℝ} {g h : JetKernelOneStepPairingData p}
    (he : g.value = h.value) : g = h := by
  cases g
  cases h
  cases he
  rfl

/-- Recenter the affine pencil at any complex interpolation parameter. -/
theorem jetPropagatorMarkConvex_recenter
    {p : Fin 2 → ℝ × ℝ} (g₀ g₁ : JetKernelOneStepPairingData p) (t θ : ℂ) :
    jetPropagatorMarkConvex g₀ g₁ (t + θ) =
      (jetPropagatorMarkConvex g₀ g₁ t).perturb (g₁.perturb g₀ (-1)) θ := by
  apply jetPropagatorMark_pairing_ext
  funext l m
  simp only [jetPropagatorMarkConvex_value, JetKernelOneStepPairingData.perturb]
  ring

/-- The actual convex-interpolation suffix derivative, with its shell and analytic premises discharged. -/
theorem jetPropagatorMark_convex_suffix_of_proposition2
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (CMark : ℝ)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (k n : ℕ) (δ : ℝ) :
    let Q := jetPropagatorMarkSuffixQ C D k
    ∀ (A : JetPropagatorMarkSuffixSpace p C D k 0)
      (g₀ g₁ : JetKernelOneStepPairingData p) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
      (d ε x : ℝ) (ζ : ℂ)
      (S₀ : JetKernelTreeShellControl g₀ Q.κ (2 * Q.s) (C.c₁ / 2) (C.cΓ / 2))
      (S₁ : JetKernelTreeShellControl g₁ Q.κ (2 * Q.s) (C.c₁ / 2) (C.cΓ / 2))
      (T : JetKernelTreeShellControl (g₁.perturb g₀ (-1)) Q.κ (2 * Q.s) (d * C.c₁) (d * C.cΓ)),
      0 < d → 0 ≤ x → ζ ≠ 0 → ε ≤ 1 / 96 → ‖ζ - 1‖ ≤ ε →
      1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * C.cΓ) / Q.ρ) ≤ 1 →
      ∀ V : JetKernel p, V.normAt Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal x →
      ((2 * C.c₁) / (2 * C.cΓ)) * x ≤ 1 → 2 * infraredScale D k ≤ 1 →
      (∀ L : JetKernel p, (L.trim D k).normAt Q.κ Q.ρ Q.s ≤
        ENNReal.ofReal C.cR * L.pretrimNorm Q.κ Q.ρ (2 * Q.s)) →
      JetFlowProposition2Statement C CMark (fun h => g (k + h))
        (jetPropagatorMarkShiftShell D k) (jetPropagatorMarkShiftHistory H k)
        (A.val.add (((jetKernelCanonicalIntegration (fun _ => (jetPropagatorMarkConvex g₀ g₁ (t : ℂ)).perturb (g₁.perturb g₀ (-1)) 0)).betaKernel 0 ζ V).trim D k))
        n δ (JetPropagatorMarkSuffixSpace p C D k)
        (jetKernelTreeFlowChart p C (jetPropagatorMarkShiftShell D k)) →
      0 ≤ CMark →
      ‖deriv (fun θ => jetFlowLocalEncode
        (jetFlowBetaSuffix (jetKernelCanonicalIntegration g) D H k
          (A.val.add (((jetKernelCanonicalIntegration (fun _ => jetPropagatorMarkConvex g₀ g₁ θ)).betaKernel 0 ζ V).trim D k)) n)) (t : ℂ)‖ ≤
        (2 * CMark * C.cR * (4 * jetKernelOneStepSelfConstant *
          (Real.sqrt (2 * C.cΓ) / Q.ρ) ^ 2 + 2) / jetFlowDecay) *
          d * jetFlowDecay ^ (n + 1) * x := by
  dsimp only
  intro A g₀ g₁ t ht ht1 d ε x ζ S₀ S₁ T hd hx hζ0 hε hζ hreserve V hV hsmall hk htrim hP hC
  let Q := jetPropagatorMarkSuffixQ C D k
  have S : JetKernelTreeShellControl (jetPropagatorMarkConvex g₀ g₁ (t : ℂ)) Q.κ (2 * Q.s) C.c₁ C.cΓ := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using S₀.convex S₁ t ht ht1
  have hb := jetPropagatorMark_suffix_linear_of_proposition2 C CMark g D H k n δ
    A (jetPropagatorMarkConvex g₀ g₁ (t : ℂ)) (g₁.perturb g₀ (-1)) d ε x ζ S T hd hx hζ0 hε hζ
    hreserve V hV hsmall hk htrim hP hC
  have he : (fun θ => jetFlowLocalEncode
      (jetFlowBetaSuffix (jetKernelCanonicalIntegration g) D H k
        (A.val.add (((jetKernelCanonicalIntegration (fun _ =>
          (jetPropagatorMarkConvex g₀ g₁ (t : ℂ)).perturb (g₁.perturb g₀ (-1)) θ)).betaKernel 0 ζ V).trim D k)) n)) =
      (fun θ => jetFlowLocalEncode
        (jetFlowBetaSuffix (jetKernelCanonicalIntegration g) D H k
          (A.val.add (((jetKernelCanonicalIntegration (fun _ => jetPropagatorMarkConvex g₀ g₁ ((t : ℂ) + θ))).betaKernel 0 ζ V).trim D k)) n)) := by
    funext θ
    rw [← jetPropagatorMarkConvex_recenter]
  rw [he] at hb
  let f := fun z => jetFlowLocalEncode
    (jetFlowBetaSuffix (jetKernelCanonicalIntegration g) D H k
      (A.val.add (((jetKernelCanonicalIntegration (fun _ => jetPropagatorMarkConvex g₀ g₁ z)).betaKernel 0 ζ V).trim D k)) n)
  change ‖deriv (fun θ => f ((t : ℂ) + θ)) 0‖ ≤ _ at hb
  have hd := deriv_comp_const_add f (t : ℂ) (0 : ℂ)
  rw [add_zero] at hd
  rw [hd] at hb
  exact hb

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_pairing_ext`

```lean
theorem jetPropagatorMark_pairing_ext
 {p: Fin 2 → ℝ × ℝ} {g h: JetKernelOneStepPairingData p}
 (he: g.value = h.value): g = h
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMarkConvex_recenter`

```lean
theorem jetPropagatorMarkConvex_recenter
 {p: Fin 2 → ℝ × ℝ} (g₀ g₁ : JetKernelOneStepPairingData p) (t θ : ℂ):
 jetPropagatorMarkConvex g₀ g₁ (t + θ) =
 (jetPropagatorMarkConvex g₀ g₁ t).perturb (g₁.perturb g₀ (-1)) θ
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_convex_suffix_of_proposition2`

```lean
theorem jetPropagatorMark_convex_suffix_of_proposition2
 {p: Fin 2 → ℝ × ℝ} (C: JetFlowConstants) (CMark: ℝ)
 (g: ℕ → JetKernelOneStepPairingData p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) (k n: ℕ) (δ : ℝ):
 let Q := jetPropagatorMarkSuffixQ C D k
 ∀ (A: JetPropagatorMarkSuffixSpace p C D k 0)
 (g₀ g₁ : JetKernelOneStepPairingData p) (t: ℝ) (ht: 0 ≤ t) (ht1 : t ≤ 1)
 (d ε x: ℝ) (ζ : ℂ)
 (S₀ : JetKernelTreeShellControl g₀ Q.κ (2 * Q.s) (C.c₁ / 2) (C.cΓ / 2))
 (S₁ : JetKernelTreeShellControl g₁ Q.κ (2 * Q.s) (C.c₁ / 2) (C.cΓ / 2))
 (T: JetKernelTreeShellControl (g₁.perturb g₀ (-1)) Q.κ (2 * Q.s) (d * C.c₁) (d * C.cΓ)),
 0 < d → 0 ≤ x → ζ ≠ 0 → ε ≤ 1 / 96 → ‖ζ - 1‖ ≤ ε →
 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * C.cΓ) / Q.ρ) ≤ 1 →
 ∀ V: JetKernel p, V.normAt Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal x →
 ((2 * C.c₁) / (2 * C.cΓ)) * x ≤ 1 → 2 * infraredScale D k ≤ 1 →
 (∀ L: JetKernel p, (L.trim D k).normAt Q.κ Q.ρ Q.s ≤
 ENNReal.ofReal C.cR * L.pretrimNorm Q.κ Q.ρ (2 * Q.s)) →
 JetFlowProposition2Statement C CMark (fun h => g (k + h))
 (jetPropagatorMarkShiftShell D k) (jetPropagatorMarkShiftHistory H k)
 (A.val.add (((jetKernelCanonicalIntegration (fun _ => (jetPropagatorMarkConvex g₀ g₁ (t: ℂ)).perturb (g₁.perturb g₀ (-1)) 0)).betaKernel 0 ζ V).trim D k))
 n δ (JetPropagatorMarkSuffixSpace p C D k)
 (jetKernelTreeFlowChart p C (jetPropagatorMarkShiftShell D k)) →
 0 ≤ CMark →
 ‖deriv (fun θ => jetFlowLocalEncode
 (jetFlowBetaSuffix (jetKernelCanonicalIntegration g) D H k
 (A.val.add (((jetKernelCanonicalIntegration (fun _ => jetPropagatorMarkConvex g₀ g₁ θ)).betaKernel 0 ζ V).trim D k)) n)) (t: ℂ)‖ ≤
 (2 * CMark * C.cR * (4 * jetKernelOneStepSelfConstant *
 (Real.sqrt (2 * C.cΓ) / Q.ρ) ^ 2 + 2) / jetFlowDecay) *
 d * jetFlowDecay ^ (n + 1) * x
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
