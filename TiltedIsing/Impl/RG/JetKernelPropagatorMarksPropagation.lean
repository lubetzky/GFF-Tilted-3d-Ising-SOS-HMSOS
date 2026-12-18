-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowStatements
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksCauchy
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic

/-!
# Propagating the Cauchy mark

The proof of Proposition 5.21 [`prop:conditional-beta-comparison`]. This is the analytic
propagation step. The map B is the actual beta map in its
normed presentation, not a separately postulated bounded functional.
The inserted irrelevant family eta is measured BEFORE propagation.
A physical shell insertion must be identified with eta separately.
-/

public section
open Classical Metric
namespace TiltedIsing.Impl.RG

/-- `hP` is literally `JetFlowProposition2Statement`.
For every analytic irrelevant insertion eta through zero on the disc
of radius 1/d, a boundary bound R yields d*R by Cauchy, followed by
CMark*2^(-alpha*j) by the INITIAL-direction derivative of that exact
statement. The existential B retains its actual canonical beta
identification on a neighborhood. This applies to a suffix history
with j equal to the number of scales remaining after insertion. -/
theorem jetPropagatorMark_propagation_of_proposition2
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (CMark : ℝ)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (j : ℕ) (δ : ℝ)
    (E : ℕ → Type*) [∀ h, NormedAddCommGroup (E h)] [∀ h, NormedSpace ℂ (E h)]
    (chart : ∀ h, JetFlowNormedChart (E h) p C.κ C.ρ (infraredScale D h))
    (hP : JetFlowProposition2Statement C CMark g D H V₀ j δ E chart)
    (hC : 0 ≤ CMark) :
    ∃ (x₀ : E 0) (B : JetFlowVariables (E 0) j → JetFlowLocalVector),
      (chart 0).kernel x₀ = V₀.trim D 0 ∧
      (∃ r : ℝ, 0 < r ∧ ∀ x, ‖x‖ < r →
        B x = jetFlowLocalEncode (jetFlowBetaFrom (jetKernelCanonicalIntegration g)
          D (jetFlowHistoryAdd H j x.2) ((chart 0).kernel (x₀ + x.1)) j)) ∧
      ∀ (η : ℂ → E 0) (d R : ℝ), 0 < d → η 0 = 0 →
        DiffContOnCl ℂ η (ball 0 d⁻¹) →
        (∀ θ ∈ sphere (0 : ℂ) d⁻¹, ‖η θ‖ ≤ R) →
        ‖deriv (fun θ => B (η θ, 0)) 0‖ ≤ CMark * jetFlowDecay ^ j * (d * R) := by
  obtain ⟨x₀, hx₀, F, B, hmodel, hF, hB, hF₂, hDF, hDB, hrest⟩ := hP
  refine ⟨x₀, B, hx₀, ?_, ?_⟩
  · obtain ⟨r, hr, hm⟩ := hmodel
    exact ⟨r, hr, fun x hx => (hm x hx).2⟩
  · intro η d R hd hη₀ hη hR
    have hηd : DifferentiableAt ℂ η 0 :=
      hη.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (by
        simpa only [mem_ball, dist_self] using inv_pos.mpr hd))
    have hp := hηd.hasDerivAt.prodMk (hasDerivAt_const (0 : ℂ)
      (0 : Fin (j + 1) → JetFlowLocalVector × ℂ))
    have hb := hB.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hp (by rw [hη₀]; rfl)
    have heq : deriv (fun θ => B (η θ, 0)) 0 =
        fderiv ℂ B 0 (deriv η 0, 0) := hb.deriv
    rw [heq]
    exact (hDB (deriv η 0)).trans (mul_le_mul_of_nonneg_left
      (jetPropagatorMark_cauchy_of_bound η d R hd hη hR)
      (mul_nonneg hC (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)))

end TiltedIsing.Impl.RG

/-!
## Statements

### `jetPropagatorMark_propagation_of_proposition2`

```lean
theorem jetPropagatorMark_propagation_of_proposition2
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (CMark : ℝ)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (j : ℕ) (δ : ℝ)
    (E : ℕ → Type*) [∀ h, NormedAddCommGroup (E h)] [∀ h, NormedSpace ℂ (E h)]
    (chart : ∀ h, JetFlowNormedChart (E h) p C.κ C.ρ (infraredScale D h))
    (hP : JetFlowProposition2Statement C CMark g D H V₀ j δ E chart)
    (hC : 0 ≤ CMark) :
    ∃ (x₀ : E 0) (B : JetFlowVariables (E 0) j → JetFlowLocalVector),
      (chart 0).kernel x₀ = V₀.trim D 0 ∧
      (∃ r : ℝ, 0 < r ∧ ∀ x, ‖x‖ < r →
        B x = jetFlowLocalEncode (jetFlowBetaFrom (jetKernelCanonicalIntegration g)
          D (jetFlowHistoryAdd H j x.2) ((chart 0).kernel (x₀ + x.1)) j)) ∧
      ∀ (η : ℂ → E 0) (d R : ℝ), 0 < d → η 0 = 0 →
        DiffContOnCl ℂ η (ball 0 d⁻¹) →
        (∀ θ ∈ sphere (0 : ℂ) d⁻¹, ‖η θ‖ ≤ R) →
        ‖deriv (fun θ => B (η θ, 0)) 0‖ ≤ CMark * jetFlowDecay ^ j * (d * R)
```

Quantifiers: the displayed binders, in order.
Conclusion: the displayed proposition (or definition body).
Source clauses and scope: the declaration docstring immediately above.
This statement does not claim a source node has been proved.

-/
