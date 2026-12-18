-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksOneStepIdentification
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksSuffixPropagation
import Mathlib.Tactic

/-! # Discharging the one-shell premises in the suffix Cauchy estimate

The analytic insertion and its boundary bound are constructed from the
actual canonical selected series. The only flow-derivative dependency
is the exact statement for the genuine absolute suffix.
-/

public section
open Classical Metric Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

/-- The actual norm parameters at the absolute restart scale. -/
@[expose] noncomputable def jetPropagatorMarkSuffixQ
    (C : JetFlowConstants) (D : InfraredShellData) (k : ℕ) :=
  jetKernelTreeFlowNormParameters C (jetPropagatorMarkShiftShell D k) 0

/-- The actual scale-dependent full irrelevant spaces on the suffix. -/
abbrev JetPropagatorMarkSuffixSpace (p : Fin 2 → ℝ × ℝ)
    (C : JetFlowConstants) (D : InfraredShellData) (k h : ℕ) :=
  JetKernelTreeFlowSpace p C (jetPropagatorMarkShiftShell D k) h

/-- Cauchy propagation for any analytic first output: the increment
through zero and its boundary bound are conclusions, rather than premises.
The actual suffix beta, not just its local derivative model, is estimated. -/
theorem jetPropagatorMark_suffix_from_bounded_output_of_proposition2
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (CMark : ℝ)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (k n : ℕ) (δ d R : ℝ) (hd : 0 < d)
    (A : JetPropagatorMarkSuffixSpace p C D k 0)
    (F : ℂ → JetPropagatorMarkSuffixSpace p C D k 0)
    (hF : DiffContOnCl ℂ F (ball 0 d⁻¹))
    (hb : ∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ R)
    (hP : JetFlowProposition2Statement C CMark (fun h => g (k + h))
      (jetPropagatorMarkShiftShell D k) (jetPropagatorMarkShiftHistory H k)
      (A + F 0).val n δ (JetPropagatorMarkSuffixSpace p C D k)
      (jetKernelTreeFlowChart p C (jetPropagatorMarkShiftShell D k))) (hC : 0 ≤ CMark) :
    ‖deriv (fun θ => jetFlowLocalEncode
      (jetFlowBetaSuffix (jetKernelCanonicalIntegration g) D H k (A + F θ).val n)) 0‖ ≤
        CMark * jetFlowDecay ^ n * (d * (2 * R)) := by
  obtain ⟨x₀, B, hx₀, hmodel, hderiv⟩ :=
    jetPropagatorMark_suffix_propagation_of_proposition2 C CMark g D H (A + F 0).val k n δ
      (JetPropagatorMarkSuffixSpace p C D k)
      (jetKernelTreeFlowChart p C (jetPropagatorMarkShiftShell D k)) hP (A + F 0).property.1 hC
  obtain ⟨r, hr, hm⟩ := hmodel
  have hx : x₀ = A + F 0 := Subtype.ext hx₀
  let η := fun θ => F θ - F 0
  have hη0 : η 0 = 0 := sub_self _
  have hη : DiffContOnCl ℂ η (ball 0 d⁻¹) := hF.sub_const (F 0)
  have hR (θ : ℂ) (hθ : θ ∈ sphere (0 : ℂ) d⁻¹) : ‖η θ‖ ≤ 2 * R := by
    have hθ' : ‖θ‖ ≤ d⁻¹ := by simpa using sphere_subset_closedBall hθ
    exact (norm_sub_le _ _).trans (by linarith [hb θ hθ', hb 0 (by simpa using (inv_pos.mpr hd).le)])
  have hdB := hderiv η d (2 * R) hd hη0 hη hR
  have hc : ContinuousAt η 0 :=
    (hη.differentiableAt isOpen_ball (by simpa using inv_pos.mpr hd)).continuousAt
  have hev : ∀ᶠ θ in 𝓝 (0 : ℂ), ‖η θ‖ < r := by
    have hh := hc.eventually (Metric.ball_mem_nhds (η 0) hr)
    simpa only [hη0, mem_ball, dist_zero_right] using hh
  have he : (fun θ => B (η θ, 0)) =ᶠ[𝓝 (0 : ℂ)]
      (fun θ => jetFlowLocalEncode
        (jetFlowBetaSuffix (jetKernelCanonicalIntegration g) D H k (A + F θ).val n)) := by
    filter_upwards [hev] with θ hθ
    rw [hm (η θ) hθ, hx]
    have hh : A + F 0 + η θ = A + F θ := by dsimp [η]; abel
    rw [hh]
    rfl
  rw [he.deriv_eq] at hdB
  exact hdB

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_suffix_from_bounded_output_of_proposition2`

```lean
theorem jetPropagatorMark_suffix_from_bounded_output_of_proposition2
 {p: Fin 2 → ℝ × ℝ} (C: JetFlowConstants) (CMark: ℝ)
 (g: ℕ → JetKernelOneStepPairingData p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) (k n: ℕ) (δ d R: ℝ) (hd: 0 < d)
 (A: JetPropagatorMarkSuffixSpace p C D k 0)
 (F: ℂ → JetPropagatorMarkSuffixSpace p C D k 0)
 (hF: DiffContOnCl ℂ F (ball 0 d⁻¹))
 (hb: ∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ R)
 (hP: JetFlowProposition2Statement C CMark (fun h => g (k + h))
 (jetPropagatorMarkShiftShell D k) (jetPropagatorMarkShiftHistory H k)
 (A + F 0).val n δ (JetPropagatorMarkSuffixSpace p C D k)
 (jetKernelTreeFlowChart p C (jetPropagatorMarkShiftShell D k))) (hC: 0 ≤ CMark):
 ‖deriv (fun θ => jetFlowLocalEncode
 (jetFlowBetaSuffix (jetKernelCanonicalIntegration g) D H k (A + F θ).val n)) 0‖ ≤
 CMark * jetFlowDecay ^ n * (d * (2 * R))
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
