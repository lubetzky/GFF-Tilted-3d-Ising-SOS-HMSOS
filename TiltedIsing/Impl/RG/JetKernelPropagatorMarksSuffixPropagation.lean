-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksShift
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksPropagation
import Mathlib.Tactic

/-!
# A marked insertion propagates on any absolute suffix

The proof of Proposition 5.21 [`prop:conditional-beta-comparison`]. The upstream hypothesis is
the exact existing statement for the shifted shell data.
The model readout is identified with the original absolute-scale
suffix before the Cauchy/Fréchet bound is applied.
-/

public section
open Metric
namespace TiltedIsing.Impl.RG

/-- A zero history increment preserves the actual prescribed history. -/
theorem jetPropagatorMark_historyAdd_zero (H : JetKernelPrescribedHistory) (n : ℕ) :
    jetFlowHistoryAdd H n 0 = H := by
  rcases H with ⟨L,Z⟩
  have hL : (jetFlowHistoryAdd ⟨L,Z⟩ n 0).localCoefficients = L := by
    funext h
    dsimp only [jetFlowHistoryAdd]
    split_ifs
    · simp only [Pi.zero_apply, Prod.fst_zero, add_zero]
      cases L h
      rfl
    · rfl
  have hZ : (jetFlowHistoryAdd ⟨L,Z⟩ n 0).normalization = Z := by
    funext h
    dsimp only [jetFlowHistoryAdd]
    split_ifs <;> simp
  exact congrArg₂ JetKernelPrescribedHistory.mk hL hZ

/-- Exact propagation after a restart at absolute scale k.
The path eta is an initial insertion in the genuine scale-k chart;
its analyticity and boundary bound are the separate one-shell Cauchy
ingredient. No derivative bound for the suffix is assumed. -/
theorem jetPropagatorMark_suffix_propagation_of_proposition2
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (CMark : ℝ)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (I : JetKernel p) (k n : ℕ) (δ : ℝ)
    (E : ℕ → Type*) [∀ h, NormedAddCommGroup (E h)] [∀ h, NormedSpace ℂ (E h)]
    (chart : ∀ h, JetFlowNormedChart (E h) p C.κ C.ρ
      (infraredScale (jetPropagatorMarkShiftShell D k) h))
    (hP : JetFlowProposition2Statement C CMark (fun h => g (k + h))
      (jetPropagatorMarkShiftShell D k) (jetPropagatorMarkShiftHistory H k)
        I n δ E chart) (hI : I.IsIrrelevant) (hC : 0 ≤ CMark) :
    ∃ (x₀ : E 0) (B : JetFlowVariables (E 0) n → JetFlowLocalVector),
      (chart 0).kernel x₀ = I ∧
      (∃ r : ℝ, 0 < r ∧ ∀ v : E 0, ‖v‖ < r →
        B (v, 0) = jetFlowLocalEncode
          (jetFlowBetaSuffix (jetKernelCanonicalIntegration g) D H k
            ((chart 0).kernel (x₀ + v)) n)) ∧
      ∀ (η : ℂ → E 0) (d R : ℝ), 0 < d → η 0 = 0 →
        DiffContOnCl ℂ η (ball 0 d⁻¹) →
        (∀ θ ∈ sphere (0 : ℂ) d⁻¹, ‖η θ‖ ≤ R) →
        ‖deriv (fun θ => B (η θ, 0)) 0‖ ≤ CMark * jetFlowDecay ^ n * (d * R) := by
  obtain ⟨x₀, B, hx₀, hmodel, hderiv⟩ := jetPropagatorMark_propagation_of_proposition2
    C CMark (fun h => g (k + h)) (jetPropagatorMarkShiftShell D k)
      (jetPropagatorMarkShiftHistory H k) I n δ E chart hP hC
  refine ⟨x₀, B, hx₀.trans (hI.trim_eq _ _), ?_, hderiv⟩
  obtain ⟨r, hr, hm⟩ := hmodel
  refine ⟨r, hr, ?_⟩
  intro v hv
  have hh := hm (v,0) (by simpa using hv)
  rw [jetPropagatorMark_historyAdd_zero, jetPropagatorMarkShift_betaFrom] at hh
  exact hh

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetPropagatorMark_historyAdd_zero`

```lean
theorem jetPropagatorMark_historyAdd_zero (H : JetKernelPrescribedHistory) (n : ℕ) :
    jetFlowHistoryAdd H n 0 = H
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetPropagatorMark_suffix_propagation_of_proposition2`

```lean
theorem jetPropagatorMark_suffix_propagation_of_proposition2
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (CMark : ℝ)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (I : JetKernel p) (k n : ℕ) (δ : ℝ)
    (E : ℕ → Type*) [∀ h, NormedAddCommGroup (E h)] [∀ h, NormedSpace ℂ (E h)]
    (chart : ∀ h, JetFlowNormedChart (E h) p C.κ C.ρ
      (infraredScale (jetPropagatorMarkShiftShell D k) h))
    (hP : JetFlowProposition2Statement C CMark (fun h => g (k + h))
      (jetPropagatorMarkShiftShell D k) (jetPropagatorMarkShiftHistory H k)
        I n δ E chart) (hI : I.IsIrrelevant) (hC : 0 ≤ CMark) :
    ∃ (x₀ : E 0) (B : JetFlowVariables (E 0) n → JetFlowLocalVector),
      (chart 0).kernel x₀ = I ∧
      (∃ r : ℝ, 0 < r ∧ ∀ v : E 0, ‖v‖ < r →
        B (v, 0) = jetFlowLocalEncode
          (jetFlowBetaSuffix (jetKernelCanonicalIntegration g) D H k
            ((chart 0).kernel (x₀ + v)) n)) ∧
      ∀ (η : ℂ → E 0) (d R : ℝ), 0 < d → η 0 = 0 →
        DiffContOnCl ℂ η (ball 0 d⁻¹) →
        (∀ θ ∈ sphere (0 : ℂ) d⁻¹, ‖η θ‖ ≤ R) →
        ‖deriv (fun θ => B (η θ, 0)) 0‖ ≤ CMark * jetFlowDecay ^ n * (d * R)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
