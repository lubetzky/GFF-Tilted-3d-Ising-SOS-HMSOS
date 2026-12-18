-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksFullDatumPath
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksOneStepIdentification
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import Mathlib.Tactic

/-! # Actual one-shell beta analyticity and its Cauchy estimate

The untrimmed nonlinear kernel is summed in its full Banach chart.
The actual seven-coordinate symbol-jet readout is continuous linear,
so it preserves analyticity and normal convergence.
-/

public section
open Classical Metric
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The actual untrimmed nonlinear output is analytic and bounded by
the common doubled-constant envelope. -/
theorem jetPropagatorMark_oneStep_full_analytic
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
    (g δg : JetKernelOneStepPairingData p) (c₁ cΓ d ε x : ℝ) (ζ : ℂ)
    (S : JetKernelTreeShellControl g Q.κ (2 * Q.s) c₁ cΓ)
    (T : JetKernelTreeShellControl δg Q.κ (2 * Q.s) (d * c₁) (d * cΓ))
    (hd : 0 < d) (hx : 0 ≤ x) (hζ0 : ζ ≠ 0)
    (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * cΓ) / Q.ρ) ≤ 1)
    (V : JetKernel p) (hV : V.normAt Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal x)
    (hsmall : ((2 * c₁) / (2 * cΓ)) * x ≤ 1) :
    let M := 4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / Q.ρ) ^ 2 * x +
      2 * ((2 * c₁) / (2 * cΓ)) * x ^ 2
    ∃ F : ℂ → JetKernelTreeFullSpace p Q,
      DiffContOnCl ℂ F (ball 0 d⁻¹) ∧
      (∀ θ, ‖θ‖ ≤ d⁻¹ → (F θ).val =
        (jetKernelCanonicalIntegration (fun _ => g.perturb δg θ)).betaKernel 0 ζ V) ∧
      (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ M) ∧ ‖deriv F 0‖ ≤ d * M := by
  dsimp only
  let u := jetPropagatorMarkOneStepEnvelope V Q.κ Q.ρ (2 * Q.s) (2 * c₁) (2 * cΓ) ζ
  have hu := jetPropagatorMarkOneStepEnvelope_summable V Q.κ Q.ρ (2 * Q.s)
    (2 * c₁) (2 * cΓ) ε x ζ Q.rho_pos (by positivity [Q.scale_pos])
    (by positivity [S.line_pos]) (by positivity [S.gram_pos]) hx hε hζ hreserve hV hsmall
  have hp (t : JetPropagatorMarkOneStepIndex) :
      ∃ F : ℂ → JetKernelTreeFullSpace p Q, Differentiable ℂ F ∧
        (∀ θ, (F θ).val = jetPropagatorMarkOneStepDatum g δg V ζ θ t) ∧
        (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ u t) := by
    cases t with
    | inl z =>
      exact jetPropagatorMark_full_datum_path z.datum Q hκ.le g δg c₁ cΓ d ζ S T hd hζ0
        (fun _ => V) (fun _ => hV.trans_lt ENNReal.ofReal_lt_top)
    | inr t =>
      exact jetPropagatorMark_full_datum_path t.2 Q hκ.le g δg c₁ cΓ d ζ S T hd hζ0
        (fun _ => V) (fun _ => hV.trans_lt ENNReal.ofReal_lt_top)
  have hn t : 0 ≤ u t := by
    obtain ⟨F, _, _, hb⟩ := hp t
    exact (norm_nonneg (F 0)).trans (hb 0 (by simpa using (inv_pos.mpr hd).le))
  obtain ⟨F, hF, he, hb, hdF⟩ := jetPropagatorMark_normal_full_series Q
    (fun t θ => jetPropagatorMarkOneStepDatum g δg V ζ θ t) u d hd hu.1 hp
  refine ⟨F, hF, ?_, (fun θ hθ => (hb θ hθ).trans hu.2),
    hdF.trans (mul_le_mul_of_nonneg_left hu.2 hd.le)⟩
  intro θ hθ
  rw [he θ hθ]
  apply jetPropagatorMarkOneStepDatum_tsum_eq
  have hm := jetPropagatorMark_norm_sum_finite_of_envelope _ Q.κ Q.ρ (2 * Q.s)
    hκ.le (by positivity [Q.scale_pos]) u hu.1 hn
    (jetPropagatorMarkOneStepDatum_pretrim_le g δg Q.κ Q.ρ (2 * Q.s) c₁ cΓ d ζ S T hd
      Q.rho_pos hζ0 V (hV.trans_lt ENNReal.ofReal_lt_top) θ hθ)
  exact jetKernelTree_coefficient_summable_all _ Q.κ Q.ρ ((2 * Q.s) / 2) Q.rho_pos
    (by positivity [Q.scale_pos]) hm

/-- Actual one-shell beta analyticity and Cauchy, obtained through the continuous symbol-jet readout. -/
theorem jetPropagatorMark_oneStep_beta_analytic
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
    (g δg : JetKernelOneStepPairingData p) (c₁ cΓ d ε x : ℝ) (ζ : ℂ)
    (S : JetKernelTreeShellControl g Q.κ (2 * Q.s) c₁ cΓ)
    (T : JetKernelTreeShellControl δg Q.κ (2 * Q.s) (d * c₁) (d * cΓ))
    (hd : 0 < d) (hx : 0 ≤ x) (hζ0 : ζ ≠ 0)
    (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * cΓ) / Q.ρ) ≤ 1)
    (V : JetKernel p) (hV : V.normAt Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal x)
    (hsmall : ((2 * c₁) / (2 * cΓ)) * x ≤ 1) (hρ : 1 ≤ Q.ρ) :
    ∃ CL : ℝ, 0 < CL ∧
      let B := fun θ => jetFlowLocalEncode
        (((jetKernelCanonicalIntegration (fun _ => g.perturb δg θ)).betaKernel 0 ζ V).localReadout Q.s)
      let M := 4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / Q.ρ) ^ 2 * x +
        2 * ((2 * c₁) / (2 * cΓ)) * x ^ 2
      DiffContOnCl ℂ B (ball 0 d⁻¹) ∧
      (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖B θ‖ ≤ CL * Q.ρ⁻¹ ^ 2 * M) ∧
      ‖deriv B 0‖ ≤ d * (CL * Q.ρ⁻¹ ^ 2 * M) := by
  obtain ⟨F, hF, he, hb, _⟩ := jetPropagatorMark_oneStep_full_analytic Q hκ g δg c₁ cΓ d ε x ζ
    S T hd hx hζ0 hε hζ hreserve V hV hsmall
  obtain ⟨CL, L, hCL, hL, hLn⟩ := jetPropagatorMark_readout_clm (p := p) Q hκ hρ
  let B := fun θ => jetFlowLocalEncode
    (((jetKernelCanonicalIntegration (fun _ => g.perturb δg θ)).betaKernel 0 ζ V).localReadout Q.s)
  have hEq (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹) : B θ = L (F θ) := by
    rw [hL, he θ hθ]
  have hBF : DiffContOnCl ℂ (L ∘ F) (ball 0 d⁻¹) := L.differentiable.comp_diffContOnCl hF
  have hB : DiffContOnCl ℂ B (ball 0 d⁻¹) := by
    refine ⟨hBF.1.congr ?_, hBF.2.congr ?_⟩
    · intro θ hθ
      exact hEq θ (by simpa using ball_subset_closedBall hθ)
    · intro θ hθ
      exact hEq θ (by simpa using closure_ball_subset_closedBall hθ)
  have hnorm (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹) : ‖B θ‖ ≤ CL * Q.ρ⁻¹ ^ 2 *
      (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / Q.ρ) ^ 2 * x +
        2 * ((2 * c₁) / (2 * cΓ)) * x ^ 2) := by
    rw [hEq θ hθ]
    exact (hLn _).trans (mul_le_mul_of_nonneg_left (hb θ hθ) (by positivity))
  exact ⟨CL, hCL, hB, hnorm, jetPropagatorMark_cauchy_of_bound B d _ hd hB
    (fun θ hθ => hnorm θ (by simpa using sphere_subset_closedBall hθ))⟩

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_oneStep_full_analytic`

```lean
theorem jetPropagatorMark_oneStep_full_analytic
 {p: Fin 2 → ℝ × ℝ} (Q: JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
 (g δg: JetKernelOneStepPairingData p) (c₁ cΓ d ε x: ℝ) (ζ : ℂ)
 (S: JetKernelTreeShellControl g Q.κ (2 * Q.s) c₁ cΓ)
 (T: JetKernelTreeShellControl δg Q.κ (2 * Q.s) (d * c₁) (d * cΓ))
 (hd: 0 < d) (hx: 0 ≤ x) (hζ0 : ζ ≠ 0)
 (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
 (hreserve: 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * cΓ) / Q.ρ) ≤ 1)
 (V: JetKernel p) (hV: V.normAt Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal x)
 (hsmall: ((2 * c₁) / (2 * cΓ)) * x ≤ 1):
 let M := 4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / Q.ρ) ^ 2 * x +
 2 * ((2 * c₁) / (2 * cΓ)) * x ^ 2
 ∃ F: ℂ → JetKernelTreeFullSpace p Q,
 DiffContOnCl ℂ F (ball 0 d⁻¹) ∧
 (∀ θ, ‖θ‖ ≤ d⁻¹ → (F θ).val =
 (jetKernelCanonicalIntegration (fun _ => g.perturb δg θ)).betaKernel 0 ζ V) ∧
 (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ M) ∧ ‖deriv F 0‖ ≤ d * M
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_oneStep_beta_analytic`

```lean
theorem jetPropagatorMark_oneStep_beta_analytic
 {p: Fin 2 → ℝ × ℝ} (Q: JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
 (g δg: JetKernelOneStepPairingData p) (c₁ cΓ d ε x: ℝ) (ζ : ℂ)
 (S: JetKernelTreeShellControl g Q.κ (2 * Q.s) c₁ cΓ)
 (T: JetKernelTreeShellControl δg Q.κ (2 * Q.s) (d * c₁) (d * cΓ))
 (hd: 0 < d) (hx: 0 ≤ x) (hζ0 : ζ ≠ 0)
 (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
 (hreserve: 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * cΓ) / Q.ρ) ≤ 1)
 (V: JetKernel p) (hV: V.normAt Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal x)
 (hsmall: ((2 * c₁) / (2 * cΓ)) * x ≤ 1) (hρ : 1 ≤ Q.ρ):
 ∃ CL: ℝ, 0 < CL ∧
 let B := fun θ => jetFlowLocalEncode
 (((jetKernelCanonicalIntegration (fun _ => g.perturb δg θ)).betaKernel 0 ζ V).localReadout Q.s)
 let M := 4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / Q.ρ) ^ 2 * x +
 2 * ((2 * c₁) / (2 * cΓ)) * x ^ 2
 DiffContOnCl ℂ B (ball 0 d⁻¹) ∧
 (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖B θ‖ ≤ CL * Q.ρ⁻¹ ^ 2 * M) ∧
 ‖deriv B 0‖ ≤ d * (CL * Q.ρ⁻¹ ^ 2 * M)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
