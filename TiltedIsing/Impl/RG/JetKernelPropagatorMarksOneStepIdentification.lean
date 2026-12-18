-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksOneStepAnalytic
public import TiltedIsing.Impl.RG.JetKernelTreeTrimTsum
public import TiltedIsing.Impl.RG.JetKernelFlowBetaBound
import Mathlib.Tactic

/-! # Identifying the normally convergent one-shell series

The selected series is the actual normalized nonlinear integration,
including contracted one-input terms and all branching arities.
-/

public section
open Classical Metric
open scoped BigOperators
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Exact signed identification before trimming. Joint coefficient
summability is only the regrouping condition of this algebra helper. -/
theorem jetPropagatorMarkOneStepDatum_tsum_eq
    {p : Fin 2 → ℝ × ℝ} (g δg : JetKernelOneStepPairingData p)
    (V : JetKernel p) (ζ θ : ℂ)
    (hc : ∀ n a z, Summable (fun t =>
      (jetPropagatorMarkOneStepDatum g δg V ζ θ t).value n a z)) :
    JetKernel.tsum (jetPropagatorMarkOneStepDatum g δg V ζ θ) =
      (jetKernelCanonicalIntegration (fun _ => g.perturb δg θ)).betaKernel 0 ζ V := by
  apply JetKernel.ext_value
  funext n a z
  have hh := hc n a z
  change Summable (fun t : JetKernelOneStepCanonicalSelfIndex ⊕
    (Σ r : ℕ, JetKernelOneStepColorDatum (r + 2)) =>
      (jetPropagatorMarkOneStepDatum g δg V ζ θ t).value n a z) at hh
  have hl := hh.comp_injective Sum.inl_injective
  have hr := hh.comp_injective Sum.inr_injective
  change (∑' t : JetKernelOneStepCanonicalSelfIndex ⊕
    (Σ r : ℕ, JetKernelOneStepColorDatum (r + 2)),
      (jetPropagatorMarkOneStepDatum g δg V ζ θ t).value n a z) = _
  rw [hl.tsum_sum hr]
  have hsig := hr.tsum_sigma' (fun r => hr.comp_injective
    (fun a b h => by simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using h))
  dsimp only [Function.comp_def] at hsig
  rw [hsig]
  simp only [jetPropagatorMarkOneStepDatum, jetPropagatorMarkNormalizedDatum,
    JetKernelIntegration.betaKernel, jetKernelCanonicalIntegration,
    JetKernelIntegration.selfPart, JetKernelIntegration.branchingPart,
    JetKernel.oneStepCanonicalSelf, JetKernel.tsum, JetKernel.normalize,
    JetKernel.smul, JetKernel.add, Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
    tsum_mul_left, tsum_mul_right, mul_add]

/-- The physical selected terms share one common envelope throughout
the closed perturbation disc. -/
theorem jetPropagatorMarkOneStepDatum_pretrim_le
    {p : Fin 2 → ℝ × ℝ} (g δg : JetKernelOneStepPairingData p)
    (κ ρ s c₁ cΓ d : ℝ) (ζ : ℂ)
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (T : JetKernelTreeShellControl δg κ s (d * c₁) (d * cΓ))
    (hd : 0 < d) (hρ : 0 < ρ) (hζ : ζ ≠ 0)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s) (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹) :
    ∀ t, (jetPropagatorMarkOneStepDatum g δg V ζ θ t).pretrimNorm κ ρ s ≤
      ENNReal.ofReal (jetPropagatorMarkOneStepEnvelope V κ ρ s (2 * c₁) (2 * cΓ) ζ t) := by
  intro t
  cases t with
  | inl z =>
    exact jetPropagatorMarkNormalizedDatum_pretrim_bound z.datum g δg κ ρ s c₁ cΓ d ζ
      S T hd hρ hζ (fun _ => V) (fun _ => hV) θ hθ
  | inr t =>
    exact jetPropagatorMarkNormalizedDatum_pretrim_bound t.2 g δg κ ρ s c₁ cΓ d ζ
      S T hd hρ hζ (fun _ => V) (fun _ => hV) θ hθ

/-- A common summable pretrim envelope supplies the positive norm
needed for signed regrouping and infinite trimming. -/
theorem jetPropagatorMark_norm_sum_finite_of_envelope
    {p : Fin 2 → ℝ × ℝ} {I : Type*} (K : I → JetKernel p)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (u : I → ℝ) (hu : Summable u) (hn : ∀ i, 0 ≤ u i)
    (hb : ∀ i, (K i).pretrimNorm κ ρ s ≤ ENNReal.ofReal (u i)) :
    (∑' i, (K i).normAt κ ρ (s / 2)) < ⊤ := by
  apply jetKernelTree_sum_normAt_half_lt_top_of_pretrim K κ ρ s hκ hs.le
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum hb)
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hu]
  exact ENNReal.ofReal_lt_top

/-- Identification after trimming: normal convergence justifies both
the datum regrouping and the infinite Taylor interchange. -/
theorem jetPropagatorMarkOneStepDatum_trim_tsum_eq
    {p : Fin 2 → ℝ × ℝ} (g δg : JetKernelOneStepPairingData p)
    (V : JetKernel p) (ζ θ : ℂ) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : JetPropagatorMarkOneStepIndex → ℝ) (hu : Summable u) (hn : ∀ t, 0 ≤ u t)
    (hb : ∀ t, (jetPropagatorMarkOneStepDatum g δg V ζ θ t).pretrimNorm κ ρ s ≤
      ENNReal.ofReal (u t))
    (D : InfraredShellData) (k : ℕ) (hk : 2 * infraredScale D k ≤ 1) :
    JetKernel.tsum (fun t => (jetPropagatorMarkOneStepDatum g δg V ζ θ t).trim D k) =
      ((jetKernelCanonicalIntegration (fun _ => g.perturb δg θ)).betaKernel 0 ζ V).trim D k := by
  have hf := jetPropagatorMark_norm_sum_finite_of_envelope _ κ ρ s hκ.le hs u hu hn hb
  have hc := jetKernelTree_coefficient_summable_all _ κ ρ (s / 2) hρ (by positivity) hf
  rw [← jetKernelTree_trim_tsum_of_sum_normAt_lt_top _ κ ρ (s / 2) hκ hρ (by positivity) hf D k hk]
  rw [jetPropagatorMarkOneStepDatum_tsum_eq g δg V ζ θ hc]

/-- Analyticity and the Cauchy estimate for the actual trimmed nonlinear one-step output. -/
theorem jetPropagatorMark_oneStep_analytic
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
    (g δg : JetKernelOneStepPairingData p) (c₁ cΓ d ε x : ℝ) (ζ : ℂ)
    (S : JetKernelTreeShellControl g Q.κ (2 * Q.s) c₁ cΓ)
    (T : JetKernelTreeShellControl δg Q.κ (2 * Q.s) (d * c₁) (d * cΓ))
    (hd : 0 < d) (hx : 0 ≤ x) (hζ0 : ζ ≠ 0)
    (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * cΓ) / Q.ρ) ≤ 1)
    (V : JetKernel p) (hV : V.normAt Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal x)
    (hsmall : ((2 * c₁) / (2 * cΓ)) * x ≤ 1)
    (D : InfraredShellData) (k : ℕ) (hk : 2 * infraredScale D k ≤ 1)
    (CR : ℝ) (hCR : 0 ≤ CR)
    (htrim : ∀ L : JetKernel p, (L.trim D k).normAt Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal CR * L.pretrimNorm Q.κ Q.ρ (2 * Q.s)) :
    let M := CR * (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / Q.ρ) ^ 2 * x +
      2 * ((2 * c₁) / (2 * cΓ)) * x ^ 2)
    ∃ F : ℂ → JetKernelTreeFiniteSpace p Q,
      DiffContOnCl ℂ F (ball 0 d⁻¹) ∧
      (∀ θ, ‖θ‖ ≤ d⁻¹ → (F θ).val = ((jetKernelCanonicalIntegration (fun _ => g.perturb δg θ)).betaKernel 0 ζ V).trim D k) ∧
      (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ M) ∧ ‖deriv F 0‖ ≤ d * M := by
  dsimp only
  obtain ⟨F, hF, he, hb, hdF⟩ := jetPropagatorMark_oneStep_normal_analytic Q hκ g δg c₁ cΓ d ε x ζ S T hd hx hζ0
    hε hζ hreserve V hV hsmall D k hk CR hCR htrim
  have hu := jetPropagatorMarkOneStepEnvelope_summable V Q.κ Q.ρ (2 * Q.s)
    (2 * c₁) (2 * cΓ) ε x ζ Q.rho_pos (by positivity [Q.scale_pos])
    (by positivity [S.line_pos]) (by positivity [S.gram_pos]) hx hε hζ hreserve hV hsmall
  refine ⟨F, hF, ?_, hb, hdF⟩
  intro θ hθ
  rw [he θ hθ]
  apply jetPropagatorMarkOneStepDatum_trim_tsum_eq g δg V ζ θ Q.κ Q.ρ (2 * Q.s)
    hκ Q.rho_pos (by positivity [Q.scale_pos]) _ hu.1 ?_ ?_ D k hk
  · intro t
    cases t with
    | inl z =>
      exact jetPropagatorMarkCanonicalEnvelope_nonneg z.datum (fun _ => V) Q.κ Q.ρ (2 * Q.s)
        (2 * c₁) (2 * cΓ) ζ Q.rho_pos (by positivity [Q.scale_pos]) (by positivity [S.line_pos]) (by positivity [S.gram_pos])
    | inr t =>
      exact jetPropagatorMarkCanonicalEnvelope_nonneg t.2 (fun _ => V) Q.κ Q.ρ (2 * Q.s)
        (2 * c₁) (2 * cΓ) ζ Q.rho_pos (by positivity [Q.scale_pos]) (by positivity [S.line_pos]) (by positivity [S.gram_pos])
  · exact jetPropagatorMarkOneStepDatum_pretrim_le g δg Q.κ Q.ρ (2 * Q.s) c₁ cΓ d ζ
      S T hd Q.rho_pos hζ0 V (hV.trans_lt ENNReal.ofReal_lt_top) θ hθ

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMarkOneStepDatum_tsum_eq`

```lean
theorem jetPropagatorMarkOneStepDatum_tsum_eq
 {p: Fin 2 → ℝ × ℝ} (g δg: JetKernelOneStepPairingData p)
 (V: JetKernel p) (ζ θ : ℂ)
 (hc: ∀ n a z, Summable (fun t =>
 (jetPropagatorMarkOneStepDatum g δg V ζ θ t).value n a z)):
 JetKernel.tsum (jetPropagatorMarkOneStepDatum g δg V ζ θ) =
 (jetKernelCanonicalIntegration (fun _ => g.perturb δg θ)).betaKernel 0 ζ V
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMarkOneStepDatum_pretrim_le`

```lean
theorem jetPropagatorMarkOneStepDatum_pretrim_le
 {p: Fin 2 → ℝ × ℝ} (g δg: JetKernelOneStepPairingData p)
 (κ ρ s c₁ cΓ d: ℝ) (ζ : ℂ)
 (S: JetKernelTreeShellControl g κ s c₁ cΓ)
 (T: JetKernelTreeShellControl δg κ s (d * c₁) (d * cΓ))
 (hd: 0 < d) (hρ : 0 < ρ) (hζ : ζ ≠ 0)
 (V: JetKernel p) (hV: V.FiniteAt κ ρ s) (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹):
 ∀ t, (jetPropagatorMarkOneStepDatum g δg V ζ θ t).pretrimNorm κ ρ s ≤
 ENNReal.ofReal (jetPropagatorMarkOneStepEnvelope V κ ρ s (2 * c₁) (2 * cΓ) ζ t)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_norm_sum_finite_of_envelope`

```lean
theorem jetPropagatorMark_norm_sum_finite_of_envelope
 {p: Fin 2 → ℝ × ℝ} {I: Type*} (K: I → JetKernel p)
 (κ ρ s: ℝ) (hκ : 0 ≤ κ) (hs: 0 < s)
 (u: I → ℝ) (hu: Summable u) (hn: ∀ i, 0 ≤ u i)
 (hb: ∀ i, (K i).pretrimNorm κ ρ s ≤ ENNReal.ofReal (u i)):
 (∑' i, (K i).normAt κ ρ (s / 2)) < ⊤
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMarkOneStepDatum_trim_tsum_eq`

```lean
theorem jetPropagatorMarkOneStepDatum_trim_tsum_eq
 {p: Fin 2 → ℝ × ℝ} (g δg: JetKernelOneStepPairingData p)
 (V: JetKernel p) (ζ θ : ℂ) (κ ρ s: ℝ)
 (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (u: JetPropagatorMarkOneStepIndex → ℝ) (hu: Summable u) (hn: ∀ t, 0 ≤ u t)
 (hb: ∀ t, (jetPropagatorMarkOneStepDatum g δg V ζ θ t).pretrimNorm κ ρ s ≤
 ENNReal.ofReal (u t))
 (D: InfraredShellData) (k: ℕ) (hk: 2 * infraredScale D k ≤ 1):
 JetKernel.tsum (fun t => (jetPropagatorMarkOneStepDatum g δg V ζ θ t).trim D k) =
 ((jetKernelCanonicalIntegration (fun _ => g.perturb δg θ)).betaKernel 0 ζ V).trim D k
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_oneStep_analytic`

```lean
theorem jetPropagatorMark_oneStep_analytic
 {p: Fin 2 → ℝ × ℝ} (Q: JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
 (g δg: JetKernelOneStepPairingData p) (c₁ cΓ d ε x: ℝ) (ζ : ℂ)
 (S: JetKernelTreeShellControl g Q.κ (2 * Q.s) c₁ cΓ)
 (T: JetKernelTreeShellControl δg Q.κ (2 * Q.s) (d * c₁) (d * cΓ))
 (hd: 0 < d) (hx: 0 ≤ x) (hζ0 : ζ ≠ 0)
 (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
 (hreserve: 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * cΓ) / Q.ρ) ≤ 1)
 (V: JetKernel p) (hV: V.normAt Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal x)
 (hsmall: ((2 * c₁) / (2 * cΓ)) * x ≤ 1)
 (D: InfraredShellData) (k: ℕ) (hk: 2 * infraredScale D k ≤ 1)
 (CR: ℝ) (hCR: 0 ≤ CR)
 (htrim: ∀ L: JetKernel p, (L.trim D k).normAt Q.κ Q.ρ Q.s ≤
 ENNReal.ofReal CR * L.pretrimNorm Q.κ Q.ρ (2 * Q.s)):
 let M := CR * (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / Q.ρ) ^ 2 * x +
 2 * ((2 * c₁) / (2 * cΓ)) * x ^ 2)
 ∃ F: ℂ → JetKernelTreeFiniteSpace p Q,
 DiffContOnCl ℂ F (ball 0 d⁻¹) ∧
 (∀ θ, ‖θ‖ ≤ d⁻¹ → (F θ).val = ((jetKernelCanonicalIntegration (fun _ => g.perturb δg θ)).betaKernel 0 ζ V).trim D k) ∧
 (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ M) ∧ ‖deriv F 0‖ ≤ d * M
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
