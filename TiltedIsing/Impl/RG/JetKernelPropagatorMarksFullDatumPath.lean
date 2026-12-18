-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksDatumPath
public import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksSeries
import Mathlib.Tactic

/-! # Untrimmed datum paths for the beta readout

The full finite-kernel carrier retains the relevant sectors. The
physical polynomial and its common envelope give an entire path here
as well as in the trimmed irrelevant chart.
-/

public section
open Classical Metric
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Exact interpolation lifts to the complete untrimmed chart. -/
theorem jetPropagatorMark_full_lift_interpolation
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    {J : Type*} [Fintype J] [DecidableEq J] (v : J → ℂ) (K : ℂ → JetKernel p)
    (hfinite : ∀ j, (K (v j)).FiniteAt Q.κ Q.ρ Q.s)
    (hi : ∀ θ, K θ = ∑ j, (Lagrange.basis Finset.univ v j).eval θ • K (v j)) :
    ∃ F : ℂ → JetKernelTreeFullSpace p Q,
      Differentiable ℂ F ∧ ∀ θ, (F θ).val = K θ := by
  let node := fun j => (⟨K (v j), hfinite j⟩ : JetKernelTreeFullSpace p Q)
  let F := fun θ => ∑ j, (Lagrange.basis Finset.univ v j).eval θ • node j
  refine ⟨F, Differentiable.fun_sum (fun j _ =>
    (Lagrange.basis Finset.univ v j).differentiable.smul_const (node j)), ?_⟩
  intro θ
  change (∑ j, (Lagrange.basis Finset.univ v j).eval θ • node j).val = K θ
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul, node]
  exact (hi θ).symm

/-- A pretrim envelope bounds the untrimmed interpolation path in the
next-scale norm, with no trimming factor. -/
theorem jetPropagatorMark_full_lift_bounded
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
    {J : Type*} [Fintype J] [DecidableEq J] (v : J → ℂ) (K : ℂ → JetKernel p)
    (R U : ℝ) (hU : 0 ≤ U) (hv : ∀ j, ‖v j‖ ≤ R)
    (hb : ∀ θ, ‖θ‖ ≤ R → (K θ).pretrimNorm Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal U)
    (hi : ∀ θ, K θ = ∑ j, (Lagrange.basis Finset.univ v j).eval θ • K (v j)) :
    ∃ F : ℂ → JetKernelTreeFullSpace p Q,
      Differentiable ℂ F ∧ (∀ θ, (F θ).val = K θ) ∧
      (∀ θ, ‖θ‖ ≤ R → ‖F θ‖ ≤ U) := by
  have hn (j : J) : (K (v j)).FiniteAt Q.κ Q.ρ Q.s := by
    have hh := JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ
      (by positivity [Q.scale_pos] : 0 ≤ 2 * Q.s)
      ((hb (v j) (hv j)).trans_lt ENNReal.ofReal_lt_top)
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hh
  obtain ⟨F, hF, he⟩ := jetPropagatorMark_full_lift_interpolation Q v K hn hi
  refine ⟨F, hF, he, ?_⟩
  intro θ hθ
  have hh := ((K θ).normAt_half_le_pretrimNorm Q.κ Q.ρ (2 * Q.s) hκ
    (by positivity [Q.scale_pos])).trans (hb θ hθ)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal hU] at hr
  change ((F θ).val.normAt Q.κ Q.ρ Q.s).toReal ≤ U
  rw [he θ]
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hr

/-- Every physical normalized datum is an entire full-kernel path
whose norm is bounded by the doubled-constant envelope. -/
theorem jetPropagatorMark_full_datum_path
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
    (g δg : JetKernelOneStepPairingData p) (c₁ cΓ d : ℝ) (ζ : ℂ)
    (S : JetKernelTreeShellControl g Q.κ (2 * Q.s) c₁ cΓ)
    (T : JetKernelTreeShellControl δg Q.κ (2 * Q.s) (d * c₁) (d * cΓ))
    (hd : 0 < d) (hζ : ζ ≠ 0)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt Q.κ Q.ρ (2 * Q.s)) :
    ∃ F : ℂ → JetKernelTreeFullSpace p Q,
      Differentiable ℂ F ∧
      (∀ θ, (F θ).val = jetPropagatorMarkNormalizedDatum a g δg K ζ θ) ∧
      (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤
        jetPropagatorMarkCanonicalEnvelope a K Q.κ Q.ρ (2 * Q.s) (2 * c₁) (2 * cΓ) ζ) := by
  exact jetPropagatorMark_full_lift_bounded Q hκ (jetPropagatorMarkNodes d a.pairs)
    (jetPropagatorMarkNormalizedDatum a g δg K ζ) d⁻¹ _
    (jetPropagatorMarkCanonicalEnvelope_nonneg a K Q.κ Q.ρ (2 * Q.s) (2 * c₁) (2 * cΓ) ζ
      Q.rho_pos (by positivity [Q.scale_pos]) (by positivity [S.line_pos]) (by positivity [S.gram_pos]))
    (jetPropagatorMarkNodes_norm_le d a.pairs hd)
    (jetPropagatorMarkNormalizedDatum_pretrim_bound a g δg Q.κ Q.ρ (2 * Q.s) c₁ cΓ d ζ S T hd Q.rho_pos hζ K hK)
    (jetPropagatorMarkNormalizedDatum_interpolation a g δg Q.κ Q.ρ (2 * Q.s) c₁ cΓ d ζ S T hd Q.rho_pos K hK)

/-- Normal convergence of actual kernel paths, with a coefficientwise
identity for their sum and the Cauchy bound for its derivative. -/
theorem jetPropagatorMark_normal_full_series
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    {I : Type*} (N : I → ℂ → JetKernel p) (u : I → ℝ)
    (d : ℝ) (hd : 0 < d) (hu : Summable u)
    (hpath : ∀ i, ∃ F : ℂ → JetKernelTreeFullSpace p Q,
      Differentiable ℂ F ∧ (∀ θ, (F θ).val = N i θ) ∧
      (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ u i)) :
    ∃ F : ℂ → JetKernelTreeFullSpace p Q,
      DiffContOnCl ℂ F (ball 0 d⁻¹) ∧
      (∀ θ, ‖θ‖ ≤ d⁻¹ → (F θ).val = JetKernel.tsum (fun i => N i θ)) ∧
      (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ ∑' i, u i) ∧
      ‖deriv F 0‖ ≤ d * ∑' i, u i := by
  choose f hf he hb using hpath
  have hs (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹) : Summable (fun i => ‖f i θ‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hb i θ hθ) hu
  let F := fun θ => ∑' i, f i θ
  have ha : DiffContOnCl ℂ F (ball 0 d⁻¹) :=
    jetPropagatorMark_series_diffContOnCl f u d hd hu
      (fun i => (hf i).diffContOnCl) (fun i θ hθ => hb i θ (by simpa using hθ))
  have hnorm (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹) : ‖F θ‖ ≤ ∑' i, u i :=
    (norm_tsum_le_tsum_norm (hs θ hθ)).trans ((hs θ hθ).tsum_le_tsum (fun i => hb i θ hθ) hu)
  refine ⟨F, ha, ?_, hnorm, ?_⟩
  · intro θ hθ
    have hh := jetKernelTreeFullSpace_tsum_val Q (fun i => f i θ) (hs θ hθ)
    simpa only [F, he] using hh
  · exact jetPropagatorMark_cauchy_of_bound F d (∑' i, u i) hd ha
      (fun θ hθ => hnorm θ (by simpa using sphere_subset_closedBall hθ))

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_full_lift_interpolation`

```lean
theorem jetPropagatorMark_full_lift_interpolation
 {p: Fin 2 → ℝ × ℝ} (Q: JetKernelTreeNormParameters)
 {J: Type*} [Fintype J] [DecidableEq J] (v: J → ℂ) (K: ℂ → JetKernel p)
 (hfinite: ∀ j, (K (v j)).FiniteAt Q.κ Q.ρ Q.s)
 (hi: ∀ θ, K θ = ∑ j, (Lagrange.basis Finset.univ v j).eval θ • K (v j)):
 ∃ F: ℂ → JetKernelTreeFullSpace p Q,
 Differentiable ℂ F ∧ ∀ θ, (F θ).val = K θ
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_full_lift_bounded`

```lean
theorem jetPropagatorMark_full_lift_bounded
 {p: Fin 2 → ℝ × ℝ} (Q: JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
 {J: Type*} [Fintype J] [DecidableEq J] (v: J → ℂ) (K: ℂ → JetKernel p)
 (R U: ℝ) (hU: 0 ≤ U) (hv: ∀ j, ‖v j‖ ≤ R)
 (hb: ∀ θ, ‖θ‖ ≤ R → (K θ).pretrimNorm Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal U)
 (hi: ∀ θ, K θ = ∑ j, (Lagrange.basis Finset.univ v j).eval θ • K (v j)):
 ∃ F: ℂ → JetKernelTreeFullSpace p Q,
 Differentiable ℂ F ∧ (∀ θ, (F θ).val = K θ) ∧
 (∀ θ, ‖θ‖ ≤ R → ‖F θ‖ ≤ U)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_full_datum_path`

```lean
theorem jetPropagatorMark_full_datum_path
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (a: JetKernelOneStepColorDatum (r + 1))
 (Q: JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
 (g δg: JetKernelOneStepPairingData p) (c₁ cΓ d: ℝ) (ζ : ℂ)
 (S: JetKernelTreeShellControl g Q.κ (2 * Q.s) c₁ cΓ)
 (T: JetKernelTreeShellControl δg Q.κ (2 * Q.s) (d * c₁) (d * cΓ))
 (hd: 0 < d) (hζ : ζ ≠ 0)
 (K: Fin (r + 1) → JetKernel p) (hK: ∀ i, (K i).FiniteAt Q.κ Q.ρ (2 * Q.s)):
 ∃ F: ℂ → JetKernelTreeFullSpace p Q,
 Differentiable ℂ F ∧
 (∀ θ, (F θ).val = jetPropagatorMarkNormalizedDatum a g δg K ζ θ) ∧
 (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤
 jetPropagatorMarkCanonicalEnvelope a K Q.κ Q.ρ (2 * Q.s) (2 * c₁) (2 * cΓ) ζ)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_normal_full_series`

```lean
theorem jetPropagatorMark_normal_full_series
 {p: Fin 2 → ℝ × ℝ} (Q: JetKernelTreeNormParameters)
 {I: Type*} (N: I → ℂ → JetKernel p) (u: I → ℝ)
 (d: ℝ) (hd: 0 < d) (hu: Summable u)
 (hpath: ∀ i, ∃ F: ℂ → JetKernelTreeFullSpace p Q,
 Differentiable ℂ F ∧ (∀ θ, (F θ).val = N i θ) ∧
 (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ u i)):
 ∃ F: ℂ → JetKernelTreeFullSpace p Q,
 DiffContOnCl ℂ F (ball 0 d⁻¹) ∧
 (∀ θ, ‖θ‖ ≤ d⁻¹ → (F θ).val = JetKernel.tsum (fun i => N i θ)) ∧
 (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ ∑' i, u i) ∧
 ‖deriv F 0‖ ≤ d * ∑' i, u i
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
