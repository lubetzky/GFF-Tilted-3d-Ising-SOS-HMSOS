-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksDatumPath
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksSeries
public import TiltedIsing.Impl.RG.JetKernelTreeChartSeries
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksNormalBranching
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksNormalSelf
import Mathlib.Tactic

/-! # One-shell analyticity from the actual selected data
 Every datum
is polynomial, and the doubled-constant common envelope is summed
before Cauchy is applied. No marked tree sum enters this construction.
-/

public section
open Classical Metric
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Exactly the contracted self data and the branching data. -/
abbrev JetPropagatorMarkOneStepIndex :=
  JetKernelOneStepCanonicalSelfIndex ⊕ (Σ r : ℕ, JetKernelOneStepColorDatum (r + 2))

/-- The normalized actual selected kernel in the one-shell pencil. -/
@[expose] noncomputable def jetPropagatorMarkOneStepDatum
    {p : Fin 2 → ℝ × ℝ} (g δg : JetKernelOneStepPairingData p)
    (V : JetKernel p) (ζ θ : ℂ) : JetPropagatorMarkOneStepIndex → JetKernel p
  | Sum.inl z => jetPropagatorMarkNormalizedDatum z.datum g δg (fun _ => V) ζ θ
  | Sum.inr t => jetPropagatorMarkNormalizedDatum t.2 g δg (fun _ => V) ζ θ

/-- The common envelope contains all colors, complete degrees and arities. -/
@[expose] noncomputable def jetPropagatorMarkOneStepEnvelope
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (κ ρ s c₁ cΓ : ℝ) (ζ : ℂ) :
    JetPropagatorMarkOneStepIndex → ℝ
  | Sum.inl z => jetPropagatorMarkCanonicalEnvelope z.datum (fun _ => V) κ ρ s c₁ cΓ ζ
  | Sum.inr t => jetPropagatorMarkCanonicalEnvelope t.2 (fun _ => V) κ ρ s c₁ cΓ ζ

/-- Convert a finite positive mass bound to its ordinary real sum. -/
theorem jetPropagatorMark_real_sum_le_of_mass
    {I : Type*} (u : I → ℝ) (M : ℝ) (hu : ∀ i, 0 ≤ u i) (hM : 0 ≤ M)
    (hs : Summable u) (hb : (∑' i, ENNReal.ofReal (u i)) ≤ ENNReal.ofReal M) :
    (∑' i, u i) ≤ M := by
  rw [← ENNReal.ofReal_tsum_of_nonneg hu hs] at hb
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  simpa only [ENNReal.toReal_ofReal (tsum_nonneg hu), ENNReal.toReal_ofReal hM] using hh

/-- The joint one-step envelope is summable, with the unabsorbed
linear-plus-quadratic one-step bound. -/
theorem jetPropagatorMarkOneStepEnvelope_summable
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (κ ρ s c₁ cΓ ε x : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hx : 0 ≤ x)
    (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    let u := jetPropagatorMarkOneStepEnvelope V κ ρ s c₁ cΓ ζ
    Summable u ∧ (∑' t, u t) ≤
      4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 * x + 2 * (c₁ / cΓ) * x ^ 2 := by
  dsimp only
  let u := jetPropagatorMarkOneStepEnvelope V κ ρ s c₁ cΓ ζ
  have hn t : 0 ≤ u t := by
    cases t with
    | inl z => exact jetPropagatorMarkCanonicalEnvelope_nonneg z.datum (fun _ => V) κ ρ s c₁ cΓ ζ hρ hs hc₁ hcΓ.le
    | inr t => exact jetPropagatorMarkCanonicalEnvelope_nonneg t.2 (fun _ => V) κ ρ s c₁ cΓ ζ hρ hs hc₁ hcΓ.le
  have hb := jetPropagatorMarkCanonicalEnvelope_normal_branching V κ ρ s c₁ cΓ x ζ hρ hs hc₁ hcΓ hx hreserve hV hsmall
  have hl := jetPropagatorMarkCanonicalEnvelope_normal_self V κ ρ s c₁ cΓ ε x ζ hρ hs hc₁ hcΓ hx hε hζ hreserve hV
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have hlin : 0 ≤ 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 * x := by positivity
  have hquad : 0 ≤ 2 * (c₁ / cΓ) * x ^ 2 := by positivity
  have hm : (∑' t, ENNReal.ofReal (u t)) ≤ ENNReal.ofReal
      (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 * x + 2 * (c₁ / cΓ) * x ^ 2) := by
    change (∑' t : JetKernelOneStepCanonicalSelfIndex ⊕ (Σ r : ℕ, JetKernelOneStepColorDatum (r + 2)),
      ENNReal.ofReal (u t)) ≤ _
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    exact (add_le_add hl hb.2).trans_eq (ENNReal.ofReal_add hlin hquad).symm
  have hu := jetPropagatorMark_summable_of_mass_bound u _ hn hm
  exact ⟨hu, jetPropagatorMark_real_sum_le_of_mass u _ hn (add_nonneg hlin hquad) hu hm⟩

/-- The termwise derivative of the trimmed selected-datum series has
a summable positive norm. Its signed sum is the first variation of
the actual shell in the irrelevant chart. -/
theorem jetPropagatorMark_oneStep_trimmed_derivative_of_bounds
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
    ∃ f : JetPropagatorMarkOneStepIndex → ℂ → JetKernelTreeFiniteSpace p Q,
      let F := fun θ => ∑' t, f t θ
      (∀ t θ, (f t θ).val = (jetPropagatorMarkOneStepDatum g δg V ζ θ t).trim D k) ∧
      DiffContOnCl ℂ F (ball 0 d⁻¹) ∧
      (∀ θ, ‖θ‖ ≤ d⁻¹ → (F θ).val = JetKernel.tsum
        (fun t => (jetPropagatorMarkOneStepDatum g δg V ζ θ t).trim D k)) ∧
      (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ M) ∧
      HasSum (fun t => deriv (f t) 0) (deriv F 0) ∧
      Summable (fun t => ‖deriv (f t) 0‖) ∧
      (∑' t, ‖deriv (f t) 0‖) ≤ d * M ∧
      (∑' t, (deriv (f t) 0).val.normAt Q.κ Q.ρ Q.s) ≤ ENNReal.ofReal (d * M) := by
  dsimp only
  let u := jetPropagatorMarkOneStepEnvelope V Q.κ Q.ρ (2 * Q.s) (2 * c₁) (2 * cΓ) ζ
  have hu := jetPropagatorMarkOneStepEnvelope_summable V Q.κ Q.ρ (2 * Q.s)
    (2 * c₁) (2 * cΓ) ε x ζ Q.rho_pos (by positivity [Q.scale_pos])
    (by positivity [S.line_pos]) (by positivity [S.gram_pos]) hx hε hζ hreserve hV hsmall
  have hp (t : JetPropagatorMarkOneStepIndex) :
      ∃ F : ℂ → JetKernelTreeFiniteSpace p Q, Differentiable ℂ F ∧
        (∀ θ, (F θ).val = (jetPropagatorMarkOneStepDatum g δg V ζ θ t).trim D k) ∧
        (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ CR * u t) := by
    cases t with
    | inl z =>
      exact jetPropagatorMark_trimmed_datum_path z.datum Q hκ g δg c₁ cΓ d ζ S T hd hζ0
        (fun _ => V) (fun _ => hV.trans_lt ENNReal.ofReal_lt_top) D k hk CR hCR htrim
    | inr t =>
      exact jetPropagatorMark_trimmed_datum_path t.2 Q hκ g δg c₁ cΓ d ζ S T hd hζ0
        (fun _ => V) (fun _ => hV.trans_lt ENNReal.ofReal_lt_top) D k hk CR hCR htrim
  choose f hf he hb using hp
  have hU : Summable (fun t => CR * u t) := hu.1.mul_left CR
  have hM := mul_le_mul_of_nonneg_left hu.2 hCR
  rw [← tsum_mul_left] at hM
  let F := fun θ => ∑' t, f t θ
  have hbound t θ (hθ : θ ∈ closedBall (0 : ℂ) d⁻¹) : ‖f t θ‖ ≤ CR * u t :=
    hb t θ (by simpa using hθ)
  have hdiff := jetPropagatorMark_series_diffContOnCl f (fun t => CR * u t)
    d hd hU (fun t => (hf t).diffContOnCl) hbound
  obtain ⟨hderiv, hsum, hmass⟩ := jetPropagatorMark_series_derivative_of_normal_bound
    f (fun t => CR * u t) d hd hU (fun t => (hf t).diffContOnCl) hbound
  have hmass' := hmass.trans (mul_le_mul_of_nonneg_left hM hd.le)
  refine ⟨f, he, hdiff, ?_, ?_, hderiv, hsum, hmass', ?_⟩
  · intro θ hθ
    have hsθ := hU.of_nonneg_of_le (fun t => norm_nonneg (f t θ)) (fun t => hb t θ hθ)
    simpa only [he] using jetKernelTreeFiniteSpace_tsum_val Q (fun t => f t θ) hsθ
  · intro θ hθ
    have hsθ := hU.of_nonneg_of_le (fun t => norm_nonneg (f t θ)) (fun t => hb t θ hθ)
    exact (norm_tsum_le_tsum_norm hsθ).trans
      ((hsθ.tsum_le_tsum (fun t => hb t θ hθ) hU).trans hM)
  · have hnorm (t : JetPropagatorMarkOneStepIndex) :
        ENNReal.ofReal ‖deriv (f t) 0‖ = (deriv (f t) 0).val.normAt Q.κ Q.ρ Q.s :=
      ((jetKernelTreeNormedChart p Q).norm_eq _).symm
    simp_rw [← hnorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => norm_nonneg (deriv (f t) 0)) hsum]
    exact ENNReal.ofReal_le_ofReal hmass'

/-- The actual nonlinear one-shell datum series is analytic in the
full irrelevant chart, with its common norm bound and Cauchy estimate.
The trimming inequality is the linear dependency. -/
theorem jetPropagatorMark_oneStep_normal_analytic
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
      (∀ θ, ‖θ‖ ≤ d⁻¹ → (F θ).val = JetKernel.tsum
        (fun t => (jetPropagatorMarkOneStepDatum g δg V ζ θ t).trim D k)) ∧
      (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ M) ∧ ‖deriv F 0‖ ≤ d * M := by
  obtain ⟨f, _, hF, he, hb, hsum, hs, hm, _⟩ :=
    jetPropagatorMark_oneStep_trimmed_derivative_of_bounds Q hκ g δg c₁ cΓ d ε x ζ
      S T hd hx hζ0 hε hζ hreserve V hV hsmall D k hk CR hCR htrim
  refine ⟨_, hF, he, hb, ?_⟩
  rw [← hsum.tsum_eq]
  exact (norm_tsum_le_tsum_norm hs).trans hm

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_real_sum_le_of_mass`

```lean
theorem jetPropagatorMark_real_sum_le_of_mass
 {I: Type*} (u: I → ℝ) (M: ℝ) (hu: ∀ i, 0 ≤ u i) (hM: 0 ≤ M)
 (hs: Summable u) (hb: (∑' i, ENNReal.ofReal (u i)) ≤ ENNReal.ofReal M):
 (∑' i, u i) ≤ M
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMarkOneStepEnvelope_summable`

```lean
theorem jetPropagatorMarkOneStepEnvelope_summable
 {p: Fin 2 → ℝ × ℝ} (V: JetKernel p)
 (κ ρ s c₁ cΓ ε x: ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hs: 0 < s)
 (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hx: 0 ≤ x)
 (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
 (hreserve: 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
 (hV: V.normAt κ ρ s ≤ ENNReal.ofReal x) (hsmall: (c₁ / cΓ) * x ≤ 1):
 let u := jetPropagatorMarkOneStepEnvelope V κ ρ s c₁ cΓ ζ
 Summable u ∧ (∑' t, u t) ≤
 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 * x + 2 * (c₁ / cΓ) * x ^ 2
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_oneStep_normal_analytic`

```lean
theorem jetPropagatorMark_oneStep_normal_analytic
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
 (∀ θ, ‖θ‖ ≤ d⁻¹ → (F θ).val = JetKernel.tsum
 (fun t => (jetPropagatorMarkOneStepDatum g δg V ζ θ t).trim D k)) ∧
 (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ M) ∧ ‖deriv F 0‖ ≤ d * M
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
