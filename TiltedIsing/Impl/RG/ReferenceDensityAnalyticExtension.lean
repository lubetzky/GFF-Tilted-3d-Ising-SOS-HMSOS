-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Identity-theorem extension for reference density coefficients

The small-coupling calculation in §5.7.3 [`sec:height-gaussianity`], is a local proof
device. The density-source conclusion is required on the full connected coupling domain
of the reference construction. This module separates those two steps: a locally vanishing analytic
coefficient vanishes on the whole reference domain by the identity theorem.

The `referenceCoefficient_analytic` field of the helper is a separate named hypothesis: each fixed
source coefficient is analytic on the full coupling domain `couplingDomain`. The local vanishing field requires
a separate proof for the identified interacting coefficient.
-/

@[expose] public section

open Set
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- Analytic continuation from a small coupling ball to a preconnected coupling domain. -/
theorem referenceDensityAnalyticFunction_eq_zero_of_smallBall
    (U : Set ℂ) (hUpre : IsPreconnected U)
    (hzero : (0 : ℂ) ∈ U) (ρ : ℝ) (hρ : 0 < ρ)
    (hball : Metric.ball (0 : ℂ) ρ ⊆ U) (f : ℂ → ℂ)
    (hanalytic : AnalyticOnNhd ℂ f U)
    (hsmall : ∀ z ∈ U, ‖z‖ < ρ → f z = 0) :
    ∀ z ∈ U, f z = 0 := by
  have hlocal : f =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with z hz
    have hz' : ‖z‖ < ρ := by simpa [Metric.mem_ball, dist_zero] using hz
    exact hsmall z (hball hz) hz'
  have hEq := hanalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hUpre hzero hlocal
  intro z hz
  exact hEq hz

/-- Source indices encode one fixed order and its chosen Schwartz density tests. The order map
lets the D4 declaration quantify over every source order at least three without putting a
small-coupling restriction on the conclusion. -/
structure ReferenceDensityD4AnalyticHelper (Source : Type*) (sourceOrder : Source → ℕ) where
  couplingDomain : Set ℂ
  smallRadius : ℝ
  coefficient : Source → ℂ → ℂ
  connectedDomain_open : IsOpen couplingDomain
  connectedDomain_preconnected : IsPreconnected couplingDomain
  zero_in_domain : (0 : ℂ) ∈ couplingDomain
  smallRadius_pos : 0 < smallRadius
  smallBall_in_domain : Metric.ball (0 : ℂ) smallRadius ⊆ couplingDomain
  /-- The small-coupling result from the cycle cancellation and chain sum, including contacts. -/
  smallCoupling_vanishes : ∀ i, 3 ≤ sourceOrder i → ∀ z ∈ couplingDomain,
    ‖z‖ < smallRadius → (coefficient i) z = 0
  /-- Named hypothesis: each fixed source
  coefficient is analytic in the bare coupling on the full coupling domain `couplingDomain`. -/
  referenceCoefficient_analytic : ∀ i, AnalyticOnNhd ℂ (coefficient i) couplingDomain

/-- Extend small-coupling vanishing to the coefficient's full domain using the two inputs in
the helper. The small-coupling premise remains an obligation for the reference model. -/
theorem referenceDensityD4_connectedSourceCoefficient_eq_zero_of_analyticHelper
    {Source : Type*} {sourceOrder : Source → ℕ}
    (H : ReferenceDensityD4AnalyticHelper Source sourceOrder)
    (i : Source) (hi : 3 ≤ sourceOrder i) (γ : ℂ)
    (hγ : γ ∈ H.couplingDomain) :
    (H.coefficient i) γ = 0 := by
  exact referenceDensityAnalyticFunction_eq_zero_of_smallBall
    H.couplingDomain H.connectedDomain_preconnected
    H.zero_in_domain H.smallRadius H.smallRadius_pos H.smallBall_in_domain
    (H.coefficient i) (H.referenceCoefficient_analytic i)
    (fun z hz hnorm => H.smallCoupling_vanishes i hi z hz hnorm) γ hγ

/-! ### Identity-theorem extension

```lean
theorem referenceDensityAnalyticFunction_eq_zero_of_smallBall
 (U: Set ℂ) (hUpre: IsPreconnected U)
 (hzero: (0 : ℂ) ∈ U) (ρ : ℝ) (hρ : 0 < ρ)
 (hball: Metric.ball (0 : ℂ) ρ ⊆ U) (f: ℂ → ℂ)
 (hanalytic: AnalyticOnNhd ℂ f U)
 (hsmall: ∀ z ∈ U, ‖z‖ < ρ → f z = 0):
 ∀ z ∈ U, f z = 0
```

- Domain: `U` is the connected coupling domain; `hUpre` records its preconnectedness.
- Base point: `hzero` places zero in that domain.
- Small-coupling ball: `ρ`, `hρ`, and `hball` give a positive-radius ball contained in `U`.
- Analyticity: `hanalytic` is the scalar coefficient analyticity hypothesis.
- Local result: `hsmall` is the coefficientwise chain and cycle cancellation on the small-coupling
 ball.
- Conclusion: the coefficient vanishes for every coupling in the full domain.

```lean
theorem referenceDensityD4_connectedSourceCoefficient_eq_zero_of_analyticHelper
 {Source: Type*} {sourceOrder: Source → ℕ}
 (H: ReferenceDensityD4AnalyticHelper Source sourceOrder)
 (i: Source) (hi: 3 ≤ sourceOrder i) (γ : ℂ)
 (hγ : γ ∈ H.couplingDomain):
 (H.coefficient i) γ = 0
```

- Source data: `Source` ranges over fixed source orders and their test choices; `sourceOrder` and
 `hi` select an order at least three.
- Reference model: `H` packages the connected coupling domain and the two helper inputs: local
 small-coupling vanishing and the named analyticity conclusion from the reference construction.
- Coupling: `γ` is any point of the reference model's domain by `hγ`; no smallness condition is
 imposed on it.
- Conclusion: the connected density-source coefficient vanishes on the full domain, with the
 local helper covering the contact-inclusive coefficient.
 -/

end TiltedIsing.Impl.RG
