-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointAggregate
public import TiltedIsing.Impl.RG.BulkFirstStepSmallKernelNode
import Mathlib.Tactic

/-! # The aggregate bound at the actual first-step coefficients

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The coefficient supplied to the ordered lift is literally
`firstBulkFiniteWindowEffectiveKernel`, with the first-step parameter
witnesses. This estimate precedes identification of the exterior orders
and construction of the infinite physical interaction.
-/

public section
open Classical Filter
open scoped Topology ENNReal
namespace TiltedIsing.Impl.RG
open Dimers Lozenge
variable [LinearOrder FieldOccurrence]

/-- The actual first-step output, rather than an independent norm-bounded
coefficient family, obeys the aggregate ordered endpoint estimate. All
numerical choices in this conversion precede temperature. This helper is
conditional on the honeycomb-parity and free-liquid inputs. -/
theorem initialEndpoint_firstStepNorm_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (ε : ConditionalRGDegreeParameter) :
    let c : {x : ℝ // 0 < x} := ⟨4 / ε.val, div_pos (by norm_num) ε.property.1⟩
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧
      4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ (s κ : {x : ℝ // 0 < x}) (η : ℝ), s.val ≤ 1 → 0 < η →
        2 * κ.val * Real.sqrt s.val + η ≤ a.val →
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ (p : Fin 2 → ℝ × ℝ) (sites : ℕ ≃ (ℤ × ℤ)) (window : Finset HexVertex),
        conditionalRGInfraredEndpointNorm ε s κ
          (initialEndpoint_fermiKernel
            (firstBulkFiniteWindowEffectiveKernel (firstSourceFiniteInputMap ∅)
              (firstSourceCombinedCoefficient Q D.weights twist 0 ∅ 0 ∘ firstSourceFiniteInputMap ∅)
              L T D ζ.toFun d sites window) p) ≤
          ENNReal.ofReal ((16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹) *
            (C*Real.exp (-c₁*Real.rpow β (2/5)))) := by
  dsimp only
  have he : 0 < ε.val := ε.property.1
  let c : {x : ℝ // 0 < x} := ⟨4 / ε.val, div_pos (by norm_num) ε.property.1⟩
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hnode⟩ :=
    bulkFirstStepSmallKernelNode_of_externalInputs hexistence hparity w F ζ c
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨L,T,a,C,c₁,hC,hc₁,hbounds⟩ := hnode D hw hD hprofile
  refine ⟨L,T,a,C,c₁,hC,hc₁,?_⟩
  intro s κ η hs hη hmargin
  filter_upwards [hbounds] with β hβbound
  intro hβ ξ hξ Q twist htwist p sites window
  calc
    _ ≤ ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹) *
        anchoredKernelNorm _ a c :=
      initialEndpoint_norm_le _ p ε s κ η a c hs hη hmargin le_rfl
    _ ≤ ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹) *
        ENNReal.ofReal (C*Real.exp (-c₁*Real.rpow β (2/5))) :=
      mul_le_mul' le_rfl (hβbound hβ ξ hξ Q twist htwist sites window)
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- The converted first-step budget tends to zero with β. Its spatial
and degree choices are fixed numerical constants throughout this limit. -/
theorem initialEndpoint_budget_tendsto_zero
    (s η C c₁ : ℝ) (hc₁ : 0 < c₁) :
    Tendsto (fun β : ℝ =>
      (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s ^ 2)⁻¹) *
        (C*Real.exp (-c₁*Real.rpow β (2/5)))) atTop (nhds 0) := by
  simpa only [mul_zero] using (firstBulkRate_tendsto_zero C c₁ hc₁).const_mul
    (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s ^ 2)⁻¹)

/-- Every fixed scale at most one has strictly positive choices of
localization reserve and tree-weight rate. Thus the conversion's spatial
margin is supplied internally, before increasing β. -/
theorem initialEndpoint_spatialChoices
    (a s : ℝ) (ha : 0 < a) (hs : 0 < s) (hs₁ : s ≤ 1) :
    0 < a / 8 ∧ 0 < a / 2 ∧ 2 * (a / 8) * Real.sqrt s + a / 2 ≤ a := by
  have hroot : Real.sqrt s ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hs₁
  refine ⟨by positivity, by positivity, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ a / 4)]

end TiltedIsing.Impl.RG

/-!
## Statements — internal endpoint conversion helpers

These are internal ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. None is the source-facing endpoint-verification node.
All coefficient expressions in these statements retain their actual
first-step definitions; no arbitrary activity replaces a coefficient.
The statements below are verbatim, with the ambient instance
`[LinearOrder FieldOccurrence]` where it occurs in the declaration.

### initialEndpoint_firstStepNorm_of_externalInputs

```lean
theorem initialEndpoint_firstStepNorm_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (ε : ConditionalRGDegreeParameter) :
    let c : {x : ℝ // 0 < x} := ⟨4 / ε.val, div_pos (by norm_num) ε.property.1⟩
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧
      4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ (s κ : {x : ℝ // 0 < x}) (η : ℝ), s.val ≤ 1 → 0 < η →
        2 * κ.val * Real.sqrt s.val + η ≤ a.val →
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ (p : Fin 2 → ℝ × ℝ) (sites : ℕ ≃ (ℤ × ℤ)) (window : Finset HexVertex),
        conditionalRGInfraredEndpointNorm ε s κ
          (initialEndpoint_fermiKernel
            (firstBulkFiniteWindowEffectiveKernel (firstSourceFiniteInputMap ∅)
              (firstSourceCombinedCoefficient Q D.weights twist 0 ∅ 0 ∘ firstSourceFiniteInputMap ∅)
              L T D ζ.toFun d sites window) p) ≤
          ENNReal.ofReal ((16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹) *
            (C*Real.exp (-c₁*Real.rpow β (2/5))))
```

### initialEndpoint_budget_tendsto_zero

```lean
theorem initialEndpoint_budget_tendsto_zero
    (s η C c₁ : ℝ) (hc₁ : 0 < c₁) :
    Tendsto (fun β : ℝ =>
      (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s ^ 2)⁻¹) *
        (C*Real.exp (-c₁*Real.rpow β (2/5)))) atTop (nhds 0)
```

### initialEndpoint_spatialChoices

```lean
theorem initialEndpoint_spatialChoices
    (a s : ℝ) (ha : 0 < a) (hs : 0 < s) (hs₁ : s ≤ 1) :
    0 < a / 8 ∧ 0 < a / 2 ∧ 2 * (a / 8) * Real.sqrt s + a / 2 ≤ a
```

Clause correspondence:

- Ordered expansion: `initialEndpoint_fermiKernel` keeps the
  alternating support coefficient and the full unit Fermi phase.
- First-step identification: `firstSourceCombinedSeriesTerm`,
  `firstBulkFiniteWindowEffectiveKernel` and `firstSourceEffectiveKernel`
  are the actual coefficients, rather than independent witnesses.
- Root and flavor sums: the rooted spatial estimate retains
  every label, root supremum, and positive spatial weight.
- Factorials: `Nat.factorial` is the exact presentation multiplicity;
  `initialEndpoint_factorialRatio_le` pays its remaining linear factor.
- Fixed degree reserve (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]): `4 / ε.val ≤ c.val` is an internal
  conversion condition, supplied by choosing the degree weight first.
- Spatial reserve (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]): `hmargin`, `hη` and `hs₁` express the
  strictly unused exponential rate; `initialEndpoint_spatialChoices`
  supplies positive numerical choices, before β.
- Small initial endpoint norm: `initialEndpoint_norm_le` has explicit
  factor `16 * (1 + 4 / η^2 + 24 / η^4) / s^2`, independent of degree,
  range and temperature; the first-step helpers instantiate its K.
- Quantifier order: u,d,b,L,T,a,R,C,c₁ and any spatial choices all occur
  before `∀ᶠ β`; bounds are uniform in ξ,Q,twist and output enumeration.
- Vanishing budget: `initialEndpoint_budget_tendsto_zero` is the real
  limit of the explicit converted budget as β tends to positive infinity.
- Repeated/coincident marks (Theorem 5.17 [`thm:conditional-renormalized-trees`]): `FirstBulkSourceMultiIndex`
  retains multiplicities and its original Taylor convention. The
  geometric support is `firstBulkSourceMarkedSupport`; no distinctness
  premise is imposed on the marks or their locations.
- Source moments: `initialEndpoint_sourceMomentNorm` uses the actual
  marked-support tree length and keeps a strictly positive exponent.
  `initialEndpoint_sourceMarkedMoments_of_externalInputs` instantiates
  this bound on the actual first-step Taylor kernel.
- One first-step witness: `initialEndpoint_jointBounds_of_externalInputs`
  uses the same L,T,D,a,R,C,c₁ for the infinite-support zero-source lift,
  every source radius, every marked multi-index, and every moment order.
- Free source, Theorem 5.17 [`thm:conditional-renormalized-trees`]: `initialEndpoint_freeSource_le` has a fixed
  coefficient multiplying ρ, with no β parameter or decay claim.
- External hypotheses: helpers ending `_of_externalInputs`
  use only the inputs explicitly listed in their statements;
  the joint helper uses the honeycomb-parity, weighted-bulk and free-liquid inputs. No GMT estimate is a premise.
- Remaining physical-class construction and localization are separate
  internal obligations. These statements do not assert their completion.
-/
