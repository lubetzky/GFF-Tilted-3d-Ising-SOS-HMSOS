-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointAggregate
public import TiltedIsing.Impl.RG.BulkFirstStepSourceMarkedNode
public import TiltedIsing.Impl.RG.FirstSourcesSpatialFree
import Mathlib.Tactic

/-! # Source endpoint moments at the original marked support

Theorem 5.17 [`thm:conditional-renormalized-trees`]. Multiplicities are retained in the multi-index,
while coincident marks occur once in the geometric support. Every fixed
moment is paid by the unused positive spatial exponent. The separate free
edge source retains its linear source-radius budget.
-/

public section
open Classical Filter
open scoped BigOperators ENNReal NNReal Topology
namespace TiltedIsing.Impl.RG
open Dimers

/-- Source-location moment sum before any localization. The actual
multi-index and rooted marked support are exactly those of
`eq:source-marked-norm`; no distinctness of marks is imposed. -/
@[expose] noncomputable def initialEndpoint_sourceMomentNorm
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (b c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (r : ℕ) : ℝ≥0∞ :=
  ⨆ x : FieldOccurrence, ∑' S : Finset FieldOccurrence, ∑' m : FirstBulkSourceMultiIndex,
    if x ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
      (‖w S m‖ * c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
        (anchoredTreeLength (firstBulkSourceMarkedSupport S m) ^ r *
          Real.exp (b.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m)))) else 0

/-- The original marked norm supplies every fixed spatial tree moment,
with a retained positive tree weight and the original Taylor factorials.
This includes all coincident and repeated source marks. -/
theorem initialEndpoint_sourceMomentNorm_le
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a b c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (r : ℕ)
    (η : ℝ) (hη : 0 < η) (hmargin : b.val + η ≤ a.val) :
    initialEndpoint_sourceMomentNorm w b c ρ r ≤
      ENNReal.ofReal ((Nat.factorial r : ℝ) / η ^ r) * firstBulkSourceMarkedNorm w a c ρ := by
  have hc : 0 ≤ c.val := c.property.le
  have hρ : 0 ≤ (ρ : ℝ) := ρ.property
  unfold initialEndpoint_sourceMomentNorm firstBulkSourceMarkedNorm
  rw [ENNReal.mul_iSup]
  apply iSup_le
  intro x
  apply le_iSup_of_le x
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro S
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro m
  by_cases hx : x ∈ firstBulkSourceMarkedSupport S m
  · simp only [hx, ite_true]
    have ht : 0 ≤ anchoredTreeLength (firstBulkSourceMarkedSupport S m) := by
      have h := initialEndpoint_stretchedDistance_le_support
        (firstBulkSourceMarkedSupport S m) x x hx hx
      simpa [initialEndpoint_stretchedDistance] using h
    have hmoment := initialEndpoint_weightedMoment r η b.val _ hη ht
    have hexp : Real.exp ((b.val + η) * anchoredTreeLength (firstBulkSourceMarkedSupport S m)) ≤
        Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmargin ht)
    have hbound := hmoment.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (Nat.factorial r : ℝ) / η ^ r)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (‖w S m‖ * c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree m) *
          (((Nat.factorial r : ℝ) / η ^ r) *
            Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by ring
  · simp only [hx, ite_false, mul_zero, le_refl]

/-- The physical free edge source is bounded linearly in ρ at each root,
including its fixed positive support-size weight. The constant has no β. -/
theorem initialEndpoint_freeSource_le
    (w : LiquidHoneycombWeights) (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1)
    (F : Finset FirstSourceEdge) (A : FirstSourceEdge → ℂ)
    (ρ v : ℝ) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hA : ∀ e ∈ F, ‖A e‖ ≤ ρ)
    (root : Lozenge.HexVertex) :
    (∑ e ∈ F, if root ∈ firstSourceFreeSupport e then
      ‖firstSourceFreeCoefficient w twist A e‖ *
        Real.exp (v * (firstSourceFreeSupport e).card) else 0) ≤
      (6 * Real.exp (2 * v)) * ρ :=
  firstSourceFree_anchored_bound w twist htwist F A ρ v hρ hρ₁ hA root

/-- Apply the spatial reserve to the actual marked first-step Taylor
coefficients. One first-step witness and one positive reserved exponent
serve every temperature, source multi-index and moment order. -/
theorem initialEndpoint_sourceMarkedMoments_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧
      4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ R C c₁ : ℝ,
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
      ∀ (J : Finset FirstSourceEdge) (sites : ℕ ≃ (ℤ × ℤ))
        (window : Finset Lozenge.HexVertex) (r : ℕ),
        initialEndpoint_sourceMomentNorm
          (firstBulkWindowTaylorKernel (firstSourceFiniteInputMap J)
            (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
            L T D ζ.toFun d sites window)
          ⟨a.val / 2, half_pos a.property⟩ c ρ r ≤
        ENNReal.ofReal ((Nat.factorial r : ℝ) / (a.val / 2) ^ r) *
          ENNReal.ofReal (C*(C*Real.exp (-c₁*Real.rpow β (2/5))+(ρ : ℝ))) := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hnode⟩ :=
    bulkFirstStepSourceMarkedNode_of_externalInputs hexistence hparity w F ζ c
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨L,T,a,R,C,c₁,hR,hR₁,hC,hc₁,hbounds⟩ := hnode D hw hD hprofile
  refine ⟨L,T,a,R,C,c₁,hR,hR₁,hC,hc₁,?_⟩
  filter_upwards [hbounds] with β hβbounds
  intro hβ ξ hξ Q twist htwist ρ hρ J sites window r
  exact (initialEndpoint_sourceMomentNorm_le _ a ⟨a.val / 2, half_pos a.property⟩ c ρ r
    (a.val / 2) (half_pos a.property) (by dsimp; linarith)).trans
      (mul_le_mul' le_rfl (hβbounds hβ ξ hξ Q twist htwist ρ hρ J sites window))

end TiltedIsing.Impl.RG

/-!
## Statements — internal endpoint conversion helpers

These are internal ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. None is the source-facing endpoint-verification node.
All coefficient expressions in these statements retain their actual
first-step definitions; no arbitrary activity replaces a coefficient.
The statements below are verbatim, with the ambient instance
`[LinearOrder FieldOccurrence]` where it occurs in the declaration.

### initialEndpoint_sourceMomentNorm_le

```lean
theorem initialEndpoint_sourceMomentNorm_le
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a b c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (r : ℕ)
    (η : ℝ) (hη : 0 < η) (hmargin : b.val + η ≤ a.val) :
    initialEndpoint_sourceMomentNorm w b c ρ r ≤
      ENNReal.ofReal ((Nat.factorial r : ℝ) / η ^ r) * firstBulkSourceMarkedNorm w a c ρ
```

### initialEndpoint_freeSource_le

```lean
theorem initialEndpoint_freeSource_le
    (w : LiquidHoneycombWeights) (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1)
    (F : Finset FirstSourceEdge) (A : FirstSourceEdge → ℂ)
    (ρ v : ℝ) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hA : ∀ e ∈ F, ‖A e‖ ≤ ρ)
    (root : Lozenge.HexVertex) :
    (∑ e ∈ F, if root ∈ firstSourceFreeSupport e then
      ‖firstSourceFreeCoefficient w twist A e‖ *
        Real.exp (v * (firstSourceFreeSupport e).card) else 0) ≤
      (6 * Real.exp (2 * v)) * ρ
```

### initialEndpoint_sourceMarkedMoments_of_externalInputs

```lean
theorem initialEndpoint_sourceMarkedMoments_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧
      4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ R C c₁ : ℝ,
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
      ∀ (J : Finset FirstSourceEdge) (sites : ℕ ≃ (ℤ × ℤ))
        (window : Finset Lozenge.HexVertex) (r : ℕ),
        initialEndpoint_sourceMomentNorm
          (firstBulkWindowTaylorKernel (firstSourceFiniteInputMap J)
            (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
            L T D ζ.toFun d sites window)
          ⟨a.val / 2, half_pos a.property⟩ c ρ r ≤
        ENNReal.ofReal ((Nat.factorial r : ℝ) / (a.val / 2) ^ r) *
          ENNReal.ofReal (C*(C*Real.exp (-c₁*Real.rpow β (2/5))+(ρ : ℝ)))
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
- Fixed degree reserve, the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]: `4 / ε.val ≤ c.val` is an internal
  conversion condition, supplied by choosing the degree weight first.
- Spatial reserve, the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]: `hmargin`, `hη` and `hs₁` express the
  strictly unused exponential rate; `initialEndpoint_spatialChoices`
  supplies positive numerical choices, before β.
- Small initial endpoint norm: `initialEndpoint_norm_le` has explicit
  factor `16 * (1 + 4 / η^2 + 24 / η^4) / s^2`, independent of degree,
  range and temperature; the first-step helpers instantiate its K.
- Quantifier order: u,d,b,L,T,a,R,C,c₁ and any spatial choices all occur
  before `∀ᶠ β`; bounds are uniform in ξ,Q,twist and output enumeration.
- Vanishing budget: `initialEndpoint_budget_tendsto_zero` is the real
  limit of the explicit converted budget as β tends to positive infinity.
- Repeated/coincident marks, Theorem 5.17 [`thm:conditional-renormalized-trees`]: `FirstBulkSourceMultiIndex`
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
