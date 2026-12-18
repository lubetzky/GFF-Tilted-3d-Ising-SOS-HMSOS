-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointVerificationNode
public import TiltedIsing.Impl.RG.ShortMemoryExponents
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceTruncation
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceLocalMemory
public import TiltedIsing.Impl.RG.JetKernelTreeFullChart
public import TiltedIsing.Impl.RG.JetKernelFlowStatements

/-! # Statement components for the renormalized-tree bridge, Theorem 5.17 [`thm:conditional-renormalized-trees`] -/

public section
open Classical Filter
open scoped Topology ENNReal NNReal BigOperators

namespace TiltedIsing.Impl.RG
open Lozenge Dimers
variable [LinearOrder FieldOccurrence]

/-- The initial-endpoint clause of the bridge, including the source-moment
and separate free-source bounds. Its carrier and witnesses agree with the
endpoint-verification node (Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def ConditionalRenormalizedTreesEndpointVerificationStatement
    {Ξ : Type} [TopologicalSpace Ξ]
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ε : ConditionalRGDegreeParameter) : Prop :=
    let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧
      4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∃ D : FirstIntegrationCutoff, D.weights = w ∧ D.d.val = d ∧
      FirstParametersUsesProfile D firstParametersProfile ∧
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ R C c₁ : ℝ,
      ∃ s κ : {x : ℝ // 0 < x}, ∃ η : ℝ,
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧ s.val ≤ 1 ∧ s.val ≤ d ∧
      0 < η ∧ 2*κ.val*Real.sqrt s.val + η ≤ a.val ∧
      Tendsto (initialEndpoint_initialBudget s.val η C c₁) atTop (nhds 0) ∧
      (∀ m : ℕ, 1 ≤ m →
        1 ≤ ((2*m : ℕ) : ℝ)/2 - 2 + initialEndpoint_subtractionOrder (2*m)) ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ sites : ℕ ≃ HexCoord,
      let δ := C * Real.exp (-c₁ * Real.rpow β (2/5))
      ∃ W : RenormalizedQuasiparticleInteraction,
        W.lattice.coefficient = (fun _ α x =>
          initialEndpoint_orderedSupport (initialEndpoint_bulkSignedKernel Q L T D twist firstParametersProfile.toFun d sites)
            (initialEndpoint_originalTuple α x)) ∧
        W.kernel = initialEndpoint_fermiKernel
          (initialEndpoint_bulkSignedKernel Q L T D twist firstParametersProfile.toFun d sites)
          (initialEndpoint_fermiPoints w) ∧
        W.fermiPoint = initialEndpoint_fermiPoints w ∧ W.radius = d ∧
        conditionalRGInfraredEndpointNorm ε s κ W.kernel ≤
          ENNReal.ofReal (initialEndpoint_initialBudget s.val η C c₁ β) ∧
        InitialEndpointMomentBudget W ε s κ
          (initialEndpoint_initialBudget s.val η C c₁ β) ∧
        InitialEndpointLocalization W ∧
        InitialEndpointScaleGain W ε s κ
          (initialEndpoint_initialBudget s.val η C c₁ β) ∧
        (∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
          (∀ (J : Finset FirstSourceEdge) (sites' : ℕ ≃ HexCoord)
            (window : Finset HexVertex) (r : ℕ),
            initialEndpoint_sourceMomentNorm
              (firstBulkWindowTaylorKernel (firstSourceFiniteInputMap J)
                (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
                L T D firstParametersProfile.toFun d sites' window)
              ⟨a.val/2, half_pos a.property⟩ c ρ r ≤
            ENNReal.ofReal ((Nat.factorial r : ℝ)/(a.val/2)^r) *
              ENNReal.ofReal (C*(δ+(ρ : ℝ)))) ∧
          ∀ (J : Finset FirstSourceEdge) (A : FirstSourceEdge → ℂ),
            (∀ e ∈ J, ‖A e‖ ≤ (ρ : ℝ)) → ∀ (v : ℝ) (root : HexVertex),
            (∑ e ∈ J, if root ∈ firstSourceFreeSupport e then
              ‖firstSourceFreeCoefficient D.weights twist A e‖ *
                Real.exp (v*(firstSourceFreeSupport e).card) else 0) ≤
              (6*Real.exp (2*v)) * (ρ : ℝ))

/-- Discharge the endpoint statement with the three external inputs. -/
theorem conditionalRenormalizedTreesEndpointVerificationStatement_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ε : ConditionalRGDegreeParameter) :
    ConditionalRenormalizedTreesEndpointVerificationStatement w F ε :=
  conditionalRenormalizedTreesEndpointVerificationNode_of_externalInputs
    hexistence hparity hbulk w F ε

/-- Negative scaling dimension and the uniform reserve at nonconstant
internal vertices, the numerical clause in the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The
variable loss is the coefficient of the degree in the normalization
loss. -/
@[expose] def ConditionalRenormalizedTreesScalingStatement (loss : ℝ) : Prop :=
  ∀ f : ℕ, Even f → 2 ≤ f →
    (2 : ℝ) - (f : ℝ) / 2 - shortMemoryLocalizationGain f ≤ -1 ∧
      15 / 16 ≤ (f : ℝ) / 2 + shortMemoryLocalizationGain f - 2 - loss * f

omit [LinearOrder FieldOccurrence] in
theorem conditionalRenormalizedTreesScalingStatement_of_smallLoss
    {loss : ℝ} (hloss : loss ≤ 1 / 96) :
    ConditionalRenormalizedTreesScalingStatement loss :=
  fun f hf hf₂ => ⟨shortMemory_internal_dimension_neg f hf hf₂,
    shortMemory_degree_uniform_reserve f hf hf₂ hloss⟩

/-- Analyticity of the source-free interaction on a smaller polydisc,
Theorem 5.17 [`thm:conditional-renormalized-trees`]. Analyticity in the dimensionless root norm is expressed
by a locally analytic representative with values in a finite-norm chart.
Equality to the source action is on its physical momentum carrier. -/
abbrev ConditionalRenormalizedTreesHistoryCoordinates (j : ℕ) :=
  Fin (j + 1) → JetFlowLocalVector × ℂ

/-- The actual finite history coordinates through scale `j`: seven local
dimensionless coefficients and one normalization ratio at each scale.
The coordinate domain is a product polydisc, not an arbitrary parameterized
image (Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] def conditionalRenormalizedTreesHistoryPolydisc (j : ℕ)
    (rLocal rNormalization : ℝ) :
    Set (ConditionalRenormalizedTreesHistoryCoordinates j) :=
  {x | ∀ k : Fin (j + 1), ‖(x k).1‖ < rLocal ∧ ‖(x k).2‖ < rNormalization}

/-- Interpret the finite coordinate tuple as the prescribed history: the
first seven entries are the local dimensionless coefficients and the last
entry is the increment of the normalization ratio from one. Beyond scale
`j` the reference history remains zero with normalization one. -/
@[expose] noncomputable def conditionalRenormalizedTreesHistoryOfCoordinates
    (j : ℕ) (x : ConditionalRenormalizedTreesHistoryCoordinates j) :
    JetKernelPrescribedHistory :=
  jetFlowHistoryAdd
    ⟨(fun _ => ⟨fun _ => 0, fun _ _ => 0, 0⟩), fun _ => 1⟩ j x

/-- Analyticity of the source-free interaction in the fixed local-jet and
normalization coordinates on a smaller polydisc. The history at a point is
the literal coordinate perturbation `jetFlowHistoryAdd`; there is no
arbitrary reparameterization of histories. -/
@[expose] noncomputable def ConditionalRenormalizedTreesActionAnalyticStatement
    (D : AdaptedInfraredCutoffData) (j : ℕ)
    (U : Set (ConditionalRenormalizedTreesHistoryCoordinates j))
    (shells : SourceRGNormalizedShells)
    (V₀ : JetKernel D.shell.p) (κ : ℝ) (ρ : {x : ℝ // 0 < x}) : Prop :=
  let Q : JetKernelTreeNormParameters := ⟨κ, ρ.val, infraredScale D.shell j, ρ.property,
    div_pos D.shell.dStar.property (by positivity)⟩
  ∃ F : ConditionalRenormalizedTreesHistoryCoordinates j →
      JetKernelTreeFullSpace D.shell.p Q,
    AnalyticOnNhd ℂ F U ∧ ∀ x ∈ U,
      Quotient.mk (sourceRGActionSetoid D j) (F x).val =
        coefficientRgSampledIntegratedAction D shells
          (conditionalRenormalizedTreesHistoryOfCoordinates j x) V₀ j

end TiltedIsing.Impl.RG

/-!
## Statements

### Initial endpoints, Theorem 5.17 [`thm:conditional-renormalized-trees`]

Verbatim Lean statement:

```lean
@[expose] noncomputable def ConditionalRenormalizedTreesEndpointVerificationStatement
    {Ξ : Type} [TopologicalSpace Ξ]
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ε : ConditionalRGDegreeParameter) : Prop :=
    let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧
      4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∃ D : FirstIntegrationCutoff, D.weights = w ∧ D.d.val = d ∧
      FirstParametersUsesProfile D firstParametersProfile ∧
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ R C c₁ : ℝ,
      ∃ s κ : {x : ℝ // 0 < x}, ∃ η : ℝ,
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧ s.val ≤ 1 ∧ s.val ≤ d ∧
      0 < η ∧ 2*κ.val*Real.sqrt s.val + η ≤ a.val ∧
      Tendsto (initialEndpoint_initialBudget s.val η C c₁) atTop (nhds 0) ∧
      (∀ m : ℕ, 1 ≤ m →
        1 ≤ ((2*m : ℕ) : ℝ)/2 - 2 + initialEndpoint_subtractionOrder (2*m)) ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ sites : ℕ ≃ HexCoord,
      let δ := C * Real.exp (-c₁ * Real.rpow β (2/5))
      ∃ W : RenormalizedQuasiparticleInteraction,
        W.lattice.coefficient = (fun _ α x =>
          initialEndpoint_orderedSupport (initialEndpoint_bulkSignedKernel Q L T D twist firstParametersProfile.toFun d sites)
            (initialEndpoint_originalTuple α x)) ∧
        W.kernel = initialEndpoint_fermiKernel
          (initialEndpoint_bulkSignedKernel Q L T D twist firstParametersProfile.toFun d sites)
          (initialEndpoint_fermiPoints w) ∧
        W.fermiPoint = initialEndpoint_fermiPoints w ∧ W.radius = d ∧
        conditionalRGInfraredEndpointNorm ε s κ W.kernel ≤
          ENNReal.ofReal (initialEndpoint_initialBudget s.val η C c₁ β) ∧
        InitialEndpointMomentBudget W ε s κ
          (initialEndpoint_initialBudget s.val η C c₁ β) ∧
        InitialEndpointLocalization W ∧
        InitialEndpointScaleGain W ε s κ
          (initialEndpoint_initialBudget s.val η C c₁ β) ∧
        (∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
          (∀ (J : Finset FirstSourceEdge) (sites' : ℕ ≃ HexCoord)
            (window : Finset HexVertex) (r : ℕ),
            initialEndpoint_sourceMomentNorm
              (firstBulkWindowTaylorKernel (firstSourceFiniteInputMap J)
                (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
                L T D firstParametersProfile.toFun d sites' window)
              ⟨a.val/2, half_pos a.property⟩ c ρ r ≤
            ENNReal.ofReal ((Nat.factorial r : ℝ)/(a.val/2)^r) *
              ENNReal.ofReal (C*(δ+(ρ : ℝ)))) ∧
          ∀ (J : Finset FirstSourceEdge) (A : FirstSourceEdge → ℂ),
            (∀ e ∈ J, ‖A e‖ ≤ (ρ : ℝ)) → ∀ (v : ℝ) (root : HexVertex),
            (∑ e ∈ J, if root ∈ firstSourceFreeSupport e then
              ‖firstSourceFreeCoefficient D.weights twist A e‖ *
                Real.exp (v*(firstSourceFreeSupport e).card) else 0) ≤
              (6*Real.exp (2*v)) * (ρ : ℝ))
```

* The parameter fixes a sufficiently small positive ε.
* The outer witnesses choose the bulk cutoff and norm parameters before taking β to infinity.
* The coefficients of W identify the actual first-step kernels before and after flavor splitting.
* The endpoint norm bound and the vanishing budget are on this same W.
* The moment budget and localization clauses account for the Taylor remainder gain.
* The source moment bound uses the absolute Taylor kernels, including repeated and coincident marks.
* The final bound uses the separate free-source kernel and is proportional to ρ.
* The discharge theorem uses exactly the honeycomb-parity, weighted-bulk and free-liquid law-existence inputs.

### Internal scaling, the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]

Verbatim Lean statement:

```lean
@[expose] def ConditionalRenormalizedTreesScalingStatement (loss : ℝ) : Prop :=
  ∀ f : ℕ, Even f → 2 ≤ f →
    (2 : ℝ) - (f : ℝ) / 2 - shortMemoryLocalizationGain f ≤ -1 ∧
      15 / 16 ≤ (f : ℝ) / 2 + shortMemoryLocalizationGain f - 2 - loss * f
```

* The quantifiers cover all positive even field degrees.
* The source localization orders are those in ShortMemoryExponents.
* The first inequality is the negative scaling dimension.
* The second inequality retains the normalization loss and the degree-uniform reserve.
* The discharge theorem implements the smallness choice using loss ≤ 1/96.

### Initial-memory, local memory, and truncation clauses

These propositions use the re-exported source statements in
`ConditionalRenormalizedTreesSourceInitialMemory`,
`ConditionalRenormalizedTreesSourceLocalMemory`, and
`ConditionalRenormalizedTreesSourceTruncation`. They apply to the
physical adapted momentum classes and use Taylor subtraction itself.
The signed cumulant uses the ordered Wick data.
The propositions still need the simultaneous marked bounds and uniform
smallness/constant scopes to be assembled into the parent statement.

### Action analyticity, Theorem 5.17 [`thm:conditional-renormalized-trees`]

```lean
abbrev ConditionalRenormalizedTreesHistoryCoordinates (j : ℕ) :=
  Fin (j + 1) → JetFlowLocalVector × ℂ

@[expose] def conditionalRenormalizedTreesHistoryPolydisc (j : ℕ)
    (rLocal rNormalization : ℝ) :
    Set (ConditionalRenormalizedTreesHistoryCoordinates j) :=
  {x | ∀ k : Fin (j + 1), ‖(x k).1‖ < rLocal ∧ ‖(x k).2‖ < rNormalization}

@[expose] noncomputable def ConditionalRenormalizedTreesActionAnalyticStatement
    (D : AdaptedInfraredCutoffData) (j : ℕ)
    (U : Set (ConditionalRenormalizedTreesHistoryCoordinates j))
    (shells : SourceRGNormalizedShells)
    (V₀ : JetKernel D.shell.p) (κ : ℝ) (ρ : {x : ℝ // 0 < x}) : Prop :=
  let Q : JetKernelTreeNormParameters := ⟨κ, ρ.val, infraredScale D.shell j, ρ.property,
    div_pos D.shell.dStar.property (by positivity)⟩
  ∃ F : ConditionalRenormalizedTreesHistoryCoordinates j →
      JetKernelTreeFullSpace D.shell.p Q,
    AnalyticOnNhd ℂ F U ∧ ∀ x ∈ U,
      Quotient.mk (sourceRGActionSetoid D j) (F x).val =
        coefficientRgSampledIntegratedAction D shells
          (conditionalRenormalizedTreesHistoryOfCoordinates j x) V₀ j
```

* The coordinates are exactly the local dimensionless jets and
  normalization-ratio increments through scale `j`.
* `conditionalRenormalizedTreesHistoryOfCoordinates` feeds those coordinates
  directly into the prescribed history; arbitrary history reparameterizations
  are excluded.
* The first conjunct asserts analyticity in the finite root chart on the
  product-coordinate polydisc.
* The second identifies the class of every value with the signed
  source interaction in the actual adapted physical momentum region.
* The root chart measures the norm at the scale s_j. The bridge has
  to choose the other constants and the polydisc size uniformly in j.

These are statement components. They leave open the physical
identification and convergence of the all-order representative
recursion under the source hypotheses.
-/
