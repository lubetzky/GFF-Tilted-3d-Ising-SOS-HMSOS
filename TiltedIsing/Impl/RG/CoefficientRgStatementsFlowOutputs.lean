-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsFirstIntegration
public import TiltedIsing.Impl.RG.CoefficientRgSampledRecursion
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointVerificationFamily

/-!
# Flow-level first-integration interfaces for coefficient-RG

Split from `CoefficientRgStatementsFirstIntegration` (file-size rule): the
theorem-level Props of `thm:conditional-renormalized-trees`,
`thm:critical-flow-fixed-dispersion` (imported ),
`thm:matched-bulk-flow`, and the separately named hypothesis-discharge
assertion of the proof of Theorem 5.1 [`thm:coefficient-rg`] (§5.8 [`sec:rg-proof-completion`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Lozenge.TorusPatterns
open TiltedIsing.Impl.Grassmann
open scoped ENNReal
open scoped ComplexConjugate
open scoped BigOperators

/-! ### Remaining theorem-level first-integration interfaces -/

/-- Derivative-level truncation with the history coordinates fixed to the
local dimensionless coefficients and normalization ratios in their source
polydisc. Shells are fixed input data, not an arbitrary parameter map. -/
@[expose] noncomputable def ConditionalRenormalizedTreesCoordinateDerivativeTruncationStatement
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (V₀ : JetKernel D.shell.p) (κ : ℝ) (ρ : {x : ℝ // 0 < x})
    (j : ℕ) (U : Set (ConditionalRenormalizedTreesHistoryCoordinates j)) : Prop :=
  ConditionalRenormalizedTreesSourceDerivativeTruncationStatement D
    (fun _ : ConditionalRenormalizedTreesHistoryCoordinates j => shells)
    (fun x => conditionalRenormalizedTreesHistoryOfCoordinates j x) V₀ κ ρ j U

/-- Root-class truncation on the same fixed history-coordinate polydisc. -/
@[expose] noncomputable def ConditionalRenormalizedTreesCoordinateRootTruncationStatement
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (V₀ : JetKernel D.shell.p) (κ ρ : ℝ) (j : ℕ)
    (U : Set (ConditionalRenormalizedTreesHistoryCoordinates j)) : Prop :=
  ConditionalRenormalizedTreesRootTruncationStatement D
    (fun _ : ConditionalRenormalizedTreesHistoryCoordinates j => shells)
    (fun x => conditionalRenormalizedTreesHistoryOfCoordinates j x) V₀ κ ρ j U

/-- Joint analyticity in the fixed history coordinates and in the initial
interaction coordinates. The potential coordinate is the finite-norm
Banach chart for `V₀`; one smaller product polydisc contains the actual
initial interaction and the history polydisc (Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def ConditionalRenormalizedTreesJointActionAnalyticStatement
    (D : AdaptedInfraredCutoffData) (j : ℕ)
    (U : Set (ConditionalRenormalizedTreesHistoryCoordinates j))
    (shells : SourceRGNormalizedShells) (V₀ : JetKernel D.shell.p)
    (κ : ℝ) (ρ : {x : ℝ // 0 < x}) : Prop :=
  let Q : JetKernelTreeNormParameters := ⟨κ, ρ.val, infraredScale D.shell j, ρ.property,
    div_pos D.shell.dStar.property (by positivity)⟩
  ∃ v₀ : JetKernelTreeFullSpace D.shell.p Q,
    v₀.val = V₀ ∧
    ∃ rV : ℝ, 0 < rV ∧ ‖v₀‖ < rV ∧
      ∃ F : (ConditionalRenormalizedTreesHistoryCoordinates j ×
          JetKernelTreeFullSpace D.shell.p Q) → JetKernelTreeFullSpace D.shell.p Q,
        AnalyticOnNhd ℂ F
          {z | z.1 ∈ U ∧ z.2 ∈ Metric.ball 0 rV} ∧
        ∀ x ∈ U, ∀ v : JetKernelTreeFullSpace D.shell.p Q, ‖v‖ < rV →
          Quotient.mk (sourceRGActionSetoid D j) (F (x, v)).val =
            coefficientRgSampledIntegratedAction D shells
              (conditionalRenormalizedTreesHistoryOfCoordinates j x) v.val j

/-- The analyticity and truncation outputs under the hypotheses stated in
the conditional tree theorem.  The endpoint norm and history bounds are
kept as antecedents, so the output does not strengthen the source theorem.
The derivative-level and root-class truncations are stated separately in
the source (Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
def ConditionalRenormalizedTreesAnalyticTruncationStatement
    (D : AdaptedInfraredCutoffData)
    (κ c₁ cΓ : {x : ℝ // 0 < x})
    (ε : ConditionalRGDegreeParameter) (ε₀ : ℝ)
    (W : RenormalizedQuasiparticleInteraction)
    (hp : W.fermiPoint = D.shell.p) (δ : ℝ)
    (ρ : {x : ℝ // 0 < x}) (shells : SourceRGNormalizedShells)
    (j : ℕ) (rLocal rNormalization : ℝ) : Prop :=
  let U := conditionalRenormalizedTreesHistoryPolydisc j rLocal rNormalization
  (ε.val ≤ ε₀ ∧ 1 ≤ ρ.val ∧ ε₀ ≤ ρ.val⁻¹ ∧
    0 < rLocal ∧ 0 < rNormalization ∧
    rLocal ≤ ε.val ∧ rNormalization ≤ ε.val ∧
    0 ≤ δ ∧ δ ≤ ε.val ∧
    conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤
      ENNReal.ofReal δ) →
  (∀ x ∈ U, SourceRGHistoryBounds D κ.val c₁.val cΓ.val ε.val j
      shells (conditionalRenormalizedTreesHistoryOfCoordinates j x)) →
  let V : JetKernel D.shell.p := hp ▸ W.toJetKernel
  ConditionalRenormalizedTreesJointActionAnalyticStatement D j U shells V κ.val ρ ∧
  (∀ x ∈ U, ConditionalRenormalizedTreesSourceRepresentationStatement
    D shells (conditionalRenormalizedTreesHistoryOfCoordinates j x) V κ.val ρ.val j) ∧
  ConditionalRenormalizedTreesCoordinateDerivativeTruncationStatement
    D shells V κ.val ρ j U ∧
  ConditionalRenormalizedTreesCoordinateRootTruncationStatement
    D shells V κ.val ρ.val j U

/-- The conditional tree theorem includes its initial endpoint, uniform
short-memory estimates, and the analytic-representation/truncation clauses
under their stated small-endpoint, small-history, and shell hypotheses.
Source: Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
def ConditionalRenormalizedTreesStatement [LinearOrder FieldOccurrence] : Prop :=
  ∀ {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (w : LiquidHoneycombWeights),
    (∀ ε : ConditionalRGDegreeParameter,
      ConditionalRenormalizedTreesEndpointVerificationFamilyStatement w F ε) ∧
    ∀ (D : AdaptedInfraredCutoffData) (κ c₁ cΓ : {x : ℝ // 0 < x}),
      ConditionalRenormalizedTreesUniformShortMemoryStatement D κ c₁ cΓ ∧
      ∃ (ρ : {x : ℝ // 0 < x}) (ε₀ : ℝ), 1 ≤ ρ.val ∧ 0 < ε₀ ∧ ε₀ ≤ ρ.val⁻¹ ∧
      ∀ (ε : ConditionalRGDegreeParameter), ε.val ≤ ε₀ →
      ∀ (W : RenormalizedQuasiparticleInteraction)
        (hp : W.fermiPoint = D.shell.p) (δ : ℝ)
        (shells : SourceRGNormalizedShells)
        (j : ℕ) (rLocal rNormalization : ℝ),
        ConditionalRenormalizedTreesAnalyticTruncationStatement
          D κ c₁ cΓ ε ε₀ W hp δ ρ shells j rLocal rNormalization

/-- The fixed shell dispersion, its real matched linear map, and the adapted
reference model in the source critical-flow hypothesis (Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
structure CoefficientRgFixedDispersionData where
  adapted : AdaptedInfraredCutoffData
  dispersion : CoefficientRgMatchedLinearDispersion
  linearMatchesShell : ∀ p : EuclideanSpace ℝ (Fin 2),
    (∑ i : Fin 2, dispersion.ell i * (p i : ℂ)) =
      linearDispersion adapted.shell 0 (p 0, p 1)

/-- A critical-flow output retains the effective interaction as its
representative-independent source action class: `action` carries the
classes with their readouts, beta increments and root norms (the internal
fields of `CoefficientRgEffectiveActionHistory`). The carrier itself does not
say which flow the classes, the history and the budget `delta` belong to; the
matched statement ties them to the actual causal flow
(`CoefficientRgMatchedBulkFlowOutput.FlowIsCausal`: the history solves the causal
recursion, the classes are `coefficientRgSampledIntegratedAction` of that recursion) and
`delta` to `d_β` (`MatchedBulkFlowStatement`). The former free fields
`flowRules`, `trajectory`, `trajectory_history`, `trajectory_initialQuartic_eq`,
`uniqueTrajectory` (a uniqueness assertion about the free `flowRules`),
`localReadout_eq` and `betaIncrement_eq` are REMOVED: the `CriticalFlowFixedDispersionStatement`
carries none of them, and the history-to-readout identity of `localReadout_eq`
is not asserted by the source in that form for the causal recursion. -/
structure CoefficientRgCriticalFlowOutput
    (D : AdaptedInfraredCutoffData) (κ ρ ε : ℝ)
    (V : JetKernel D.shell.p) where
  dispersion : CoefficientRgMatchedLinearDispersion
  history : CriticalFlowHistory (Fin 2) (Fin 2 × Fin 2)
  action : CoefficientRgEffectiveActionHistory D κ ρ
  initialInteraction : JetKernel D.shell.p
  initialInteraction_eq : initialInteraction = V
  t : ℝ
  delta : ℝ
  initialQuartic_eq : history.lambda 0 = t
  lambdaLimit : ℝ
  initialEndpointBudget : 0 ≤ delta
  smallness : delta ≤ ε ^ 2 ∧ SourceCriticalHistorySmall history ε ρ
  decay : ∃ C : ℝ, 0 < C ∧
    let a := delta + infraredScale D.shell 0 * |t| + t ^ 2
    (∀ j, criticalFlowQuadraticCoefficientNorm (history.q j) +
      |history.lambda (j + 1) - history.lambda j| +
      |history.lambda j - lambdaLimit| ≤ C * a *
        (((2 : ℝ) ^ (-criticalHistoryExponent)) ^ j)) ∧
    |lambdaLimit - t| ≤ C * a
  referenceNormalization : ℕ → ℝ
  referenceNormalization_pos : ∀ j, 0 < referenceNormalization j
  referenceNormalization_zero : referenceNormalization 0 = 1
  referenceNormalization_ratio : ∃ C : ℝ, 0 < C ∧ ∀ j,
      |referenceNormalization (j + 1) / referenceNormalization j - 1| ≤
        C * (|t| + (delta + infraredScale D.shell 0 * |t| + t ^ 2)) ^ 2

/-- Matched bulk output: the paired dressed Fermi points and differential,
the matched linear dispersion, and the actual critical flow with its source
normalization and sampled tree expansion. -/
structure CoefficientRgMatchedBulkFlowOutput
    (D : AdaptedInfraredCutoffData) (κ ρ : ℝ) where
  pPlus : ℝ × ℝ
  pMinus : ℝ × ℝ
  dispersionWeights : LiquidHoneycombWeights
  freeFermiPoint : ℝ × ℝ
  freeFermiPoint_eq : freeFermiPoint = liquidRootPlus dispersionWeights
  dressedDifferential : Fin 2 → ℂ
  conjugateDifferential : Fin 2 → ℂ
  dispersion : CoefficientRgMatchedLinearDispersion
  initialInteraction : JetKernel D.shell.p
  epsilon : ℝ
  flow : CoefficientRgCriticalFlowOutput D κ ρ epsilon initialInteraction
  beta : ℝ
  differential_eq : dispersion.ell = dressedDifferential
  flow_dispersion_eq : flow.dispersion = dispersion
  freeDifferential : Fin 2 → ℂ
  movingConstant : ℝ
  movingConstant_pos : 0 < movingConstant
  movingExponent : ℝ
  movingExponent_pos : 0 < movingExponent
  dBeta : ℝ
  dBeta_pos : 0 < dBeta
  dBeta_eq : dBeta = movingConstant *
    Real.exp (-movingExponent * Real.rpow beta (2 / 5 : ℝ))
  pairedFermiPoints : pMinus = (-pPlus.1, -pPlus.2)
  matchingConstant : ℝ
  matchingConstant_pos : 0 < matchingConstant
  matchingBound : ‖pPlus - freeFermiPoint‖ +
      ‖dressedDifferential - freeDifferential‖ ≤ matchingConstant * dBeta
  differentialPairing : ∀ i,
    conjugateDifferential i = -conj (dressedDifferential i)
  flowBound : ∃ C : ℝ, 0 < C ∧ ∀ j,
    criticalFlowQuadraticCoefficientNorm (flow.history.q j) +
      |flow.history.lambda (j + 1) - flow.history.lambda j| +
      |flow.history.lambda j - flow.lambdaLimit| ≤
        C * dBeta * (((2 : ℝ) ^ (-criticalHistoryExponent)) ^ j)
  limitingQuarticBound : ∃ C : ℝ, 0 < C ∧ |flow.lambdaLimit| ≤ C * dBeta
  referenceNormalization : ℕ → ℝ
  referenceNormalization_pos : ∀ j, 0 < referenceNormalization j
  referenceNormalization_eq_flow : referenceNormalization = flow.referenceNormalization
  referenceNormalizationBound : ∃ C : ℝ, 0 < C ∧ ∀ j,
    |referenceNormalization (j + 1) / referenceNormalization j - 1| ≤
      C * dBeta ^ 2
  normalizedShells : SourceRGNormalizedShells
  prescribedHistory : JetKernelPrescribedHistory
  sourceFreeTreeExpansion : ∀ j,
    ConditionalRenormalizedTreesSampledRepresentationStatement D normalizedShells
      prescribedHistory initialInteraction κ ρ j
  actualInitialQuadratic : JetLocalCoefficients
  criticalInitialQuadratic : JetLocalCoefficients
  actualInitialQuadratic_eq : actualInitialQuadratic = criticalInitialQuadratic
  actualInitialQuadratic_flow_eq : actualInitialQuadratic = flow.action.localReadout 0

/-- The matched linear dispersion of a matched-flow output is the
linearization of the flow's fixed dispersion at its plus zero: the plus
Fermi point is the plus zero of the adapted shell dispersion and
`L₊(p) = ℓ₁p₁ + ℓ₂p₂` is its differential there (Theorem 5.29 [`thm:matched-bulk-flow`]; §5.7.2 [`sec:height-covariance`]). -/
def CoefficientRgMatchedBulkFlowOutput.ShellMatched
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κ ρ) : Prop :=
  D.shell.p 0 = O.pPlus ∧
    ∀ p : EuclideanSpace ℝ (Fin 2),
      (∑ i : Fin 2, O.dispersion.ell i * (p i : ℂ)) =
        linearDispersion D.shell 0 (p 0, p 1)

/-- The point `p(ρ)` of `prop:fixed-zero-tuning` (§5.5.3 [`sec:fixed-sector-limit`]) at the density
`ρ = (θ₁, θ₂, 1)/(1+θ₁+θ₂)`, in the ORIENTATION convention:
the density `coefficientRgDensity θ₁ θ₂ i` is that of edge orientation `i`, whose weight is
`(c, b, a)_i`, and `kasteleynSymbol w = a + b e^{ik₁} + c e^{ik₂}`; the plus zero of the free
symbol with orientation weights `∝ sin πρ_i` is `(π(1 − ρ₀), −π(1 − ρ₁))` (the source's
`(π(1−ρ₃), −π(1−ρ₂))` with `ρ_r` the density of orientation `r − 1`). It is
`coefficientRgOrientedFermiMomentum` of that density. -/
@[expose] noncomputable def coefficientRgFixedZeroMomentum (θ₁ θ₂ : ℝ) : ℝ × ℝ :=
  (Real.pi * (1 - coefficientRgDensity θ₁ θ₂ 0),
    -Real.pi * (1 - coefficientRgDensity θ₁ θ₂ 1))

/-- The hypothesis-discharge assertion made in
the proof of Theorem 5.1 [`thm:coefficient-rg`], §5.8 [`sec:rg-proof-completion`]. The first-step kernel
must meet both child thresholds: `δ ≤ ε` for the conditional tree estimate
and `δ ≤ ε²` for the fixed-dispersion flow. The tree history bounds include
the local-coefficient and normalization-ratio conditions; the source shell
bounds supply the uniform propagator hypotheses. The torus output provides
a source-evaluated kernel norm bound and exponentially small `deltaBeta`; its
fixed-root family now identifies the bulk source series with the actual
signed expansion. The endpoint-norm and history bridges remain separate
from the source-node premises. -/
def FirstIntegrationHypothesisDischargeStatement
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData)
    (κ c₁ cΓ : {x : ℝ // 0 < x})
    (εtree : ConditionalRGDegreeParameter) (εcrit δ ρ : ℝ)
    (j : ℕ) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (W : ConditionalRGOrderedKernelFamily)
    (Kbulk : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (Hcrit : SourceCriticalHistory) : Prop :=
  W = coefficientRgTorusFirstStepOrderedBulkKernel Kbulk p ∧
    0 < εcrit ∧ 0 < ρ ∧ ρ ≤ εcrit ∧
    0 ≤ δ ∧ δ ≤ εtree.val ∧ δ ≤ εcrit ^ 2 ∧
    conditionalRGInfraredEndpointNorm εtree D.shell.dStar κ W ≤
      ENNReal.ofReal δ ∧
    SourceRGHistoryBounds D κ.val c₁.val cΓ.val εtree.val j g H ∧
    SourceCriticalHistorySmall Hcrit εcrit ρ

/-- The identification field in the first-step output makes the endpoint
norm in the discharge statement a norm of the signed bulk family. -/
theorem firstIntegrationHypothesisDischarge_endpointNormBridge
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (κ : {x : ℝ // 0 < x})
    (εtree : ConditionalRGDegreeParameter) (δ : ℝ)
    (W : ConditionalRGOrderedKernelFamily)
    (Kbulk : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (hW : W = coefficientRgTorusFirstStepOrderedBulkKernel Kbulk p)
    (hbulk : conditionalRGInfraredEndpointNorm εtree D.shell.dStar κ
      (coefficientRgTorusFirstStepOrderedBulkKernel Kbulk p) ≤ ENNReal.ofReal δ) :
    conditionalRGInfraredEndpointNorm εtree D.shell.dStar κ W ≤ ENNReal.ofReal δ := by
  rw [hW]
  exact hbulk

/-- Assemble the separate first-step norm bridge, the two threshold choices,
and the exact history outputs used by the tree and fixed-dispersion children. -/
theorem firstIntegrationHypothesisDischarge_of_components
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData)
    (κ c₁ cΓ : {x : ℝ // 0 < x})
    (εtree : ConditionalRGDegreeParameter) (εcrit δ ρ : ℝ)
    (j : ℕ) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (W : ConditionalRGOrderedKernelFamily)
    (Kbulk : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (Hcrit : SourceCriticalHistory)
    (hW : W = coefficientRgTorusFirstStepOrderedBulkKernel Kbulk p)
    (hεcrit : 0 < εcrit) (hρ : 0 < ρ) (hρcrit : ρ ≤ εcrit)
    (hδ : 0 ≤ δ) (hδtree : δ ≤ εtree.val) (hδcrit : δ ≤ εcrit ^ 2)
    (hbulk : conditionalRGInfraredEndpointNorm εtree D.shell.dStar κ
      (coefficientRgTorusFirstStepOrderedBulkKernel Kbulk p) ≤ ENNReal.ofReal δ)
    (hhistory : SourceRGHistoryBounds D κ.val c₁.val cΓ.val εtree.val j g H)
    (hcrit : SourceCriticalHistorySmall Hcrit εcrit ρ) :
    FirstIntegrationHypothesisDischargeStatement D κ c₁ cΓ εtree εcrit δ ρ j g H W
      Kbulk p Hcrit := by
  exact ⟨hW, hεcrit, hρ, hρcrit, hδ, hδtree, hδcrit,
    firstIntegrationHypothesisDischarge_endpointNormBridge D κ εtree δ W Kbulk p hW hbulk,
    hhistory, hcrit⟩

end TiltedIsing.Impl.RG

/-! ## `FirstIntegrationHypothesisDischargeStatement`

Verbatim Lean statement:

```lean
def FirstIntegrationHypothesisDischargeStatement
 [LinearOrder FieldOccurrence]
 (D: AdaptedInfraredCutoffData)
 (κ c₁ cΓ : {x: ℝ // 0 < x})
 (εtree: ConditionalRGDegreeParameter) (εcrit δ ρ : ℝ)
 (j: ℕ) (g: SourceRGNormalizedShells)
 (H: JetKernelPrescribedHistory) (W: ConditionalRGOrderedKernelFamily)
 (Kbulk: Finset FieldOccurrence → ℂ) (p: Fin 2 → ℝ × ℝ)
 (Hcrit: SourceCriticalHistory): Prop :=
 W = coefficientRgTorusFirstStepOrderedBulkKernel Kbulk p ∧
 0 < εcrit ∧ 0 < ρ ∧ ρ ≤ εcrit ∧
 0 ≤ δ ∧ δ ≤ εtree.val ∧ δ ≤ εcrit ^ 2 ∧
 conditionalRGInfraredEndpointNorm εtree D.shell.dStar κ W ≤
 ENNReal.ofReal δ ∧
 SourceRGHistoryBounds D κ.val c₁.val cΓ.val εtree.val j g H ∧
 SourceCriticalHistorySmall Hcrit εcrit ρ
```

* Tree endpoint norm and `δ ≤ εtree`: source child hypotheses at Theorem 5.17 [`thm:conditional-renormalized-trees`].
* Local coefficients, normalization ratios, and uniform shell bounds:
 `SourceRGHistoryBounds`, the exact history input to the tree statement.
* Fixed-flow smallness `δ ≤ εcrit²` and history smallness:
 `SourceCriticalHistorySmall`, matching Theorem 5.25 [`thm:critical-flow-fixed-dispersion`].
* The torus first-step family identifies its fixed-root `bulkKernel` with the
 signed bulk source expansion via
 `coefficientRgTorusFirstStepSignedBulkExpansion`; the coefficient of
 `A^m` already includes `1/m!`, and the evaluator uses only `A^m`.
* The identification conjunct is the ordered kernel used in both downstream
 endpoint hypotheses; the norm is measured on that same identified signed
 bulk family.
* The discharge helper takes the exact
 `CriticalFlowFixedDispersionStatement base κ` as its named premise. Its
 output supplies the causal history coordinates, reference normalizations,
 normalized shells, and source-tree representations at Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]. The
 prescribed and critical histories must be identified with these outputs
 when deriving the history clauses.
* The endpoint norm is derived from `bulkKernelBound` by
 `coefficientRgTorusFirstStepBulkEndpointNormBound`; its exponential bound
 is eventually below both thresholds by
 `coefficientRgTorusFirstStepBulkEndpointNorm_small_eventually`. The finite
 torus numerical estimate is separate and does not itself imply the ordered
 bulk endpoint estimate.
* `SourceRGHistoryBounds` includes `SourceRGShellBounds`: annulus support,
 differentiated Gram and weighted line estimates, and smoothness for
 each normalized shell. The fixed-dispersion output supplies the 
 shell formula and history ratios. 
* The proved numerical component is
 `firstIntegrationHypothesisDischarge_numericAndFixedFlow`, with the exact
 fixed-dispersion Prop named in its arguments. The signed-bulk identification
 and anchored-to-endpoint norm bridge are present; the remaining derivation
 is the full tree-history input, especially its shell-control conjunct.
 This helper is not imported as a premise by a source node.

-/

/-! ### `firstIntegrationHypothesisDischarge_endpointNormBridge`

Verbatim Lean statement:

```lean
theorem firstIntegrationHypothesisDischarge_endpointNormBridge
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (κ : {x : ℝ // 0 < x})
    (εtree : ConditionalRGDegreeParameter) (δ : ℝ)
    (W : ConditionalRGOrderedKernelFamily)
    (Kbulk : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (hW : W = coefficientRgTorusFirstStepOrderedBulkKernel Kbulk p)
    (hbulk : conditionalRGInfraredEndpointNorm εtree D.shell.dStar κ
      (coefficientRgTorusFirstStepOrderedBulkKernel Kbulk p) ≤ ENNReal.ofReal δ) :
    conditionalRGInfraredEndpointNorm εtree D.shell.dStar κ W ≤ ENNReal.ofReal δ := by
  rw [hW]
  exact hbulk
```

* `hW` is the new first-step identification with the ordered flavor lift of
  the source-free signed bulk coefficients (Theorem 5.13 [`thm:bulk-first-step`]; Theorem 5.15 [`thm:torus-first-step`]).
* `hbulk` is the ordered bulk endpoint estimate furnished by
  `coefficientRgTorusFirstStepBulkEndpointNormBound` from its anchored bound.
* The conclusion is the endpoint-norm clause used at Theorem 5.17 [`thm:conditional-renormalized-trees`]; Theorem 5.25 [`thm:critical-flow-fixed-dispersion`].

-/

/-!
## First-integration flow interfaces

### `ConditionalRenormalizedTreesStatement`

Verbatim Lean statement:

```lean
def ConditionalRenormalizedTreesAnalyticTruncationStatement
 (D: AdaptedInfraredCutoffData)
 (κ c₁ cΓ : {x: ℝ // 0 < x})
 (ε : ConditionalRGDegreeParameter) (ε₀ : ℝ)
 (W: RenormalizedQuasiparticleInteraction)
 (hp: W.fermiPoint = D.shell.p) (δ : ℝ)
 (ρ : {x: ℝ // 0 < x}) (shells: SourceRGNormalizedShells)
 (j: ℕ) (rLocal rNormalization: ℝ): Prop :=
 let U := conditionalRenormalizedTreesHistoryPolydisc j rLocal rNormalization
 (ε.val ≤ ε₀ ∧ 1 ≤ ρ.val ∧ ε₀ ≤ ρ.val⁻¹ ∧
 0 < rLocal ∧ 0 < rNormalization ∧
 rLocal ≤ ε.val ∧ rNormalization ≤ ε.val ∧
 0 ≤ δ ∧ δ ≤ ε.val ∧
 conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤
 ENNReal.ofReal δ) →
 (∀ x ∈ U, SourceRGHistoryBounds D κ.val c₁.val cΓ.val ε.val j
 shells (conditionalRenormalizedTreesHistoryOfCoordinates j x)) →
 let V: JetKernel D.shell.p := hp ▸ W.toJetKernel
 ConditionalRenormalizedTreesJointActionAnalyticStatement D j U shells V κ.val ρ ∧
 (∀ x ∈ U, ConditionalRenormalizedTreesSourceRepresentationStatement
 D shells (conditionalRenormalizedTreesHistoryOfCoordinates j x) V κ.val ρ.val j) ∧
 ConditionalRenormalizedTreesCoordinateDerivativeTruncationStatement
 D shells V κ.val ρ j U ∧
 ConditionalRenormalizedTreesCoordinateRootTruncationStatement
 D shells V κ.val ρ.val j U

def ConditionalRenormalizedTreesStatement [LinearOrder FieldOccurrence]: Prop :=
 ∀ {Ξ : Type} [TopologicalSpace Ξ] (F: TemperatureIndexedFamily Ξ)
 (w: LiquidHoneycombWeights),
 (∀ ε : ConditionalRGDegreeParameter,
 ConditionalRenormalizedTreesEndpointVerificationFamilyStatement w F ε) ∧
 ∀ (D: AdaptedInfraredCutoffData) (κ c₁ cΓ : {x: ℝ // 0 < x}),
 ConditionalRenormalizedTreesUniformShortMemoryStatement D κ c₁ cΓ ∧
 ∃ (ρ : {x: ℝ // 0 < x}) (ε₀ : ℝ), 1 ≤ ρ.val ∧ 0 < ε₀ ∧ ε₀ ≤ ρ.val⁻¹ ∧
 ∀ (ε : ConditionalRGDegreeParameter), ε.val ≤ ε₀ →
 ∀ (W: RenormalizedQuasiparticleInteraction)
 (hp: W.fermiPoint = D.shell.p) (δ : ℝ)
 (shells: SourceRGNormalizedShells)
 (j: ℕ) (rLocal rNormalization: ℝ),
 ConditionalRenormalizedTreesAnalyticTruncationStatement
 D κ c₁ cΓ ε ε₀ W hp δ ρ shells j rLocal rNormalization
```

* Smallness of `ε` (Theorem 5.17 [`thm:conditional-renormalized-trees`] takes `ε` sufficiently
 small) — the analytic clause has an EXISTENTIAL
 threshold: `∃ ρ ε₀` (with `1 ≤ ρ`, `0 < ε₀ ≤ ρ⁻¹` as conjuncts, so the
 antecedent of `ConditionalRenormalizedTreesAnalyticTruncationStatement` cannot
 be made false by the choice), then `∀ ε ≤ ε₀`; `ρ, ε₀` depend only on
 `D, κ, c₁, cΓ`. The short-memory conjunct keeps its own
 `∃ ρ ε₀ C … ∀ ε ≤ ε₀` (the `ConditionalRenormalizedTreesUniformShortMemoryStatement`);
 the source states the analytic polydisc and the memory bounds as separate
 sentences, each for small `ε`.
* The family is a `TemperatureIndexedFamily`
 and the endpoint conjunct is the 
 `ConditionalRenormalizedTreesEndpointVerificationFamilyStatement w F ε` (split
 certificates of the slice `F.slice β`, constants before `β` uniform over the
 slices), for every `ε ∈ (0,1)` ( proves it at every `ε`,
 `conditionalRenormalizedTreesEndpointVerificationFamilyStatement_of_externalInputs`).
* Bulk initial endpoint and its decay/source estimates: the first conjunct.
* Conditional history, shell, and memory estimates: the `UniformShortMemory`
 conjunct at each `D, κ, c₁, cΓ`.
* Small endpoint and history hypotheses precede the analytic conclusion in
 `ConditionalRenormalizedTreesAnalyticTruncationStatement`.
* The first consequent is jointly analytic in the fixed history-coordinate
 polydisc and a smaller polydisc in the finite-norm coordinates of `V₀`;
 that potential polydisc contains the actual `hp ▸ W.toJetKernel`. The source-tree
 representation, derivative-level truncation, and root-class truncation
 remain stated separately as in the source. The transfer proof must
 instantiate the history coordinates as the local jets and normalization
 ratios.
* Source: Theorem 5.17 [`thm:conditional-renormalized-trees`], and the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. must prove this
 interface Prop from its endpoint, tree-memory, and truncation components.

### `CriticalFlowFixedDispersionStatement`

This source node is imported from the `CriticalFlowFixedDispersionStatement.lean`.
There is no local restatement. The imported statement fixes the adapted shell
and positive endpoint weight, chooses the scale and smallness constants in
source order, and asserts the causal recursion, uniqueness in the history
ball, decay, normalization ratios, and generated tree representation.

### `MatchedBulkFlowStatement`

Moved to `CoefficientRgMatchedCompensation.lean`, where it carries the tie of
the matched output to the moving first integration of the coefficients of
`F` with the compensating quadratic `J_y` (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]); its statement is
there.

The unproved adapter
obligation at §5.8 [`sec:rg-proof-completion`] is the separate
`FirstIntegrationHypothesisDischargeStatement`; it is not added to any
source-node premise.
-/

/-!
## `CoefficientRgMatchedDispersionAt` (moved)

`CoefficientRgMatchedDispersionAt` now lives in `CoefficientRgMatchedCompensation`,
with its statement: it carries the tie of the matched flow to the coefficients of
the admissible family.
-/

end
