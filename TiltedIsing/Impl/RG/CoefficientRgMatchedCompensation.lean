-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsFlowOutputs
public import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
public import TiltedIsing.Impl.RG.JetKernelLocalNorm
public import TiltedIsing.Impl.RG.MovingFirstIntegrationGaussianReorganizationNode
public import TiltedIsing.Impl.RG.MovingFirstIntegrationPhysical
public import TiltedIsing.Impl.RG.MovingFirstIntegrationPhysicalReality
public import TiltedIsing.Impl.RG.CriticalFlowDefs
public import TiltedIsing.Impl.RG.CriticalFlowSampledCausalBeta

/-!
# The compensated slow interaction of the matched bulk flow

From the proof of Theorem 5.29 [`thm:matched-bulk-flow`]: "The moving first
integration gives the slow interaction `U_{β,y} + J_y`. Its dimensionless
quadratic jets in the plus chart are
`q_0^phys(y) = (y_0 + s_0⁻¹ σ_y(p(y)), y_1 + ∇σ_y(p(y)))`. … the
compensating term is exactly `J_y` by eq. (5.25) [`eq:exact-slow-quadratic-identity`]."

`J_y` is the compensating quadratic of eq. (5.24) [`eq:physical-compensating-term`]
(Lemma 5.27 [`lem:moving-first-integration`]): in the plus chart its symbol is
`J_{y,+}(q) = s_0 y_0 + y_1 · q` (`physicalDispersionJetPlus`), in the minus
chart `J_{y,-}(q) = conj J_{y,+}(-q)` (`physicalDispersionJetMinus`,
eq. (5.21) [`eq:physical-dispersion`]). Read in scale-`s_0` units its local coefficients are
`ν_+ = y_0`, `v_{+,a} = y_{1,a}`, `ν_- = conj y_0`, `v_{-,a} = -conj y_{1,a}`,
with no quartic part.

The matched flow's initial interaction is therefore `U + J_y`, where `U` is
the jet-kernel form of the moving first-step physical interaction
(`movingFirstStepPhysicalInteraction`). Its readout is the readout of `U`
plus the jet of `J_y` (`coefficientRgCompensatedInitialInteraction_localReadout`).
The naive identification `initialInteraction = U` would force `y = 0`
(`coefficientRgCompensatedInitialInteraction_eq_self_iff`), whereas the
matching equation `Φ(y) = y` of the proof of Theorem 5.29 [`thm:matched-bulk-flow`] has its fixed point at a
generally nonzero `y`.

The statement `MatchedBulkFlowStatement` of `thm:matched-bulk-flow` lives here,
because it carries this tie (`CoefficientRgMatchedBulkFlowOutput.TiedToMovingFirstStep`):
the parameter of the first-step cutoff family is the chart parameter `y` in the
ball `|y| ≤ b⋆ s₀` (`DressedSourceParameter`), the family is the actual moving
fast family of `lem:moving-first-integration` (Lemma 5.27 [`lem:moving-first-integration`]), and the
coefficients are those of the admissible family at `(β, ξ)`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The local coefficients of the compensating quadratic `J_y` in scale-`s_0`
units (eq. (5.24) [`eq:physical-compensating-term`], Lemma 5.27 [`lem:moving-first-integration`]; plus jet
`physicalDispersionJetPlus`, minus jet by conjugation, eq. (5.21) [`eq:physical-dispersion`]). -/
def coefficientRgCompensatingJet (y : PhysicalChartParameter) : JetLocalCoefficients where
  nu w := if w = 0 then y.1 else star y.1
  slope w a := if w = 0 then (if a = 0 then y.2.1 else y.2.2)
    else -star (if a = 0 then y.2.1 else y.2.2)
  quartic := 0

/-- The slow interaction `U + J_y` of the moving first integration
(the proof of Theorem 5.29 [`thm:matched-bulk-flow`]), with `J_y` the exactly local compensating quadratic at
the outer scale `s₀`. -/
noncomputable def coefficientRgCompensatedInitialInteraction {p : Fin 2 → ℝ × ℝ}
    (U : JetKernel p) (s₀ : ℝ) (y : PhysicalChartParameter) : JetKernel p :=
  U.add (JetKernel.localize p s₀ (coefficientRgCompensatingJet y))

/-- The initial quadratic data of `U + J_y` are those of `U` plus the jet
of `J_y`: the formula `q_0^phys(y)` of the proof of Theorem 5.29 [`thm:matched-bulk-flow`]. The quartic
coefficient is unchanged. -/
theorem coefficientRgCompensatedInitialInteraction_localReadout {p : Fin 2 → ℝ × ℝ}
    {U : JetKernel p} {κ ρ s₀ : ℝ} (hU : U.FiniteAt κ ρ s₀) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hs₀ : 0 < s₀) (y : PhysicalChartParameter) :
    (coefficientRgCompensatedInitialInteraction U s₀ y).localReadout s₀ =
      (U.localReadout s₀).add (coefficientRgCompensatingJet y) := by
  unfold coefficientRgCompensatedInitialInteraction
  rw [JetKernel.FiniteAt.localReadout_add hU (JetKernel.localize_finiteAt p κ ρ s₀ _) hκ hρ hs₀,
    JetKernel.localReadout_localize p s₀ hs₀.ne']

/-- **Why the matched initial interaction is not the bare moving first-step
interaction.** If `U + J_y = U`, then `y = 0`. -/
theorem coefficientRgCompensatedInitialInteraction_eq_self_iff {p : Fin 2 → ℝ × ℝ}
    {U : JetKernel p} {κ ρ s₀ : ℝ} (hU : U.FiniteAt κ ρ s₀) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hs₀ : 0 < s₀) (y : PhysicalChartParameter)
    (h : coefficientRgCompensatedInitialInteraction U s₀ y = U) : y = 0 := by
  have hr := coefficientRgCompensatedInitialInteraction_localReadout hU hκ hρ hs₀ y
  rw [h] at hr
  have hnu := congrArg (fun l : JetLocalCoefficients => l.nu 0) hr
  have hs0 := congrArg (fun l : JetLocalCoefficients => l.slope 0 0) hr
  have hs1 := congrArg (fun l : JetLocalCoefficients => l.slope 0 1) hr
  simp only [JetLocalCoefficients.add, coefficientRgCompensatingJet, ite_true,
    show (1 : Fin 2) ≠ 0 by decide, ite_false] at hnu hs0 hs1
  have h1 : y.1 = 0 := by linear_combination -hnu
  have h2 : y.2.1 = 0 := by linear_combination -hs0
  have h3 : y.2.2 = 0 := by linear_combination -hs1
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- The tie of a matched-flow output to the moving first integration: its
initial interaction is the compensated slow interaction `U + J_y` at the
matched parameter `y` and outer scale `s₀` (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). Here `U` is
the jet-kernel form of the moving first-step physical interaction of the
coefficient family at that parameter. -/
def CoefficientRgMatchedBulkFlowOutput.InitialFromCompensated
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κ ρ)
    (U : JetKernel D.shell.p) (s₀ : ℝ) (y : PhysicalChartParameter) : Prop :=
  O.initialInteraction = coefficientRgCompensatedInitialInteraction U s₀ y

/-- **The tie of a matched-flow output to the coefficients of the model**
(proof of Theorem 5.29 [`thm:matched-bulk-flow`], with
Lemma 5.27 [`lem:moving-first-integration`]). There are an outer scale `s₀`,
a parameter radius `b⋆`, the actual moving first-step cutoff family `K` of the
weights `w` (its fast covariance is the source moving fast covariance at every
chart parameter, its external multiplier the periodized fixed one; the same
data as `movingFirstIntegrationNode_of_externalInputs`), packing witnesses
`L, T`, norm parameters `a, c, r`, and a chart parameter `y` with
`|y| ≤ b⋆ s₀`, such that the Fermi points of the flow's chart are the moving
centers `p^±(y)`, and for every split certificate of the coefficients of `F`
at `(β, ξ)` and every site enumeration, the moving first-step interaction
`U_{β,y}` has finite anchored norm and the flow's initial interaction is
`U_{β,y} + J_y`. -/
def CoefficientRgMatchedBulkFlowOutput.TiedToMovingFirstStep
    [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κ ρ)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights) : Prop :=
  ∃ (s : {x : ℝ // 0 < x}) (b : ℝ) (hb : 0 < b)
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData w))
    (hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W))
    (hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W))
    (C : FirstStepFamilyConstants) (K : FirstStepFamilyData (DressedSourceParameter s.val b) C)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (a c r : {x : ℝ // 0 < x})
    (y : DressedSourceParameter s.val b),
    K.weights = w ∧
    (∀ y' x, K.covariance.kernel y' x = dressedSourceFastSpatialMatrixElement
      (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y' x) ∧
    (∀ y' k, K.externalMultiplier y' k =
      firstStepFamilyPeriodicExternal w firstParametersProfile.toFun (2 * C.scale) k) ∧
    movingFirstStepFermiPoints (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y = D.shell.p ∧
    ∃ hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω'),
    ∀ (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (sites : ℕ ≃ (ℤ × ℤ)),
      ∃ hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites y) a c ≠ ⊤,
        O.InitialFromCompensated
          (movingFirstStepPhysicalInteraction Q L T K y sites a c r D.shell.p hp hK).toJetKernel
          s.val y.val

/-- **The tie of a matched-flow output to the matched member of the moving
family** (§5.5.1 [`sec:bulk-sources`]; §5.4.3 [`sec:physical-matching`]; §5.4.1 [`sec:infrared-scales`]). This is
`TiedToMovingFirstStep` at the given outer scale `s₀ = s`, parameter radius
`b⋆ = b` and anchored-norm parameters `a, c, r`. The smallness of `s, b` is
intrinsic: the moving family is built from SOME
admissible witness `W` of the Kasteleyn source data of `w` with `s, b` below the
fast scale of `W` (`kasteleynMovingFastFamilyOf`; projection to the predicate
`DressedSourceFastAdmissible` in `CoefficientRgMatchedFlowAdmissible`), never
below a `Classical.choose`-valued scale (spatial exponent, field-degree
weight `c ≥ 1`, Fermi separation radius; `anchoredKernelNorm U a c` weighs a
support `S` by `c^{|S|} e^{a ℓ(S)}`), with the chart of the flow identified with
the moving chart: outer scale `D.shell.dStar = s₀`, dispersion `D_y`, plus
differential `ℓ(y)`, adapted matrix `A_y` and radial profile `χ`. The class constants
`C` of the cutoff family are those of the moving first-step node
(`movingCutoffFirstStepNode_of_externalInputs`, through
`movingFirstIntegration_signedFamily_of_externalInputs` at the field-
degree weight `c`): cutoff scale `C.scale = A₀ s₀` and the strictly negative
fat-node margin `E_C(2e c) √(C.scale) ≤ P_free/32` (in the moving node
`c = 4/ε ≥ 4`; `1 ≤ c` makes the margin hold also at the unit weight of the
actual kernel, which the source-marked summability uses). -/
def CoefficientRgMatchedBulkFlowOutput.TiedToMatchedMemberAt
    [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κ ρ)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
    (s : {x : ℝ // 0 < x}) (b : ℝ) (a c r : {x : ℝ // 0 < x})
    (C : FirstStepFamilyConstants) (K : FirstStepFamilyData (DressedSourceParameter s.val b) C) :
    Prop :=
  ∃ (hb : 0 < b)
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData w))
    (hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W))
    (hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W))
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (y : DressedSourceParameter s.val b),
    1 ≤ c.val ∧
    C.scale = firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith w W) * s.val ∧
    firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c.val) * Real.sqrt C.scale ≤
      freeDimerPressure w / 32 ∧
    K.weights = w ∧
    (∀ y' x, K.covariance.kernel y' x = dressedSourceFastSpatialMatrixElement
      (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y' x) ∧
    (∀ y' k, K.externalMultiplier y' k =
      firstStepFamilyPeriodicExternal w firstParametersProfile.toFun (2 * C.scale) k) ∧
    D.shell.dStar.val = s.val ∧
    movingFirstStepFermiPoints (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y = D.shell.p ∧
    (∀ k, D.shell.D k = physicalDressedDispersion
      (sourceFastSetup (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y) k) ∧
    (∀ q, linearDispersion D.shell 0 q = physicalDispersionLinearPlus
      (sourceFastSetup (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y) q) ∧
    (∀ q, D.A q = physicalDispersionCoordinateMap
      (sourceFastSetup (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y) q) ∧
    (∀ q, D.shell.chi q =
      (sourceFastSetup (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y).chi q) ∧
    ∃ hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω'),
    ∀ (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (sites : ℕ ≃ (ℤ × ℤ)),
      ∃ hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites y) a c ≠ ⊤,
        O.InitialFromCompensated
          (movingFirstStepPhysicalInteraction Q L T K y sites a c r D.shell.p hp hK).toJetKernel
          s.val y.val

/-- **The tie of a matched-flow output to the matched member of the moving
family** (§5.5.1 [`sec:bulk-sources`]; §5.4.3 [`sec:physical-matching`]; §5.4.1 [`sec:infrared-scales`]), for some outer
scale `s₀`, parameter radius `b⋆` and norm parameters `a, c, r`:
`TiedToMatchedMemberAt` with these existential. -/
def CoefficientRgMatchedBulkFlowOutput.TiedToMatchedMember
    [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κ ρ)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights) : Prop :=
  ∃ (s : {x : ℝ // 0 < x}) (b : ℝ) (a c r : {x : ℝ // 0 < x}) (C : FirstStepFamilyConstants)
    (K : FirstStepFamilyData (DressedSourceParameter s.val b) C),
    O.TiedToMatchedMemberAt F β hβ ξ hξ w s b a c r C K

/-- The sampled history solves the forward recursion of its compensated
initial interaction with the real-history condition and the same initial jet.
The shell multipliers, normalization, prescribed history and action classes
are those of this history (Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
def CoefficientRgMatchedBulkFlowOutput.FlowIsCausal
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κ ρ) : Prop :=
  ∃ (t : ℝ) (x : SourceCriticalCoordinates),
    let Dh := criticalHalfCutoff D
    let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
    let H := sourceCriticalHistoryOfCoordinates t x
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let A := sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ))
    SourceCriticalHistoryReal H ∧
    SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D O.initialInteraction) H ∧
    O.initialInteraction.localReadout (infraredScale Dh.shell 0) = A.localCoefficients 0 ∧
    O.flow.history = H ∧
    O.flow.t = t ∧
    O.referenceNormalization = R.Z ∧
    O.normalizedShells = criticalCausalShells Dh full R.z R.Z false ∧
    O.prescribedHistory = criticalOuterHistory A ∧
    ∀ j, O.flow.action.action j =
      coefficientRgSampledIntegratedAction D O.normalizedShells O.prescribedHistory
        O.initialInteraction j

/-- The causal action class reads the sampled untrimmed output in the
outer-chart units. -/
theorem CoefficientRgMatchedBulkFlowOutput.localReadout_eq_of_causal
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κ ρ) (hO : O.FlowIsCausal) (j : ℕ) :
    (O.flow.action.action j).localPart =
      (coefficientRgSampledIntegratedKernel D O.normalizedShells O.prescribedHistory
        O.initialInteraction j).localReadout (infraredScale D.shell j) := by
  obtain ⟨t, x, -, -, -, -, -, -, -, -, hAction⟩ := hO
  rw [hAction j]
  rfl

/-- **The free differential is `ℓ⁰ = ∇μ(p⁰)`** (Theorem 5.29 [`thm:matched-bulk-flow`]): the
real derivative of the free Kasteleyn dispersion `μ` of the output's weights at
the free plus zero `p⁰` is `q ↦ ℓ⁰₁ q₁ + ℓ⁰₂ q₂`. -/
def CoefficientRgMatchedBulkFlowOutput.FreeDifferentialIsGradient
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κ ρ) :
    Prop :=
  ∃ L : (ℝ × ℝ) →L[ℝ] ℂ,
    HasFDerivAt (fun k : ℝ × ℝ =>
        (kasteleynDressedDispersionSource O.dispersionWeights).chart.D.μ
          (physicalPlaneToComplex k)) L O.freeFermiPoint ∧
    ∀ q : ℝ × ℝ, L q = O.freeDifferential 0 * (q.1 : ℂ) + O.freeDifferential 1 * (q.2 : ℂ)

/-- **The four displayed estimates of `thm:matched-bulk-flow` with a constant
`C` fixed before `β`** (Theorem 5.29 [`thm:matched-bulk-flow`]): `|p⁺ − p⁰| + |ℓ − ℓ⁰| ≤ C dβ`,
`|q_j| + |λ_{j+1} − λ_j| + |λ_j − λ_∞| ≤ C dβ 2^{-rj}`, `|λ_∞| ≤ C dβ`,
`|Z_{j+1}/Z_j − 1| ≤ C dβ²`. The decay exponent `r = rDecay` is the source's "some `r`"
(Theorem 5.29 [`thm:matched-bulk-flow`]), a parameter fixed with `C` before `β`. -/
def CoefficientRgMatchedBulkFlowOutput.UniformBounds
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κ ρ)
    (C rDecay : ℝ) : Prop :=
  ‖O.pPlus - O.freeFermiPoint‖ + ‖O.dressedDifferential - O.freeDifferential‖ ≤ C * O.dBeta ∧
  (∀ j, criticalFlowQuadraticCoefficientNorm (O.flow.history.q j) +
      |O.flow.history.lambda (j + 1) - O.flow.history.lambda j| +
      |O.flow.history.lambda j - O.flow.lambdaLimit| ≤
        C * O.dBeta * (((2 : ℝ) ^ (-rDecay)) ^ j)) ∧
  |O.flow.lambdaLimit| ≤ C * O.dBeta ∧
  ∀ j, |O.referenceNormalization (j + 1) / O.referenceNormalization j - 1| ≤ C * O.dBeta ^ 2

/-- The ordered (zero-jet) kernel family of a jet kernel: its values on legs without
derivative labels. For `V = W.toJetKernel` it is `W.kernel` in every degree `n ≥ 2`, the
degrees seen by `conditionalRGInfraredEndpointNorm`. -/
noncomputable def coefficientRgJetKernelOrdered {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) :
    ConditionalRGOrderedKernelFamily :=
  fun n α x => V.value n (fun i => (α i, JetMultiIndex.zero)) x

/-- **The endpoint budget of the flow bounds the endpoint norm of its initial interaction**. It also records `0 < ε < 1` and `0 < κ`.

Why the norm is taken on `U_{β,y} + J_y` and not on `U_{β,y}` alone: this
conjunct is the hypothesis `𝔈(V) ≤ δ` of `thm:critical-flow-fixed-dispersion` at the flow's
ACTUAL initial interaction, and the proof of `thm:matched-bulk-flow` runs that flow with
`V = U_{β,y} + J_y` (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; `InitialFromCompensated`). eq. (5.23) [`eq:moving-input-smallness`] is the input bound `𝔈_y(U_{β,y}) ≤ d_β` from which it is derived: with the fixed
point `|y| ≤ M d_β` (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]) the local quadratic `J_y` adds at most `64 ε^{-2} M d_β`
and the passage from the outer scale `s₀` to the half chart a factor `2`, PROVEN in
`coefficientRgCompensatedInitialInteraction_endpointNorm_halfScale_le` and, at a tied output,
`CoefficientRgMatchedBulkFlowOutput.endpointNorm_halfChart_le_of_compensated`
(`CoefficientRgEndpointCompensation`): `𝔈_{s₀/2}(U + J_y) ≤ (2 + 64 ε^{-2} M) d_β`. The constant
depends only on the fixed `ε, M` and is absorbed in the constant `Cd` of `d_β`, which
`MatchedBulkFlowStatement` chooses existentially. -/
def CoefficientRgMatchedBulkFlowOutput.EndpointBudgetTied
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κ ρ) :
    Prop :=
  ∃ (εd : ConditionalRGDegreeParameter) (κd : {x : ℝ // 0 < x}),
    εd.val = O.epsilon ∧ κd.val = κ ∧
    conditionalRGInfraredEndpointNorm εd (criticalHalfCutoff D).shell.dStar κd
      (coefficientRgJetKernelOrdered O.initialInteraction) ≤ ENNReal.ofReal O.flow.delta

/-- For fixed liquid canonical weights, the zero-source bulk model has a
matched critical flow with the actual initial quadratic data. Its output
contains the paired dressed parameters and the matched dispersion, which is
the linearization of the flow's fixed dispersion at its plus zero, and its
initial interaction is the compensated slow interaction `U_{β,y} + J_y` of the
moving first integration of the coefficients of `F` at `(β, ξ)`, and its chart
is the matched member of the moving family (outer scale `s₀`). The
constants of `d_β`, the common constant `C` of the four estimates, the outer
scale `s₀`, the parameter radius `b⋆`, the tree-norm parameters `κ, ρ`, the
flow's smallness parameter `ε` and the anchored-norm parameters `a, c, r` of the
tie are fixed before `β`; the flow's endpoint
budget is at most `d_β` (eq. (5.23) [`eq:moving-input-smallness`], Lemma 5.27 [`lem:moving-first-integration`]). The admissible family is temperature indexed. Source:
Theorem 5.29 [`thm:matched-bulk-flow`], the proof of Theorem 5.29 [`thm:matched-bulk-flow`]. -/
def MatchedBulkFlowStatement [LinearOrder FieldOccurrence] : Prop :=
  ∀ (w : LiquidHoneycombWeights) (F : TemperatureIndexedFamily (ℝ × ℝ)),
    ∃ Cd cd C rDecay : ℝ, 0 < Cd ∧ 0 < cd ∧ 0 < C ∧ 0 < rDecay ∧
    ∃ (s₀ : {x : ℝ // 0 < x}) (bStar κ ρ ε : ℝ) (a c r : {x : ℝ // 0 < x}),
    ∃ (Cf : FirstStepFamilyConstants) (Kf : FirstStepFamilyData (DressedSourceParameter s₀.val bStar) Cf),
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : ℝ × ℝ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
        ∃ D : AdaptedInfraredCutoffData,
        ∃ O : CoefficientRgMatchedBulkFlowOutput D κ ρ,
          O.beta = β ∧ O.dispersionWeights = w ∧
            O.movingConstant = Cd ∧ O.movingExponent = cd ∧
            O.epsilon = ε ∧ O.flow.delta ≤ O.dBeta ∧ O.EndpointBudgetTied ∧
            O.UniformBounds C rDecay ∧
            O.FreeDifferentialIsGradient ∧
            O.FlowIsCausal ∧
            O.flow.dispersion = O.dispersion ∧
            O.actualInitialQuadratic = O.criticalInitialQuadratic ∧
            O.ShellMatched ∧
            O.TiedToMatchedMemberAt (F.slice β) β hβ ξ hξ w s₀ bStar a c r Cf Kf

/-- **The constants that `thm:matched-bulk-flow` fixes before `β`** (Lemma 5.27 [`lem:moving-first-integration`] "at fixed
sufficiently small `s₀, ε, b⋆`", Theorem 5.29 [`thm:matched-bulk-flow`] "at the fixed cutoff"): the constants `Cd, cd` of `d_β`, the common constant `C` of the four displayed estimates,
the outer scale `s₀`, the parameter radius `b⋆`, the tree-norm parameters `κ, ρ`, the flow's
smallness parameter `ε` and the anchored-norm parameters `a, c, r`. These are scalars only: the
moving first-step family of the tie (`Cf`, `Kf`, whose weights are pinned to the flow's weights
and whose scale is pinned to `A₀(w) s₀`) is NOT a parameter; it is existential inside the tie of
`IsMatchedFlowMember`, per `(β, ξ, w)`. -/
structure CoefficientRgMatchedFlowParameters where
  Cd : ℝ
  cd : ℝ
  C : ℝ
  Cd_pos : 0 < Cd
  cd_pos : 0 < cd
  C_pos : 0 < C
  /-- The decay exponent `r` of the displayed estimate `≤ C d_β 2^{-rj}`. -/
  rDecay : ℝ
  rDecay_pos : 0 < rDecay
  s₀ : {x : ℝ // 0 < x}
  bStar : ℝ
  κ : ℝ
  ρ : ℝ
  ε : ℝ
  a : {x : ℝ // 0 < x}
  c : {x : ℝ // 0 < x}
  r : {x : ℝ // 0 < x}

/-- **A member of the matched class at the fixed constants `MP`**: the conjuncts of
`MatchedBulkFlowStatement` (Theorem 5.29 [`thm:matched-bulk-flow`]) for the output `O` at `(β, ξ)` and weights `w`,
with every constant fixed by `MP` — `d_β` with the constants `MP.Cd, MP.cd`, the smallness
parameter `MP.ε`, the endpoint budget `𝔈(U) ≤ δ ≤ d_β` (eq. (5.23) [`eq:moving-input-smallness`], Lemma 5.27 [`lem:moving-first-integration`]),
the four displayed estimates with the constant `MP.C` (`UniformBounds`, Theorem 5.29 [`thm:matched-bulk-flow`]), the causal
flow with its actual initial quadratic data, the shell matching, and the tie to the matched member
of the moving family of the weights `w` with outer scale `MP.s₀`. The moving family
`(Cf, Kf)` is existential inside the tie: it is the family OF THE WEIGHTS `w`
(the proof of Proposition 5.40 [`prop:fixed-zero-tuning`], the proofs of `lem:moving-first-integration` and `lem:critical-data-moving-dispersion` "apply jointly to these weights and `y`"), so
it varies with `w`, hence with `β` when the weights do. -/
def CoefficientRgMatchedBulkFlowOutput.IsMatchedFlowMember [LinearOrder FieldOccurrence]
    (MP : CoefficientRgMatchedFlowParameters) {D : AdaptedInfraredCutoffData}
    (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ)
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ)
    (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights) : Prop :=
  O.beta = β ∧ O.dispersionWeights = w ∧
    O.movingConstant = MP.Cd ∧ O.movingExponent = MP.cd ∧
    O.epsilon = MP.ε ∧ O.flow.delta ≤ O.dBeta ∧ O.EndpointBudgetTied ∧
    O.UniformBounds MP.C MP.rDecay ∧
    O.FreeDifferentialIsGradient ∧
    O.FlowIsCausal ∧
    O.flow.dispersion = O.dispersion ∧
    O.actualInitialQuadratic = O.criticalInitialQuadratic ∧
    O.ShellMatched ∧
    ∃ (Cf : FirstStepFamilyConstants)
      (Kf : FirstStepFamilyData (DressedSourceParameter MP.s₀.val MP.bStar) Cf),
      O.TiedToMatchedMemberAt F β hβ ξ hξ w MP.s₀ MP.bStar MP.a MP.c MP.r Cf Kf

/-- **The conclusion of `MatchedBulkFlowStatement` as a fixed constant record**: for every
weights `w` and family `F` there are constants `MP` and `β₀` such that every `β ≥ β₀` and every
`ξ` carry a matched flow member at `MP` (the literal statement's family `Kf`, fixed before `β` at
the fixed weights `w`, is a witness of the tie). The provider of `MP` for weights that move with
`β` is the uniform node `MatchedBulkFlowUniformStatement` (`CoefficientRgMatchedFlowUniform`). -/
theorem MatchedBulkFlowStatement.exists_parameters [LinearOrder FieldOccurrence]
    (h : MatchedBulkFlowStatement) (w : LiquidHoneycombWeights)
    (F : TemperatureIndexedFamily (ℝ × ℝ)) :
    ∃ MP : CoefficientRgMatchedFlowParameters, ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : ℝ × ℝ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
        ∃ D : AdaptedInfraredCutoffData, ∃ O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ,
          O.IsMatchedFlowMember MP (F.slice β) β hβ ξ hξ w := by
  obtain ⟨Cd, cd, C, rD, hCd, hcd, hC, hrD, s₀, bStar, κ, ρ, ε, a, c, r, Cf, Kf, β₀, hβ₀, hβ⟩ :=
    h w F
  refine ⟨⟨Cd, cd, C, hCd, hcd, hC, rD, hrD, s₀, bStar, κ, ρ, ε, a, c, r⟩, β₀, hβ₀, ?_⟩
  intro β hβ₀β hβr ξ hξ
  obtain ⟨D, O, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    hβ β hβ₀β hβr ξ hξ
  exact ⟨D, O, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, Cf, Kf, h14⟩

/-- `A_D` of `thm:coefficient-rg` (ii) (Theorem 5.1 [`thm:coefficient-rg`]): `dispersion` is the
matched linear dispersion of a matched bulk flow at temperature `β` and at
the canonical liquid weights `w` of the law (Theorem 5.29 [`thm:matched-bulk-flow`]), whose fixed dispersion has exactly the zeros `±p(ρ)` of the
density (Proposition 5.40 [`prop:fixed-zero-tuning`]), with `A_D` the
realification of its differential at the plus zero (§5.7.2 [`sec:height-covariance`]). The
matched flow is the flow of the model's OWN coefficients: its initial
interaction is the compensated slow interaction `U_{β,y} + J_y` of the moving
first integration of the coefficients of the admissible family `F` at
`(β, (θ₁, θ₂))`,
and the outer scale of its chart is the moving chart's `s₀`.
The exterior order of the field occurrences is a representation choice of the
signed kernels and is chosen with the flow. The matched dispersion need not
be unique (§5.4.3 [`sec:physical-matching`]); this predicate holds for each of them. The flow is a member
of the matched class at the parameters `MP` fixed before `β`, the source's class of
matched dispersions (Lemma 5.27 [`lem:moving-first-integration`]; Theorem 5.29 [`thm:matched-bulk-flow`]). -/
def CoefficientRgMatchedDispersionAt (F : RGAdmissible (ℝ × ℝ)) (β : ℝ)
    (hβ : β ∈ F.betaRange) (θ₁ θ₂ : ℝ) (hθ : (θ₁, θ₂) ∈ F.parameterRange)
    (MP : CoefficientRgMatchedFlowParameters)
    (w : LiquidHoneycombWeights) (dispersion : CoefficientRgMatchedLinearDispersion) : Prop :=
  ∃ D : AdaptedInfraredCutoffData,
  ∃ O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ,
    O.dispersion = dispersion ∧
    (∀ k : ℝ × ℝ, D.shell.D k = 0 ↔
      (momentumTorusDistance k (coefficientRgFixedZeroMomentum θ₁ θ₂) = 0 ∨
        momentumTorusDistance k (-coefficientRgFixedZeroMomentum θ₁ θ₂) = 0)) ∧
    ∃ _ : LinearOrder FieldOccurrence, O.IsMatchedFlowMember MP F β hβ (θ₁, θ₂) hθ w

end TiltedIsing.Impl.RG

/-!
## `coefficientRgCompensatedInitialInteraction_localReadout`

```lean
theorem coefficientRgCompensatedInitialInteraction_localReadout {p : Fin 2 → ℝ × ℝ}
    {U : JetKernel p} {κ ρ s₀ : ℝ} (hU : U.FiniteAt κ ρ s₀) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hs₀ : 0 < s₀) (y : PhysicalChartParameter) :
    (coefficientRgCompensatedInitialInteraction U s₀ y).localReadout s₀ =
      (U.localReadout s₀).add (coefficientRgCompensatingJet y)
```

* Source: proof of Theorem 5.29 [`thm:matched-bulk-flow`] (`U_{β,y} + J_y`
  and `q_0^phys(y)`); `J_y`: eq. (5.24) [`eq:physical-compensating-term`], Lemma 5.27 [`lem:moving-first-integration`],
  with the plus/minus jets of eq. (5.21) [`eq:physical-dispersion`] (`physicalDispersionJetPlus/Minus`).
* Scope: the identity is at the level of the local readout (constant and
  linear jets in scale-`s₀` units). That `JetKernel.localize p s₀
  (coefficientRgCompensatingJet y)` is the full position-space form of
  `Σ ψ_b J_y(-i∇) ψ_w` is the convention of `JetKernel.localize`
  (its readout is exactly the coefficients, `JetKernel.localReadout_localize`);
  a full-symbol identification is not proved here.

## `coefficientRgCompensatedInitialInteraction_eq_self_iff`

```lean
theorem coefficientRgCompensatedInitialInteraction_eq_self_iff {p : Fin 2 → ℝ × ℝ}
    {U : JetKernel p} {κ ρ s₀ : ℝ} (hU : U.FiniteAt κ ρ s₀) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hs₀ : 0 < s₀) (y : PhysicalChartParameter)
    (h : coefficientRgCompensatedInitialInteraction U s₀ y = U) : y = 0
```

* Why the naive tie `O.initialInteraction = (movingFirstStepPhysicalInteraction …).toJetKernel`
  is false: the matched flow's initial data are `q_0^phys(y)`, which contain
  the compensating jet `y`; the matching equation `Φ(y) = y`
  (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]) has its fixed point at
  `y = (ν*_{0,+}(y) − s₀⁻¹σ_y(p(y)), v*_{0,+}(y) − ∇σ_y(p(y)))`, which is
  nonzero unless the tuned critical data coincide with the bare slow jets.
  Equality with `U` alone forces `y = 0` by this theorem.
-/

/-!
## `MatchedBulkFlowStatement` (moved here from `CoefficientRgStatementsFlowOutputs`)

```lean
def MatchedBulkFlowStatement [LinearOrder FieldOccurrence]: Prop :=
 ∀ (w: LiquidHoneycombWeights) (F: TemperatureIndexedFamily (ℝ × ℝ)),
 ∃ Cd cd C rDecay: ℝ, 0 < Cd ∧ 0 < cd ∧ 0 < C ∧ 0 < rDecay ∧
 ∃ (s₀ : {x: ℝ // 0 < x}) (bStar κ ρ ε : ℝ) (a c r: {x: ℝ // 0 < x}),
 ∃ (Cf: FirstStepFamilyConstants) (Kf: FirstStepFamilyData (DressedSourceParameter s₀.val bStar) Cf),
 ∃ β₀ : ℝ, 0 < β₀ ∧
 ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
 ∀ ξ : ℝ × ℝ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
 ∃ D: AdaptedInfraredCutoffData,
 ∃ O: CoefficientRgMatchedBulkFlowOutput D κ ρ,
 O.beta = β ∧ O.dispersionWeights = w ∧
 O.movingConstant = Cd ∧ O.movingExponent = cd ∧
 O.epsilon = ε ∧ O.flow.delta ≤ O.dBeta ∧ O.EndpointBudgetTied ∧
 O.UniformBounds C rDecay ∧
 O.FreeDifferentialIsGradient ∧
 O.FlowIsCausal ∧
 O.flow.dispersion = O.dispersion ∧
 O.actualInitialQuadratic = O.criticalInitialQuadratic ∧
 O.ShellMatched ∧
 O.TiedToMatchedMemberAt (F.slice β) β hβ ξ hξ w s₀ bStar a c r Cf Kf
```

* Conventions of the tie:
 - the anchored-norm parameters `a, c, r` of the tie (spatial exponent,
 field-degree weight `c ≥ 1`, Fermi separation radius) are now arguments of
 `TiedToMatchedMemberAt` and are chosen BEFORE `β₀`, with `s₀, b⋆, κ, ρ`; so
 is the flow's smallness parameter `ε` (`O.epsilon = ε`; Lemma 5.27 [`lem:moving-first-integration`] "fixed
 sufficiently small `s₀, ε, b⋆`"). In the moving node all of these precede
 `∀ᶠ β` (`movingFirstIntegrationNode_of_externalInputs`: `a, κ, L, T` before the
 filter, `c = 4/ε`, `r` from `movingFirstStepFermiPoints_separated`).
 - the endpoint budget `δ` of the flow is at most `d_β = Cd e^{-cd β^{2/5}}`
 (`O.flow.delta ≤ O.dBeta`), whose constants precede `β`
 (eq. (5.23) [`eq:moving-input-smallness`], Lemma 5.27 [`lem:moving-first-integration`]: `𝔈_y(U_{β,y}) ≤ d_β`).
 - the C pin: `TiedToMatchedMemberAt` states
 `C.scale = A₀ s₀` (`firstStepFamilyMovingSupportConstant`; the scale
 `2·C.scale` of the periodized external multiplier) and the
 fat-node margin `E_C(2e c)√(C.scale) ≤ P_free/32` at the tie's field-degree
 weight `c` (with `1 ≤ c`; in the node `c = 4/ε`): the two facts that `movingCutoffFirstStepNode_of_externalInputs`
 and `movingFirstIntegration_signedFamily_of_externalInputs` record about
 their constants (via `kasteleynMovingFastFamily_fullClass_margin`). Both sit
 in the conclusion: STRENGTHENING, no premise added. Satisfiable: for every
 `c > 0` the margin theorem supplies such `C` for all `s₀ ≤ ε(c)`.
 - the class constants `Cf` and the cutoff family `Kf` of the moving first step
 are arguments of `TiedToMatchedMemberAt` and are chosen BEFORE `β₀` (the
 moving node chooses `C, K` from `s₀, b⋆` alone, before `∀ᶠ β`; Lemma 5.27 [`lem:moving-first-integration`]
 "at fixed sufficiently small `s₀, ε, b⋆`, the first integration using
 `g_{f,y}`"): every threshold derived from the family (e.g. The source-marked
 summability, `movingFirstStepSourceDoubleSummable_of_smallScale_and_externalInputs`)
 is then uniform in `β`.
 - the free carrier fields of the flow (`flowRules`, `trajectory`,
 `trajectory_history`, `trajectory_initialQuartic_eq`, `uniqueTrajectory`,
 `localReadout_eq`, `betaIncrement_eq`) are REMOVED from
 `CoefficientRgCriticalFlowOutput`, as in the 
 `CriticalFlowFixedDispersionStatement`, which carries none of them;
 `flow.action` is TIED in `FlowIsCausal` to the classes
 `coefficientRgSampledIntegratedAction D g (criticalOuterHistory A) V₀ j` of the causal
 recursion. Uniqueness of the critical solution in its ball is not restated
 (Theorem 5.29 [`thm:matched-bulk-flow`] asserts existence only, Theorem 5.29 [`thm:matched-bulk-flow`]).
* The last conjunct is
 `TiedToMatchedMember`, i.e. The tie below with the added clause
 `D.shell.dStar.val = s.val` (the flow chart's outer scale is the moving chart's
 `s₀`: `χ_y(q) = χ(A_y q/s₀)`, §5.4.3 [`sec:physical-matching`]; `s_j = 2^{-j}s₀`, §5.4.1 [`sec:infrared-scales`]). The clause
 sits in the CONCLUSION (`∃ D O, … ∧ tie`), so the statement is STRENGTHENED
 toward the source; no premise is added. Every earlier consumer of the old
 conjunct recovers it by `TiedToMatchedMember.tiedToMovingFirstStep`
 (`CoefficientRgMatchedMemberTie`).

with the earlier tie predicate (`TiedToMatchedMember` is it plus the scale clause
before the Fermi clause), verbatim:

```lean
def CoefficientRgMatchedBulkFlowOutput.TiedToMovingFirstStep
 [LinearOrder FieldOccurrence]
 {D: AdaptedInfraredCutoffData} {κ ρ : ℝ} (O: CoefficientRgMatchedBulkFlowOutput D κ ρ)
 {Ξ : Type} [TopologicalSpace Ξ] (F: RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange)
 (ξ : Ξ) (hξ : ξ ∈ F.parameterRange) (w: LiquidHoneycombWeights): Prop :=
 ∃ (s: {x: ℝ // 0 < x}) (b: ℝ) (hb: 0 < b)
 (W: DressedSourceWitness (kasteleynDressedDispersionSourceData w))
 (hs: s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W))
 (hbsmall: b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W))
 (C: FirstStepFamilyConstants) (K: FirstStepFamilyData (DressedSourceParameter s.val b) C)
 (L: ℕ+) (T: Dimers.PlaneHoneycombMatching) (a c r: {x: ℝ // 0 < x})
 (y: DressedSourceParameter s.val b),
 K.weights = w ∧
 (∀ y' x, K.covariance.kernel y' x = dressedSourceFastSpatialMatrixElement
 (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y' x) ∧
 (∀ y' k, K.externalMultiplier y' k =
 firstStepFamilyPeriodicExternal w firstParametersProfile.toFun (2 * C.scale) k) ∧
 movingFirstStepFermiPoints (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y = D.shell.p ∧
 ∃ hp: ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω'),
 ∀ (Q: RGCoefficientSplitCertificate F β hβ ξ hξ) (sites: ℕ ≃ (ℤ × ℤ)),
 ∃ hK: anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites y) a c ≠ ⊤,
 O.InitialFromCompensated
 (movingFirstStepPhysicalInteraction Q L T K y sites a c r D.shell.p hp hK).toJetKernel
 s.val y.val
```

* Fixed canonical liquid weights `w` and the admissible family `F` (temperature
 indexed), before the temperature threshold `β₀`; the beta range of
 the slice at `β`.
* (D1) the constants `Cd, cd` of `d_β = Cd e^{-cd β^{2/5}}` (Lemma 5.27 [`lem:moving-first-integration`]) and the
 common constant `C` of the four displayed estimates PRECEDE `β`
 (`O.movingConstant = Cd`, `O.movingExponent = cd`, `O.UniformBounds C`); with
 `O.beta = β` the field `O.dBeta` is `Cd e^{-cd β^{2/5}}`. (D2)
 `O.FreeDifferentialIsGradient`: `ℓ⁰` is the real derivative of the free
 Kasteleyn dispersion of `w` at `p⁰` (Theorem 5.29 [`thm:matched-bulk-flow`]). (D3) `O.FlowIsCausal`: the flow
 history is a real solution of the forward recursion of the causal beta
 function `sourceSampledCausalCriticalBeta` of `O.initialInteraction` with the half-chart readout
 (first shell from `adaptedInfraredCutoff D 0`, §5.4.1 [`sec:infrared-scales`]), and the output's
 normalization `Z`, normalized shells and prescribed history are those of that
 recursion (`criticalCanonicalNormalizationJet`, `criticalCausalShells`,
 `sourceCriticalPrescribedHistory`), as in the 
 `CriticalFlowFixedDispersionStatement`. This, with the tie, does not by itself express the matching (`w9o_beta_ignores_local`: the causal
 beta function sees only the Taylor remainder of the initial interaction). `FlowIsCausal` also states `O.initialInteraction.localReadout (infraredScale Dh.shell 0) =
 (sourceCriticalPrescribedHistory H ζ).localCoefficients 0`, i.e. The local
 quadratic and quartic data of `U_{β,y} + J_y` at the first half-chart scale ARE
 the initial datum `(q_0, t)` of the critical history: `q_0^phys(y) = q_0^*(y)`
 and `t = t_y`, the matching `Φ(y) = y` (Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]); by
 `coefficientRgCompensatedInitialInteraction_localReadout` the left-hand side is
 the readout of `U` plus the jet of `J_y`. The prescribed history of
 the output is `criticalOuterHistory` of the half-chart one, so the field
 `sourceFreeTreeExpansion`, stated at the outer chart `D`, is the representation
 of the half-chart recursion (`criticalCausalIntegratedKernel_eq_outer`). NOT
 tied: `flowRules`, `trajectory`, `uniqueTrajectory` and the action classes
 `flow.action` remain carrier fields (the history they describe is tied; the
 uniqueness of the critical trajectory in the ball is not restated here). (D4)
 `TiedToMatchedMember` pins `D.shell.D = D_y`, `linearDispersion D.shell 0 = L_{y,+}`
 (`ℓ(y)`) and `D.A = A_y` (§5.4.3 [`sec:physical-matching`]; theorem `TiedToMatchedMember.chart`), so
 `ShellMatched` makes `dispersion.ell = ℓ(y)` and `dispersion.AD` its
 realification: `thm:coefficient-rg` (ii) now identifies `A_D` (Theorem 5.1 [`thm:coefficient-rg`]).
 (D5) the redundant conjuncts are kept (harmless).
* NEW: `∀ ξ ∈ (F.slice β).parameterRange` after `β` — the model whose zero-source
 bulk interaction is matched is the one with the coefficients of `F.slice β` at
 `(β, ξ)` and weights `w`. The threshold is uniform in `ξ`, as in the moving node `movingFirstIntegrationNode_of_externalInputs` (`∀ᶠ β, ∀ ξ hξ Q`),
 whose constants come from the admissibility constants.
* NEW conjunct `O.TiedToMovingFirstStep (F.slice β) β hβ ξ hξ w`: the source's
 "the moving first integration gives the slow interaction `U_{β,y} + J_y`"
 (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]) at the matched parameter `y` (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]).
 - the family parameter of `FirstStepFamilyData` is the chart parameter:
 `ι = DressedSourceParameter s₀ b⋆ = {y: PhysicalChartParameter // |y| ≤ b⋆ s₀}`
 (Lemma 5.27 [`lem:moving-first-integration`]);
 - the family is pinned to the actual moving fast family (fast covariance and
 external multiplier), exactly as in the moving node; it is not a free field;
 - the Fermi points of the flow's chart are the moving centers `p^±(y)`;
 - `∀ Q` (split certificates) is harmless: their data fields are fixed by
 `planar_*_part_definition`, `torus_*_part_definition`;
 - `∃ hK` asserts finiteness of the anchored norm, so the tie is not vacuous.
* Why `U + J_y` and not `U`: `coefficientRgCompensatedInitialInteraction_eq_self_iff`.
* Pinned: `D.shell.dStar = s₀`, the outer scale of
 the flow chart is the moving chart's (the critical flow integrates in
 `criticalHalfCutoff` of the outer chart, §5.4.1 [`sec:infrared-scales`]; see
 `CoefficientRgEndpointScaleShift`).
* `CoefficientRgMatchedDispersionAt` (consumed by `CoefficientRgStatement`) now
 carries the same tie; see its statement below.
* The outer scale `s₀`, the parameter
 radius `b⋆` and the tree-norm parameters `κ, ρ` are chosen BEFORE `β₀`
 (Lemma 5.27 [`lem:moving-first-integration`]: "At fixed sufficiently small `s₀, ε, b⋆`"; Theorem 5.29 [`thm:matched-bulk-flow`] "at the fixed cutoff"); the last conjunct
 is `TiedToMatchedMemberAt … s₀ bStar` (the tie at that `s₀, b⋆`), which also
 pins the radial profile `D.shell.chi = χ` of the moving chart
 (§5.4.3 [`sec:physical-matching`]; satisfiable: `honeycombShellCutoff_antitone`). Also `a, c, r` and `ε` come before `β`, and `δ ≤ d_β` (see above). Still after `β`
 (inside the tie): the packing witnesses `L, T` (the kernels do not depend on them,
 `movingFirstStepSignedKernel_packing_independent`), and the matched parameter
 `y = y_β` (which depends on `β` in the source).
-/

/-!
## `CoefficientRgMatchedDispersionAt` (moved here; TIED to `F`)

```lean
def CoefficientRgMatchedDispersionAt (F: RGAdmissible (ℝ × ℝ)) (β : ℝ)
 (hβ : β ∈ F.betaRange) (θ₁ θ₂ : ℝ) (hθ : (θ₁, θ₂) ∈ F.parameterRange)
 (w: LiquidHoneycombWeights) (dispersion: CoefficientRgMatchedLinearDispersion): Prop :=
 ∃ (D: AdaptedInfraredCutoffData) (κ ρ : ℝ),
 ∃ O: CoefficientRgMatchedBulkFlowOutput D κ ρ,
 O.beta = β ∧ O.dispersionWeights = w ∧ O.dispersion = dispersion ∧
 O.flow.dispersion = O.dispersion ∧
 O.actualInitialQuadratic = O.criticalInitialQuadratic ∧
 O.FreeDifferentialIsGradient ∧
 O.FlowIsCausal ∧
 O.ShellMatched ∧
 (∀ k: ℝ × ℝ, D.shell.D k = 0 ↔
 (momentumTorusDistance k (coefficientRgFixedZeroMomentum θ₁ θ₂) = 0 ∨
 momentumTorusDistance k (-coefficientRgFixedZeroMomentum θ₁ θ₂) = 0)) ∧
 ∃ _ : LinearOrder FieldOccurrence, O.TiedToMatchedMember F β hβ (θ₁, θ₂) hθ w
```

* The tie is
 `TiedToMatchedMember` (the earlier `TiedToMovingFirstStep` plus
 `D.shell.dStar.val = s.val`, §5.4.3 [`sec:physical-matching`]; §5.4.1 [`sec:infrared-scales`]) — a strengthening of the
 conclusion toward the source, no added premise.
* The tie pins the chart to the
 matched member (`D.shell.D = D_y`, plus differential `ℓ(y)`, `D.A = A_y`), so
 with `ShellMatched` the `dispersion` (hence `A_D`) IS the matched linear
 dispersion `L_{y,+}` (Theorem 5.1 [`thm:coefficient-rg`]); `O.FreeDifferentialIsGradient` and
 `O.FlowIsCausal` are included as in `MatchedBulkFlowStatement`. The per-`β`
 predicate does not carry the four uniform estimates (they are uniform
 statements over `β`, in `MatchedBulkFlowStatement`).

* Source: `thm:coefficient-rg` (ii), Theorem 5.1 [`thm:coefficient-rg`] ("`A_D` be the invertible real
  matrix of its differential at `p^+` in diagonal coordinates"); §5.7.2 [`sec:height-covariance`] (`ℓ` is the complex
 gradient of the matched dispersion at its plus zero,
 `A_D p = (Re L₊(p), Im L₊(p))`); Proposition 5.40 [`prop:fixed-zero-tuning`]
 (`D^{-1}(0) = {p(ρ), -p(ρ)}`); Theorem 5.29 [`thm:matched-bulk-flow`] and its
 proof (the matched flow is the flow of the slow interaction
 `U_{β,y} + J_y` of the model); remark §5.4.3 [`sec:physical-matching`] (non-uniqueness).
* Binders: `F` (the admissible family at temperature `β`; in
 `CoefficientRgStatement` it is the slice `F.slice β` of the
 temperature-indexed family), `β, hβ`, `θ₁, θ₂` with
 `hθ : (θ₁, θ₂) ∈ F.parameterRange` (the density `ρ = (θ₁,θ₂,1)/(1+θ₁+θ₂)` and
 the coefficient parameter `ξ = (θ₁, θ₂)`), `w` (the canonical weights of the law
 of conclusion (i)), `dispersion` (`A_D = dispersion.AD`).
* The last conjunct ties the output to the coefficients of `F`:
 `O.TiedToMovingFirstStep F β hβ (θ₁, θ₂) hθ w` (verbatim above, statement of `MatchedBulkFlowStatement`): the initial interaction of the flow is
 `U_{β,y} + J_y` for the moving first-step interaction `U_{β,y}` of every split
 certificate of the coefficients of `F` at `(β, (θ₁, θ₂))`, with the actual
 moving fast family of the weights `w`. Before this change every matched flow
 at `(β, w)` qualified, whatever its initial interaction, so `A_D` was not
 linked to the model's coefficients.
* `∃ _ : LinearOrder FieldOccurrence`: the signed first-step kernels are
 coefficients in an exterior basis ordered by an ambient order of the field
 occurrences (`initialEndpoint_supportSign`, `initialEndpoint_fermiKernel`);
 the source's objects are Grassmann elements and have no order. The order is
 chosen together with `O` (which is itself existential), so it gives no
 freedom beyond the choice of the flow. The ordered (jet) kernel is expected
 to be independent of that order (the two support signs compose to the
 site-order sign); that independence is NOT proved, so the `∃` is not claimed
 equivalent to `∀`. `CoefficientRgStatement` keeps its signature (no instance
 argument).
-/

/-!
## The endpoint-budget conjunct

* `MatchedBulkFlowStatement` has the conclusion conjunct `O.EndpointBudgetTied`:
 `∃ (εd: ConditionalRGDegreeParameter) (κd: {x // 0 < x}), εd.val = O.epsilon ∧ κd.val = κ ∧
 conditionalRGInfraredEndpointNorm εd (criticalHalfCutoff D).shell.dStar κd
 (coefficientRgJetKernelOrdered O.initialInteraction) ≤ ENNReal.ofReal O.flow.delta`.
 Before, `delta` was bounded by `d_β` but not related to the initial interaction, so the flow's
 decay bounds (`a = δ + s|t| + t²`) did not express `𝔈(V₀) ≤ δ ≤ d_β`
 (eq. (5.23) [`eq:moving-input-smallness`], Lemma 5.27 [`lem:moving-first-integration`]; the hypothesis `𝔈(W) ≤ δ` of the 
 `CriticalFlowFixedDispersionStatement`). The norm is taken at the half chart's `d⋆`, where
 the causal recursion runs (`FlowIsCausal`), with the flow's `ε` and the tree parameter `κ`,
 as in the statement; this also records `0 < ε < 1` and `0 < κ` (part of U3).
* Conclusion conjunct: strengthening, no premise. `CoefficientRgMatchedDispersionAt` is NOT
 changed (it is a premise elsewhere).
* N1: the zero clause of `CoefficientRgMatchedDispersionAt` reads `coefficientRgFixedZeroMomentum`,
 whose definition is now in the orientation convention (`(π(1−ρ₀), −π(1−ρ₁))`, ;
 `CoefficientRgStatementsFlowOutputs`).
-/
