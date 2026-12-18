-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsCentralSector
public import TiltedIsing.Impl.Reference.GMT17NativeShellProfile

/-! # Coefficient-RG tuning and central-sector statements, (C.3) version -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Transfer
open MeasureTheory
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable

noncomputable section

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
def CoefficientRgMatchedBulkFlowOutput.TiedToMatchedMemberAtC3
    [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κ ρ)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
    (s : {x : ℝ // 0 < x}) (b : ℝ) (a c r : {x : ℝ // 0 < x})
    (C : FirstStepFamilyConstants) (K : FirstStepFamilyData (DressedSourceParameter s.val b) C) :
    Prop :=
  ∃ (hb : 0 < b)
    (S : DressedSourceWitnessedData)
    (hs : s.val ≤ dressedSourceFastScale S)
    (hbsmall : b ≤ dressedSourceFastScale S)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (y : DressedSourceParameter s.val b),
    let G : DressedDispersionSourceFastFamily := ⟨S, s, b, hb, hs, hbsmall⟩
    S.chart.D = kasteleynBareDispersion w ∧ S.chart.p = kasteleynFamilyPoint w ∧
    S.chart.chi = TiltedIsing.Impl.Reference.GMT17NativeShell.unitProfile ∧
    1 ≤ c.val ∧
    C.scale = firstStepFamilyMovingSupportConstant S * s.val ∧
    firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c.val) * Real.sqrt C.scale ≤
      freeDimerPressure w / 32 ∧
    K.weights = w ∧
    (∀ y' x, K.covariance.kernel y' x = dressedSourceFastSpatialMatrixElement
      G y' x) ∧
    (∀ y' k, K.externalMultiplier y' k =
      firstStepFamilyPeriodicExternal w firstParametersProfile.toFun (2 * C.scale) k) ∧
    D.shell.dStar.val = s.val ∧
    movingFirstStepFermiPoints G y = D.shell.p ∧
    (∀ k, D.shell.D k = physicalDressedDispersion
      (sourceFastSetup G y) k) ∧
    (∀ q, linearDispersion D.shell 0 q = physicalDispersionLinearPlus
      (sourceFastSetup G y) q) ∧
    (∀ q, D.A q = physicalDispersionCoordinateMap
      (sourceFastSetup G y) q) ∧
    (∀ q, D.shell.chi q =
      (sourceFastSetup G y).chi q) ∧
    ∃ hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω'),
    ∀ (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (sites : ℕ ≃ (ℤ × ℤ)),
      ∃ hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites y) a c ≠ ⊤,
        O.InitialFromCompensated
          (movingFirstStepPhysicalInteraction Q L T K y sites a c r D.shell.p hp hK).toJetKernel
          s.val y.val

/-- **A member of the matched class at the fixed constants `MP`**: the conjuncts of
`MatchedBulkFlowStatement` (Theorem 5.29 [`thm:matched-bulk-flow`]) for the output `O` at `(β, ξ)` and weights `w`,
with every constant fixed by `MP` — `d_β` with the constants `MP.Cd, MP.cd`, the smallness
parameter `MP.ε`, the endpoint budget `𝔈(U) ≤ δ ≤ d_β` (eq. (5.23) [`eq:moving-input-smallness`], Lemma 5.27 [`lem:moving-first-integration`]),
the four displayed estimates with the constant `MP.C` (`UniformBounds`, Theorem 5.29 [`thm:matched-bulk-flow`]), the causal
flow with its actual initial quadratic data, the shell matching, and the tie to the matched member
of the moving family of the weights `w` with outer scale `MP.s₀`. The moving family
`(Cf, Kf)` is existential inside the tie: it is the family OF THE WEIGHTS `w`
(the proof of Proposition 5.40 [`prop:fixed-zero-tuning`], the proofs of `lem:moving-first-integration,lem:critical-data-moving-dispersion` "apply jointly to these weights and `y`"), so
it varies with `w`, hence with `β` when the weights do. -/
def CoefficientRgMatchedBulkFlowOutput.IsMatchedFlowMemberC3 [LinearOrder FieldOccurrence]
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
      O.TiedToMatchedMemberAtC3 F β hβ ξ hξ w MP.s₀ MP.bStar MP.a MP.c MP.r Cf Kf

/-- **A physically matched dispersion in the matched class `MP`** (Proposition 5.40 [`prop:fixed-zero-tuning`]: a
physically matched dispersion `D` from Theorem 5.29 [`thm:matched-bulk-flow`], with `s₀` fixed sufficiently
small as in Lemma 5.27 [`lem:moving-first-integration`]): the dressed dispersion of `P` is the
dispersion of the chart of a member at the constants `MP` (fixed before `β`: the constants of
`d_β`, `ε`, the estimate constant `C`, `s₀`, `b⋆`, `κ`, `ρ`, `a`, `c`, `r`) of the matched bulk
flow of the coefficients of `F` at `(β, ξ)` with weights `w`: the causal flow with its actual
initial quadratic data, `UniformBounds MP.C`, `EndpointBudgetTied`, `δ ≤ d_β`, the shell matching
and the tie to the matched member of the moving family OF `w` (`IsMatchedFlowMemberC3`; the family
is a witness of the tie, chosen with `w`). -/
def CoefficientRgPhysicallyMatchedDispersionAtParamsC3 (F : RGAdmissible (ℝ × ℝ)) (β : ℝ)
    (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange)
    (MP : CoefficientRgMatchedFlowParameters) (w : LiquidHoneycombWeights)
    (P : PhysicalDispersionSetup) : Prop :=
  ∃ D : AdaptedInfraredCutoffData, ∃ O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ,
    (∀ k, D.shell.D k = physicalDressedDispersion P k) ∧
    ∃ _ : LinearOrder FieldOccurrence, O.IsMatchedFlowMemberC3 MP F β hβ ξ hξ w

/-- **A tuned output at density `ρ`**: liquid weights `w` and a physically matched
dispersion `P` of the model with `D⁻¹(0) = {p(ρ), −p(ρ)}` on the momentum square, `p(ρ) =
coefficientRgOrientedFermiMomentum ρ`, and `|ω − ω̄(ρ)| + ‖D − μ̄(ρ)‖_{C³} ≤ C d_β`, stated
pointwise in the derivative order `j ≤ 3` and the momentum (no supremum default), with
`μ̄(ρ)` the free symbol of the orientation-consistent free weights
(`CoefficientRgDressedDispersionC3Deviation`). -/
def CoefficientRgTunedOutputC3 (F : RGAdmissible (ℝ × ℝ)) (β : ℝ)
    (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange)
    (MP : CoefficientRgMatchedFlowParameters) (ρ : OpenDensitySimplex) (C₀ c₀ C₁ : ℝ)
    (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup) : Prop :=
  CoefficientRgPhysicallyMatchedDispersionAtParamsC3 F β hβ ξ hξ MP w P ∧
    (∀ k ∈ momentumSquare,
      physicalDressedDispersion P k = 0 ↔
        k = coefficientRgOrientedFermiMomentum ρ ∨ k = -coefficientRgOrientedFermiMomentum ρ) ∧
    ∀ j : ℕ, j ≤ 3 → ∀ k ∈ momentumSquare,
      coefficientRgLiquidWeightRatioDistance w ρ +
          CoefficientRgDressedDispersionC3Deviation P ρ j k ≤
        C₁ * coefficientRgMovingScale C₀ c₀ β

/-- A positive liquid weight and its physically matched dispersion supplied
by `prop:fixed-zero-tuning` at density `ρ`, with its uniform `Cdβ` estimate,
Proposition 5.40 [`prop:fixed-zero-tuning`]; Proposition 5.42 [`prop:interacting-central-sector`]. -/
def CoefficientRgTunedDensityDataC3 (F : RGAdmissible (ℝ × ℝ)) (β : ℝ)
    (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange)
    (MP : CoefficientRgMatchedFlowParameters) (ρ : OpenDensitySimplex) (C₀ c₀ C₁ : ℝ) : Prop :=
  ∃ w : LiquidHoneycombWeights, ∃ P : PhysicalDispersionSetup,
    CoefficientRgTunedOutputC3 F β hβ ξ hξ MP ρ C₀ c₀ C₁ w P

/-- Proposition 5.40 [`prop:fixed-zero-tuning`] (with the standing conventions
of its subsubsection, §5.5.3 [`sec:fixed-sector-limit`]: `β` sufficiently large, densities in a fixed
compact subset of the open simplex, constants uniform on it, weights normalized
by `ω_1 = 1`). For the temperature-indexed coefficient family `F` and a
compact density set `K`, there are matched-class parameters `MP`, uniform
constants `C₀, c₀, C₁` (`C d_β = C₁ · C₀ e^{-c₀ β^{2/5}}`) and a threshold `β₀`
such that for every `β ≥ β₀`, every `ξ` of the (compact) parameter range and every
`ρ ∈ K` there are positive liquid weights `ω` and a PHYSICALLY MATCHED dispersion `D` of
`thm:matched-bulk-flow` for the coefficients of `F.slice β` at `(β, ξ)` with weights `ω`, a
member of the matched class at parameters `MP` fixed before `β` (the source's fixed `s₀, ε,
b⋆` and constants; `CoefficientRgPhysicallyMatchedDispersionAtParamsC3`), with `D⁻¹(0) = {p(ρ), -p(ρ)}` and
`|ω − ω̄(ρ)| + ‖D − μ_{ω̄(ρ)}‖_{C³} ≤ C d_β`, the weight distance taken in the
normalization of `ω̄(ρ)` (`coefficientRgLiquidWeightRatioDistance`). This is
`CoefficientRgTunedDensityDataC3` uniformly in `β ≥ β₀` and `ρ ∈ K`; its output is
exactly the premise class of `CoefficientRgInteractingCentralSectorStatementC3`
("any weights and matched dispersion supplied by Proposition 5.40 [`prop:fixed-zero-tuning`]",
Proposition 5.42 [`prop:interacting-central-sector`]). No unique or continuous selection is asserted (Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
def CoefficientRgFixedZeroTuningStatementC3 (F : TemperatureIndexedFamily (ℝ × ℝ)) : Prop :=
  ∀ (K : Set OpenDensitySimplex), IsCompact K →
    ∃ MP : CoefficientRgMatchedFlowParameters,
    ∃ C₀ c₀ C₁ β₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < C₁ ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange),
      ∀ ρ : OpenDensitySimplex, ρ ∈ K →
        CoefficientRgTunedDensityDataC3 (F.slice β) β hβ ξ
          (coefficientRgMemSliceParameterRange F hξ β) MP ρ C₀ c₀ C₁

/-- Proposition 5.42 [`prop:interacting-central-sector`]. The target is an
arbitrary attainable orientation-count vector on a bounded-shape torus. Its
normalized count vector lies in a fixed compact subset of the open simplex;
the liquid weights and dressed dispersion are any output of the fixed-zero
tuning at that density. The error is `C_F N^{-1/2}`, with `N` the torus
linear scale, as in the source's notation. The constants `C₀, c₀, C₁` of the
tuning estimate are those of `prop:fixed-zero-tuning` (the source takes "any
weights and matched dispersion supplied by" it, Proposition 5.42 [`prop:interacting-central-sector`]), hence
universally quantified here, before the conclusion's constants; `r, C_E` are chosen after `E` and before `β`. -/
def CoefficientRgInteractingCentralSectorStatementC3
    (F : TemperatureIndexedFamily (ℝ × ℝ)) : Prop :=
  ∀ (K : Set OpenDensitySimplex) (hK : IsCompact K),
    ∀ (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ), 0 < C₀ → 0 < c₀ → 0 < C₁ →
    ∃ c β₀ : ℝ, 0 < c ∧ 0 < β₀ ∧
      ∀ E : Finset CoefficientRgEdge,
        ∃ r C_E : ℝ, 0 < r ∧ 0 < C_E ∧
      ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ (F.slice β).betaRange) →
      ∃ N₀ : ℕ,
      ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange),
        ∀ (T : RGTorusShape) (hT : T ∈ (F.slice β).tori)
          (_hN : N₀ ≤ (T.scale : ℕ))
          (counts : Fin 3 → ℕ),
          (hk : ∃ M : RGTorusPerfectEdgeMatching T,
            rgTorusPerfectMatchingOrientationCounts M = counts) →
          ∀ ρ : OpenDensitySimplex, ρ ∈ K →
            (∀ i : Fin 3,
              ρ.1 i = (counts i : ℝ) / coefficientRgCanonicalVolume T) →
            ∀ (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup),
              CoefficientRgTunedOutputC3 (F.slice β) β hβ ξ
                (coefficientRgMemSliceParameterRange F hξ β) MP ρ C₀ c₀ C₁ w P →
              ∃ hne : Nonempty (RGTorusPerfectEdgeMatching T),
              ∃ ν : StationaryErgodicLozengeLaw,
              ∃ response : CoefficientRgBulkSourceResponseData ν,
                CoefficientRgCanonicalInfiniteVolumeLaw (F.slice β) hβ
                  (coefficientRgMemSliceParameterRange F hξ β) w ν ∧
                coefficientRgPMFEventMass
                  (coefficientRgCanonicalLaw (F.slice β) hβ
                    (coefficientRgMemSliceParameterRange F hξ β) T hT w hne)
                  (fun M => rgTorusPerfectMatchingOrientationCounts M = counts) ≥ c ∧
                r ≤ (response.sourceFunctional E).radius ∧
                ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ r →
                  ‖coefficientRgPMFSourceMgf
                      (coefficientRgSectorLaw (F.slice β) hβ
                        (coefficientRgMemSliceParameterRange F hξ β) T hT counts hk)
                      E A -
                    Complex.exp ((response.sourceFunctional E).limit A)‖ ≤
                    C_E * Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)

end

end TiltedIsing.Impl.RG
