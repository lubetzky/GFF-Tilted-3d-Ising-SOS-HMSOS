-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsTuning
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
public import TiltedIsing.Impl.RG.CoefficientRgMatchedFlowUniform

/-!
# Interacting central-sector statement for coefficient-RG

This module defines the local finite-source expectation under the normalized
orientation sector and states `prop:interacting-central-sector` from Proposition 5.42 [`prop:interacting-central-sector`]. The source limit is the actual `S∞` functional from
`CoefficientRgBulkSourceResponseData`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Transfer
open MeasureTheory
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable

noncomputable section

local instance coefficientRgCentralSectorFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- Finite-source generating function in an arbitrary law on torus
matchings; edge marks are reduced to the quotient edge at their black
anchor, eq. (5.56) [`eq:tuned-sector-source`]. -/
noncomputable def coefficientRgPMFSourceMgf {T : RGTorusShape}
    (P : PMF (RGTorusPerfectEdgeMatching T))
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) : ℂ := by
  classical
  exact ∑ M : RGTorusPerfectEdgeMatching T,
    Complex.ofReal (P M).toReal * Complex.exp
      (∑ e : {e : CoefficientRgEdge // e ∈ E},
        A e * (if rgTorusPerfectMatchingOrientationAt M
          (quotientHex (rgPeriodLattice T.basis) (blackVertex e.1.1)) = e.1.2
          then 1 else 0))

/-- The distance `|ω − ω̄(ρ)|` of `prop:fixed-zero-tuning` (Proposition 5.40 [`prop:fixed-zero-tuning`]) in
the normalization of the free weights `ω̄(ρ)` (`freeWeights ρ 0 = 1`): the liquid
weights are divided by their orientation-`0` weight before the comparison, so
that the two normalizations (`LiquidHoneycombWeights`: max = 1) agree. -/
noncomputable def coefficientRgLiquidWeightRatioDistance
    (w : LiquidHoneycombWeights) (ρ : OpenDensitySimplex) : ℝ :=
  ‖WithLp.toLp 2 (fun i : Fin 3 =>
    coefficientRgLiquidEdgeWeight w i / coefficientRgLiquidEdgeWeight w 0 -
      freeWeights ρ i / freeWeights ρ 0)‖

/-- **A physically matched dispersion in the matched class `MP`** (Proposition 5.40 [`prop:fixed-zero-tuning`] takes a physically matched dispersion `D` from
Theorem 5.29 [`thm:matched-bulk-flow`]; `s₀` is fixed, as in Lemma 5.27 [`lem:moving-first-integration`]): the dressed dispersion of `P` is the
dispersion of the chart of a member at the constants `MP` (fixed before `β`: the constants of
`d_β`, `ε`, the estimate constant `C`, `s₀`, `b⋆`, `κ`, `ρ`, `a`, `c`, `r`) of the matched bulk
flow of the coefficients of `F` at `(β, ξ)` with weights `w`: the causal flow with its actual
initial quadratic data, `UniformBounds MP.C`, `EndpointBudgetTied`, `δ ≤ d_β`, the shell matching
and the tie to the matched member of the moving family OF `w` (`IsMatchedFlowMember`; the family
is a witness of the tie, chosen with `w`). -/
def CoefficientRgPhysicallyMatchedDispersionAtParams (F : RGAdmissible (ℝ × ℝ)) (β : ℝ)
    (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange)
    (MP : CoefficientRgMatchedFlowParameters) (w : LiquidHoneycombWeights)
    (P : PhysicalDispersionSetup) : Prop :=
  ∃ D : AdaptedInfraredCutoffData, ∃ O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ,
    (∀ k, D.shell.D k = physicalDressedDispersion P k) ∧
    ∃ _ : LinearOrder FieldOccurrence, O.IsMatchedFlowMember MP F β hβ ξ hξ w

/-- **A tuned output at density `ρ`**: liquid weights `w` and a physically matched
dispersion `P` of the model with `D⁻¹(0) = {p(ρ), −p(ρ)}` on the momentum square, `p(ρ) =
coefficientRgOrientedFermiMomentum ρ`, and `|ω − ω̄(ρ)| + ‖D − μ̄(ρ)‖_{C³} ≤ C d_β`, stated
pointwise in the derivative order `j ≤ 3` and the momentum (no supremum default), with
`μ̄(ρ)` the free symbol of the orientation-consistent free weights
(`CoefficientRgDressedDispersionC3Deviation`). -/
def CoefficientRgTunedOutput (F : RGAdmissible (ℝ × ℝ)) (β : ℝ)
    (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange)
    (MP : CoefficientRgMatchedFlowParameters) (ρ : OpenDensitySimplex) (C₀ c₀ C₁ : ℝ)
    (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup) : Prop :=
  CoefficientRgPhysicallyMatchedDispersionAtParams F β hβ ξ hξ MP w P ∧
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
def CoefficientRgTunedDensityData (F : RGAdmissible (ℝ × ℝ)) (β : ℝ)
    (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange)
    (MP : CoefficientRgMatchedFlowParameters) (ρ : OpenDensitySimplex) (C₀ c₀ C₁ : ℝ) : Prop :=
  ∃ w : LiquidHoneycombWeights, ∃ P : PhysicalDispersionSetup,
    CoefficientRgTunedOutput F β hβ ξ hξ MP ρ C₀ c₀ C₁ w P

/-- **Consistency of the labelling**: the orientation-consistent
free weights are at ratio distance `0` from the free weights of their density, and the free
symbol vanishes exactly at `±p(ρ)`. (The literal labelling failed this,
`w9u_bare_tuning_mismatch`.) -/
theorem coefficientRgOrientedFreeWeights_consistent (ρ : OpenDensitySimplex) :
    coefficientRgLiquidWeightRatioDistance (coefficientRgOrientedFreeWeights ρ) ρ = 0 ∧
      ∀ k ∈ momentumSquare,
        kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k = 0 ↔
          k = coefficientRgOrientedFermiMomentum ρ ∨
            k = -coefficientRgOrientedFermiMomentum ρ := by
  refine ⟨?_, coefficientRgOrientedFreeSymbol_zero_iff ρ⟩
  have hM := (densitySineMaximum_pos (openDensitySimplexReverse ρ)).ne'
  have h0 := (densitySineWeight_pos ρ 0).ne'
  have hterm : ∀ i : Fin 3,
      coefficientRgLiquidEdgeWeight (coefficientRgOrientedFreeWeights ρ) i /
          coefficientRgLiquidEdgeWeight (coefficientRgOrientedFreeWeights ρ) 0 -
        freeWeights ρ i / freeWeights ρ 0 = 0 := by
    intro i
    simp only [coefficientRgOrientedFreeWeights_edge]
    unfold densitySineWeight at h0
    fin_cases i <;>
      simp [freeWeights, freeWeightsAtNonzero] <;> field_simp <;> ring
  unfold coefficientRgLiquidWeightRatioDistance
  simp only [hterm]
  exact norm_zero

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
b⋆` and constants; `CoefficientRgPhysicallyMatchedDispersionAtParams`), with `D⁻¹(0) = {p(ρ), -p(ρ)}` and
`|ω − ω̄(ρ)| + ‖D − μ_{ω̄(ρ)}‖_{C³} ≤ C d_β`, the weight distance taken in the
normalization of `ω̄(ρ)` (`coefficientRgLiquidWeightRatioDistance`). This is
`CoefficientRgTunedDensityData` uniformly in `β ≥ β₀` and `ρ ∈ K`; its output is
exactly the premise class of `CoefficientRgInteractingCentralSectorStatement`
("any weights and matched dispersion supplied by Proposition 5.40 [`prop:fixed-zero-tuning`]",
Proposition 5.42 [`prop:interacting-central-sector`]). No unique or continuous selection is asserted (Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
def CoefficientRgFixedZeroTuningStatement (F : TemperatureIndexedFamily (ℝ × ℝ)) : Prop :=
  ∀ (K : Set OpenDensitySimplex), IsCompact K →
    ∃ MP : CoefficientRgMatchedFlowParameters,
    ∃ C₀ c₀ C₁ β₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < C₁ ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange),
      ∀ ρ : OpenDensitySimplex, ρ ∈ K →
        CoefficientRgTunedDensityData (F.slice β) β hβ ξ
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
def CoefficientRgInteractingCentralSectorStatement
    (F : TemperatureIndexedFamily (ℝ × ℝ)) : Prop :=
  ∀ (K : Set OpenDensitySimplex) (hK : IsCompact K),
    ∀ (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ), 0 < C₀ → 0 < c₀ → 0 < C₁ →
    ∃ c β₀ : ℝ, 0 < c ∧ 0 < β₀ ∧
      ∀ E : Finset CoefficientRgEdge,
        ∃ r C_E : ℝ, 0 < r ∧ 0 < C_E ∧
      ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ (F.slice β).betaRange) →
      ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange),
        ∀ (T : RGTorusShape) (hT : T ∈ (F.slice β).tori)
          (counts : Fin 3 → ℕ),
          (hk : ∃ M : RGTorusPerfectEdgeMatching T,
            rgTorusPerfectMatchingOrientationCounts M = counts) →
          ∀ ρ : OpenDensitySimplex, ρ ∈ K →
            (∀ i : Fin 3,
              ρ.1 i = (counts i : ℝ) / coefficientRgCanonicalVolume T) →
            ∀ (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup),
              CoefficientRgTunedOutput (F.slice β) β hβ ξ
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

/-- Central-sector control for a family with the neighborhood condition. -/
def CentralNearScoped : Prop :=
  ∀ F, NearDomain F → CoefficientRgInteractingCentralSectorStatement F

/-- **Sanity check of the tuning**: the tuning statement accepts
weights AND moving families chosen per `(β, ξ, ρ)`. If for every compact `K` there are constants
`MP, C₀, c₀, C₁, β₀` such that at every `β ≥ β₀`, `ξ` and `ρ ∈ K` some weights `w` (depending on
`β, ξ, ρ`), a dispersion `P`, a moving family `(Cf, Kf)` of `w` and a matched-flow member with
that family satisfy the zero and estimate clauses, then `CoefficientRgFixedZeroTuningStatement F`
holds. Nothing relates the weights (or families) at two densities: this is the negation of the
mechanism of `w9x_tuning_false`, where every tie used the one family `MP.Kf`, so that
`w = MP.Kf.weights` at every density. (In the unrepaired form this implication was false.) -/
theorem coefficientRgFixedZeroTuningStatement_of_perDensityFamilies
    (F : TemperatureIndexedFamily (ℝ × ℝ))
    (h : ∀ (K : Set OpenDensitySimplex), IsCompact K →
      ∃ MP : CoefficientRgMatchedFlowParameters,
      ∃ C₀ c₀ C₁ β₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < C₁ ∧ 0 < β₀ ∧
        ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
        ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange),
        ∀ ρ : OpenDensitySimplex, ρ ∈ K →
          ∃ (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup)
            (Cf : FirstStepFamilyConstants)
            (Kf : FirstStepFamilyData (DressedSourceParameter MP.s₀.val MP.bStar) Cf)
            (D : AdaptedInfraredCutoffData) (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
            (∀ k, D.shell.D k = physicalDressedDispersion P k) ∧
            (∃ _ : LinearOrder FieldOccurrence,
              O.IsMatchedFlowMemberWith MP Cf Kf (F.slice β) β hβ ξ
                (coefficientRgMemSliceParameterRange F hξ β) w) ∧
            (∀ k ∈ momentumSquare,
              physicalDressedDispersion P k = 0 ↔
                k = coefficientRgOrientedFermiMomentum ρ ∨
                  k = -coefficientRgOrientedFermiMomentum ρ) ∧
            ∀ j : ℕ, j ≤ 3 → ∀ k ∈ momentumSquare,
              coefficientRgLiquidWeightRatioDistance w ρ +
                  CoefficientRgDressedDispersionC3Deviation P ρ j k ≤
                C₁ * coefficientRgMovingScale C₀ c₀ β) :
    CoefficientRgFixedZeroTuningStatement F := by
  intro K hK
  obtain ⟨MP, C₀, c₀, C₁, β₀, hC₀, hc₀, hC₁, hβ₀, hβ⟩ := h K hK
  refine ⟨MP, C₀, c₀, C₁, β₀, hC₀, hc₀, hC₁, hβ₀, ?_⟩
  intro β hβ₀β hβr ξ hξ ρ hρ
  obtain ⟨w, P, Cf, Kf, D, O, hD, ⟨inst, hO⟩, hzero, hest⟩ := hβ β hβ₀β hβr ξ hξ ρ hρ
  exact ⟨w, P, ⟨D, O, hD, inst,
    (O.isMatchedFlowMember_iff_exists_with _ _ _ _ _ _).2 ⟨Cf, Kf, hO⟩⟩, hzero, hest⟩

end TiltedIsing.Impl.RG

/-! ## Statements

### `CoefficientRgFixedZeroTuningStatement` — Proposition 5.40 [`prop:fixed-zero-tuning`]

```lean
def CoefficientRgFixedZeroTuningStatement (F: TemperatureIndexedFamily (ℝ × ℝ)): Prop :=
 ∀ (K: Set OpenDensitySimplex), IsCompact K →
 ∃ MP: CoefficientRgMatchedFlowParameters,
 ∃ C₀ c₀ C₁ β₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < C₁ ∧ 0 < β₀ ∧
 ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
 ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange),
 ∀ ρ : OpenDensitySimplex, ρ ∈ K →
 CoefficientRgTunedDensityData (F.slice β) β hβ ξ
 (coefficientRgMemSliceParameterRange F hξ β) MP ρ C₀ c₀ C₁
```

* Quantifier order: `K`; then the matched-class constants `MP`; then `C₀, c₀, C₁, β₀` (uniform on `K`, §5.5.3 [`sec:fixed-sector-limit`]);
 then `β ≥ β₀`, `ξ` in the compact parameter range (Definition 4.3 [`def:rg-admissible`]), `ρ ∈ K`; the weights `w` and
 dispersion `P` (the source's `ω(ρ, β)`, `D`) are chosen after `ρ`, inside
 `CoefficientRgTunedDensityData`, and the moving first-step family of `w` (`Cf, Kf`) after `w`,
 inside the tie of `IsMatchedFlowMember`. (If `MP` contained `Kf`, whose
 weights the tie pins to `w`, then `w` would be effectively fixed before `β` and the statement would be
 false for any `K` with two densities of distinct free-weight ratios, `w9x_tuning_false`.)
 Sanity check: `coefficientRgFixedZeroTuningStatement_of_perDensityFamilies` — per
 `(β, ξ, ρ)` weights and families suffice.
* Provider of `MP` (constants uniform over the moving weights, which stay in a common compact
 liquid set, the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]): `MatchedBulkFlowUniformStatement` (§5.5.2 [`sec:finite-volume-sources`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]).
* Conclusion `CoefficientRgTunedOutput … MP ρ C₀ c₀ C₁ w P`: (1) `P` is the chart dispersion of
 a member at `MP` of the matched flow of the coefficients of `F.slice β` at `(β, ξ)` with weights
 `w` (`CoefficientRgPhysicallyMatchedDispersionAtParams`; Proposition 5.40 [`prop:fixed-zero-tuning`] takes a physically matched dispersion `D` from Theorem 5.29
[`thm:matched-bulk-flow`]): the causal flow with its actual initial quadratic
 data, `UniformBounds MP.C`, `EndpointBudgetTied`, `δ ≤ d_β`, the pins of `d_β`'s constants and
 `ε`, the shell matching and the tie to the matched member at outer scale `MP.s₀`; (2) the
 zeros of `P` on the momentum square are exactly `±p(ρ)` in the orientation convention 
 (`coefficientRgOrientedFermiMomentum`); (3) `|ω − ω̄(ρ)| + ‖D − μ̄(ρ)‖_{C³} ≤ C₁ C₀ e^{-c₀β^{2/5}}`
 pointwise in `j ≤ 3` and the momentum (no supremum default).
* No premise beyond the family. No unique or continuous selection (Proposition 5.40 [`prop:fixed-zero-tuning`]).

### `CoefficientRgInteractingCentralSectorStatement` — Proposition 5.42 [`prop:interacting-central-sector`]

* Quantifier order: `K hK`; then `MP, C₀, c₀, C₁ > 0` universally (the premise class is "any
 weights and matched dispersion supplied by Proposition 5.40 [`prop:fixed-zero-tuning`]", Proposition 5.42 [`prop:interacting-central-sector`], whose
 `MP, C₀, c₀, C₁` are the tuning's existential witnesses); then `∃ c β₀`; `∀ E, ∃ r C_E`; then `β ≥ β₀`, `ξ`, the torus `T`, the counts, `ρ ∈ K` with `ρ = counts/V`, and
 `∀ w P, CoefficientRgTunedOutput … MP ρ C₀ c₀ C₁ w P → …`. "Both estimates are uniform over
 all choices of the tuned data" (Proposition 5.42 [`prop:interacting-central-sector`]): `c, β₀, r, C_E` precede `w, P`.
* Premise class: exactly the output class of the tuning statement,
 carrying the source's fixed constants `MP` (scalars only) and the estimates of
 Theorem 5.29 [`thm:matched-bulk-flow`] (`UniformBounds`, `EndpointBudgetTied`, `δ ≤ d_β`), with the moving family
 of the tuned weights existential in the tie; the tuning's `MP, C₀, c₀, C₁` instantiate the
 `∀ MP C₀ c₀ C₁` here, and since `MP` does not pin the weights, the premise class at that `MP`
 contains the tuned outputs at every `ρ ∈ K` (were the weights pinned, it would be vacuous off one weight).
 The excess of `∀ MP`
 over the source's "sufficiently small fixed `s₀, ε, b⋆`" (parameters that are not small) is
 HEURISTICALLY harmless: every member is a convergent matched flow (`δ ≤ d_β → 0`).
* Conclusion: canonical law, mass lower bound `c`, response radius `≥ r`, and
 `|mgf − e^{S∞}| ≤ C_E N^{-1/2}` for `‖A‖ ≤ r`, with the actual `S∞` of the response record.
-/

end
