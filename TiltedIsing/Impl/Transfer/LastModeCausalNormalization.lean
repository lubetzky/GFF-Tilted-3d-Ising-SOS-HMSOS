-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeSourceFormula
public import TiltedIsing.Impl.RG.CriticalFlowCausalBeta

/-! # Causal normalization for the zero-source last-mode assembly -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG Dimers

/-- The normalization is obtained from the causal matched recursion, with a
ratio constant set before the temperature and all matching parameters
(Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] def LastModeCausalNormalization
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {K : Set NormalizedLiquidWeight} {Dsp : RgDispersionFamily Ξ} {dBeta : ℝ → ℝ}
    (matched : LastModeMatchingFamily D K Dsp dBeta) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in Filter.atTop, ∀ hβ : β ∈ D.betaRange,
    ∀ ξ (hξ : ξ ∈ D.parameterRange), ∀ w (hw : w ∈ K),
        let M := matched β hβ ξ hξ w hw
        SourceCriticalForwardStep
          (sourceSampledCausalCriticalBeta M.infrared M.bulk.initialInteraction) M.bulk.flow.history ∧
        M.bulk.referenceNormalization =
          (criticalCausalNormalization (criticalCanonicalNormalizationJet M.infrared M.bulk.flow.history.lambda)).Z ∧
        ∀ j, |M.bulk.referenceNormalization (j + 1) /
          M.bulk.referenceNormalization j - 1| ≤ C * (dBeta β) ^ 2

/-- The increments read from the torus history agree with the scalar jets
computed by the causal recursion (Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.torusHistory_z_eq_of_causalNormalization
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    let R := criticalCausalNormalization
      (criticalCanonicalNormalizationJet M.infrared M.bulk.flow.history.lambda)
    M.bulk.referenceNormalization = R.Z →
      ∀ j, M.torusHistory.z (j + 1) = (R.z (j + 1) : ℂ) := by
  intro R hZ j
  have hn : R.Z j ≠ 0 := by
    rw [← hZ]
    exact (M.bulk.referenceNormalization_pos j).ne'
  have hratio : R.Z (j + 1) / R.Z j - 1 = R.z (j + 1) := by
    rw [(R.step j).2]
    field_simp
    ring
  change (M.bulk.referenceNormalization (j + 1) : ℂ) /
    (M.bulk.referenceNormalization j : ℂ) - 1 = _
  rw [hZ, ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, hratio]

/-- Transport the normalization of the causal matching shells back to the
outer chart. The boundary shell is bare, and the next annulus uses the
scalar jet computed at the preceding step (§5.4.2 [`sec:critical-flow`]).
The identity compares multipliers before their evaluation on a torus. -/
theorem LastModeMatchedDispersion.causalShells_outerFormula_of_causalNormalization
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    let D := M.infrared
    let Dh := criticalHalfCutoff D
    let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D M.bulk.flow.history.lambda)
    let Z := M.bulk.referenceNormalization
    let g := criticalCausalShells Dh full R.z R.Z false
    Z = R.Z →
      (∀ w q, g 0 w q = ((adaptedInfraredShellCutoff D 0 q : ℝ) : ℂ) /
        localDispersion D.shell w q) ∧
      ∀ j w q, g (j + 1) w q =
        criticalAbsorbedShell D (j + 1) (Z j) (Z (j + 1) / Z j - 1) false w q := by
  intro D Dh full R Z g hZ
  constructor
  · intro w q
    exact criticalMatchingShell_halfCutoff D false w q
  · intro j w q
    have hz := M.torusHistory_z_eq_of_causalNormalization hZ j
    change (Z (j + 1) : ℂ) / (Z j : ℂ) - 1 = (R.z (j + 1) : ℂ) at hz
    have hz' : Z (j + 1) / Z j - 1 = R.z (j + 1) := by exact_mod_cast hz
    change criticalAbsorbedShell Dh j (R.Z j) (R.z (j + 1)) false w q = _
    rw [criticalAbsorbedShell_halfCutoff, ← hZ, hz']

/-- A common small-ratio threshold applies at every shell of the selected
matched flows for sufficiently large temperature parameter. -/
theorem lastMode_smallRatios_of_causalNormalization
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {K : Set NormalizedLiquidWeight} {Dsp : RgDispersionFamily Ξ} {dBeta : ℝ → ℝ}
    {matched : LastModeMatchingFamily D K Dsp dBeta}
    (hcausal : LastModeCausalNormalization matched)
    (hdecay : Filter.Tendsto dBeta Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in Filter.atTop, ∀ hβ : β ∈ D.betaRange,
      ∀ ξ (hξ : ξ ∈ D.parameterRange), ∀ w (hw : w ∈ K),
        let M := matched β hβ ξ hξ w hw
        ∀ j, |M.bulk.referenceNormalization (j + 1) /
          M.bulk.referenceNormalization j - 1| ≤ ε := by
  obtain ⟨C, _, hC⟩ := hcausal
  have hlim : Filter.Tendsto (fun β => C * (dBeta β) ^ 2) Filter.atTop (nhds 0) := by
    simpa using (hdecay.pow 2).const_mul C
  filter_upwards [hC, hlim.eventually_lt_const hε] with β hβ hsmall hmem ξ hξ w hw
  dsimp only
  intro j
  exact ((hβ hmem ξ hξ w hw).2.2 j).trans hsmall.le

/-- Assemble the uniform zero-source formula when the seven stopped-history
steps are available in the common small-ratio regime. -/
theorem lastModeZeroSourceFormula_of_causalNormalization
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {K : Set NormalizedLiquidWeight} {Dsp : RgDispersionFamily Ξ} {dBeta : ℝ → ℝ}
    {matched : LastModeMatchingFamily D K Dsp dBeta}
    (hcausal : LastModeCausalNormalization matched)
    (hdecay : Filter.Tendsto dBeta Filter.atTop (nhds 0))
    (hsteps : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ᶠ β : ℝ in Filter.atTop,
      ∀ hβ : β ∈ D.betaRange,
      ∃ Δ : Ξ → NormalizedLiquidWeight → ℂ,
      (∀ ξ ∈ D.parameterRange, ∀ w ∈ K, ‖Δ ξ w‖ ≤ C * dBeta β) ∧
      ∀ F : Finset FirstSourceEdge, ∃ N : ℕ,
        ∀ ξ (hξ : ξ ∈ D.parameterRange), ∀ w (hw : w ∈ K),
        ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ (T.scale : ℕ) →
          ∀ (y : Fin 3 → ℂ), IsUnitTwist y →
            let M := matched β hβ ξ hξ w hw
            ∃ S : LastModeMovingCoordinates T y,
              (∀ j < S.J, |M.bulk.referenceNormalization (j + 1) /
                M.bulk.referenceNormalization j - 1| ≤ ε) →
              LastModeSourceFormulaSteps D β ξ T hT w.toLiquidHoneycombWeights y M S C
                (Δ ξ w) F) :
    LastModeZeroSourceFormula matched := by
  obtain ⟨C, ε, hC, hε, hsteps⟩ := hsteps
  refine lastModeZeroSourceFormula_of_steps ⟨C, hC, ?_⟩
  filter_upwards [hsteps, lastMode_smallRatios_of_causalNormalization hcausal hdecay hε,
    hdecay.eventually_lt_const zero_lt_one] with β hβ hr ho
  refine ⟨ho.le, fun hmem => ?_⟩
  obtain ⟨Δ, hΔ, h⟩ := hβ hmem
  refine ⟨Δ, hΔ, fun F => ?_⟩
  obtain ⟨N, hN⟩ := h F
  refine ⟨N, fun ξ hξ w hw T hT hn y hy => ?_⟩
  obtain ⟨S, hS⟩ := hN ξ hξ w hw T hT hn y hy
  exact ⟨S, hS (fun j _ => hr hmem ξ hξ w hw j)⟩

end TiltedIsing.Impl.Transfer
