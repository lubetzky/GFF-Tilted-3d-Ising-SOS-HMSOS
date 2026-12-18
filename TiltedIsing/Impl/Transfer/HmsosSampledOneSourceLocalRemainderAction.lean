-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalColumnIdentity
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCenteredLocalReadout
import Mathlib.Tactic

/-! # Signed centered input in the local branching operator -/

public section

namespace TiltedIsing.Impl.RG

/-- The remainder part of the bounded local branching operator is
the signed branching readout of the centered representative, after
subtracting its marginal contact. The ordinary endpoint and the
causal normalization are the same as in the column bound
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceLocalOperator_remainder_apply_of_weightedCoordinates
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) (hM : 0 ≤ M)
    (U : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hU : ∀ n α x, (∑ l, jetKernelOneStepColorCharge (α l)) ≠ 0 → U n α x = 0) :
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    let E := Fin 2 → Fin 2 → ℂ
    let column := hmsosSampledSourceLocalRemainderColumn g ζ κ ρ s V.value
    JetKernelTreeShellControl g κ s c₁ cΓ → s ≤ 1 →
    V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      U (2 * i.1 + 2) i.2.1 i.2.2) →
    ∀ (result : E), HasSum (fun i => v i • column i) result →
    ∀ w w', result w w' =
      ∑' z, sourceRGRawLocalSeriesTerm g ζ V.value (sourceRGRawMarginalRemainder U) w w' z := by
  intro s ζ g V E column G hs hV hVbound hv result hresult w w'
  let ev₁ : E →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.proj w
  let ev₂ : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj w'
  have hsum := hresult.mapL (ev₂.comp ev₁)
  change HasSum (fun i => v i * column i w w') (result w w') at hsum
  have hmass := hmsosSampledOneSourceLocalSeries_centeredColumns_of_weightedCoordinates
    O hcausal hnorm hnormSmall j hρ hdegree hsmall hM U v G hV hVbound hv w w'
  rw [← hsum.tsum_eq, hmsosSampledOneSourceCenteredLocalSeries_eq_columns_of_weightedCoordinates
    O hcausal hnorm hnormSmall j hρ hdegree hsmall hM U v G hs hV hVbound hv w w']
  apply tsum_congr
  intro i
  have hcharge (hi : v i ≠ 0) : (∑ l, jetKernelOneStepColorCharge (i.2.1 l)) = 0 := by
    by_contra h
    rw [hv i, hU _ _ _ h, mul_zero] at hi
    exact hi rfl
  exact hmsosSampledSourceLocalRemainderColumn_apply_eq_centeredSeries
    g ζ κ ρ s V.value i (v i) w w' hcharge (hmass.prod_factor i)

end TiltedIsing.Impl.RG
