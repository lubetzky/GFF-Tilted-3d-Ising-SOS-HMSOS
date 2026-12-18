-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2Proposal
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffRemainder
import TiltedIsing.Impl.RG.CoefficientRgScaledDressedSymbol
import TiltedIsing.Impl.RG.InfraredCovarianceTaylorRemainder
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformWitness
import Mathlib.Tactic

/-! # A common annular Taylor bound before choosing the physical cutoff -/

public section

namespace TiltedIsing.Impl.RG

open Dimers
open scoped ContDiff

set_option backward.isDefEq.respectTransparency false in
/-- The joint physical symbols have a uniform Taylor remainder on the
adapted annuli. One cutoff ceiling pays the denominator reserve for the
whole small causal history, before choosing the weight or chart parameter
(Lemma 5.20 [`lem:running-curvature`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem coefficientRgSampledTuningAnnulus_quadraticBound_of_coordinateBounds
    {I M : ℝ} (hI : 0 < I) (hM : 0 < M) :
    ∃ G cap : ℝ, 0 < G ∧ 0 < cap ∧ G * cap ≤ 1 / 8 ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
        F.source.chart = kasteleynFamilyChart w → F.bStar ≤ 1 → F.s₀.val ≤ cap →
        ∀ (y : DressedSourceParameter F.s₀.val F.bStar) (D : AdaptedInfraredCutoffData),
          S2PhysicalChart F y D → ‖D.A.toContinuousLinearMap‖ ≤ M → ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
          ∀ k v q, q ∈ adaptedInfraredMomentumAnnulus D k →
            ‖localDispersion D.shell v q - linearDispersion D.shell v q‖ ≤ G * infraredScale D.shell k ^ 2 := by
  let u := min 1 (Real.pi / (8 * I))
  have hu : 0 < u := lt_min one_pos (by positivity)
  let X := {x : (w : LiquidHoneycombWeights) × (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
    let D := x.2.2.2
    x.2.1.source.chart = kasteleynFamilyChart x.1 ∧ x.2.1.bStar ≤ 1 ∧ x.2.1.s₀.val ≤ u ∧
    S2PhysicalChart x.2.1 x.2.2.1 D ∧ ‖D.A.toContinuousLinearMap‖ ≤ M ∧ ‖D.A.symm.toContinuousLinearMap‖ ≤ I}
  let D (x : X) := x.val.2.2.2
  let F (x : X) := x.val.2.1
  let P (x : X) := sourceFastSetup (F x) x.val.2.2.1
  have hChart (x : X) := x.property.2.2.2.1
  have hProfile (x : X) : (P x).chi = honeycombShellCutoff := by
    change (F x).source.chart.chi = _
    rw [show (F x).source.chart = kasteleynFamilyChart x.val.1 from x.property.1]
    rfl
  have hBare (x : X) : (P x).mu = kasteleynSymbol x.val.1 := by
    funext q
    change (F x).source.chart.D.μ (physicalPlaneToComplex q) = _
    rw [show (F x).source.chart = kasteleynFamilyChart x.val.1 from x.property.1]
    exact kasteleynBareDispersion_plane _ _
  have hSmall (x : X) : (P x).s0.val ≤ 1 ∧ 4 * I * (P x).s0.val < Real.pi := by
    have hs : (F x).s₀.val ≤ u := x.property.2.2.1
    have hs' := (le_div_iff₀ (show 0 < 8 * I by positivity)).mp (hs.trans (min_le_right _ _))
    exact ⟨hs.trans (min_le_left _ _), by change 4 * I * (F x).s₀.val < _; linarith [Real.pi_pos]⟩
  have hParam (x : X) : physicalChartParameterNorm (P x).y ≤ (P x).s0.val :=
    x.val.2.2.1.property.trans (mul_le_of_le_one_left (F x).s₀.property.le x.property.2.1)
  obtain ⟨Bμ, Rμ, hBμ, hRμ, hDeriv⟩ := kasteleynSymbol_gevrey_uniform
  obtain ⟨B, _, hB, _, hBounds⟩ := coefficientRgDressedSymbol_scaledHigherDerivatives P
    honeycombShellCutoff honeycombShellCutoff_gevreyTwo
    (fun q hq => honeycombShellCutoff_zero q hq.le) hProfile (fun x => (D x).A)
    hM hI hBμ hRμ (fun x => x.property.2.2.2.2.1) (fun x => x.property.2.2.2.2.2)
    (fun x => (F x).source.bareMomentumGevreyTwo.1)
    (fun x n q => by rw [hBare x]; exact hDeriv x.val.1 n q)
    (fun x q => ((hChart x).2.2.2.2.1 q).symm) hSmall hParam
  let G := (4 * B) * (I * 2) ^ 2
  have hG : 0 < G := by dsimp [G]; positivity
  let cap := min u ((1 / 8) / G)
  have hcap : 0 < cap := lt_min hu (by positivity)
  refine ⟨G, cap, hG, hcap, ?_, ?_⟩
  · calc
      G * cap ≤ G * ((1 / 8) / G) := mul_le_mul_of_nonneg_left (min_le_right _ _) hG.le
      _ = 1 / 8 := by field_simp
  intro w F₀ hw hb hs y D₀ hD hM₀ hI₀ k v q hq
  let x : X := ⟨⟨w, F₀, y, D₀⟩, hw, hb, hs.trans (min_le_left _ _), hD, hM₀, hI₀⟩
  have hSecond (k : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 D₀.shell.D k‖ ≤ 4 * B := by
    rw [funext hD.2.2.1]
    simpa only [Nat.zero_add, pow_zero, mul_one, show (Nat.factorial 2 : ℝ) ^ 2 = (4 : ℝ) by norm_num,
      mul_comm B 4] using hBounds x 0 k
  have hT := infrared_quadratic_taylor_bound D₀.shell.D_gevreyTwo.1 (4 * B)
    (by positivity) hSecond (D₀.shell.p v) q
  rw [D₀.shell.zero, sub_zero, (D₀.shell.hasDifferential v).fderiv] at hT
  have hn := D₀.A.symm.toContinuousLinearMap.le_opNorm (D₀.A q)
  change ‖D₀.A.symm (D₀.A q)‖ ≤ ‖D₀.A.symm.toContinuousLinearMap‖ * ‖D₀.A q‖ at hn
  rw [D₀.A.symm_apply_apply] at hn
  have hn' := hn.trans (mul_le_mul hI₀ ((momentumProductNorm_le _).trans hq.2) (norm_nonneg _) hI.le)
  calc
    _ ≤ (4 * B) * ‖q‖ ^ 2 := hT
    _ ≤ (4 * B) * (I * (2 * infraredScale D₀.shell k)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn' 2) (by positivity)
    _ = G * infraredScale D₀.shell k ^ 2 := by dsimp [G]; ring

end TiltedIsing.Impl.RG
