-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerShell
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCausalNormalization
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import TiltedIsing.Impl.RG.CoefficientRgSmallOuterShellJets
import TiltedIsing.Impl.RG.CoefficientRgSmallOuterGram
import TiltedIsing.Impl.RG.CoefficientRgUniformCausalShellControl
import TiltedIsing.Impl.RG.CoefficientRgScaledRemainderJets
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRescaledGram

/-! # A common spatial exponent for integrated and pinned merger rows -/

public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

/-- Integrated rows, Gram cofactors and pinned rows use a common spatial
exponent on every chart with the specified rescaled jets. The constants
precede the chart and the positions pinned by the sources (the proof of Lemma 5.33 [`lem:source-shell-summability`], GMT20 (6.132)). -/
theorem sourceRGShellPairing_mergerBounds_of_rescaledJets
    (I A B : ℝ) (hI : 0 < I) (hA : 0 < A) (hB : 0 < B) :
    ∃ κ c₁ cΓ Cpoint : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < Cpoint ∧
      ∀ (D : AdaptedInfraredCutoffData) (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ),
        ‖D.A.symm.toContinuousLinearMap‖ ≤ I → infraredScale D.shell j ≤ 1 →
        (∀ w, ContDiff ℝ ∞ (G w)) →
        (∀ w, Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j) →
        (∀ w, ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B) →
        SourceRGShellBounds D j κ c₁ cΓ G ∧
          ∀ l m : JetLeg × (ℤ × ℤ),
            ‖(sourceRGShellPairing D G).value l m‖ *
              jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - m.2) ≤
              Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + m.1.2.order)) := by
  obtain ⟨κ₁, c₁, cΓ, hκ₁, hc₁, hcΓ, hIntegrated⟩ :=
    coefficientRgShellPairing_uniform_of_rescaledJets I 1 A B hI one_pos hA hB
  obtain ⟨Cpoint, κ₂, hCpoint, hκ₂, hPointwise⟩ :=
    sourceRGShellPairing_mergerPointwise_of_rescaledJets I A B hI hA hB
  let κ := min κ₁ κ₂
  have hκ : 0 < κ := lt_min hκ₁ hκ₂
  refine ⟨κ, c₁, cΓ, Cpoint, hκ, hc₁, hcΓ, hCpoint, ?_⟩
  intro D j G hInv hScale hSmooth hSupport hJets
  obtain ⟨control⟩ := hIntegrated D j G hInv hScale hSmooth hSupport hJets
  refine ⟨⟨⟨hSupport, ⟨control.shrinkSpatialExponent hκ.le (min_le_left _ _)⟩⟩,
    fun w => contDiff_infty.mp (hSmooth w)⟩, ?_⟩
  intro l m
  refine le_trans ?_ (hPointwise D j G hInv hSmooth hSupport hJets l m)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (min_le_right κ₁ κ₂) (Real.sqrt_nonneg _)

/-- The common merger bounds apply to the normalized causal shells of
the same production member, by rewriting its recorded shell and scalar
histories. The cutoff and scalar thresholds precede the member and the
scale. The chart inputs are the forward and inverse norm bounds and
scaled symbol jets used by the ordinary sampled shell producer (Lemma 5.26 [`lem:dressed-dispersion-family`]; Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem matchedBulkFlow_mergerBounds_of_scaledHigherDerivatives
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData) (χ : ℝ × ℝ → ℝ)
    (hχ : IsGevreyTwo χ) (hProfile : ∀ i, (D i).shell.chi = χ)
    {M I B R : ℝ} (hM : 0 < M) (hI : 0 < I) (hB : 0 < B) (hR : 0 < R)
    (hForward : ∀ i, ‖(D i).A.toContinuousLinearMap‖ ≤ M)
    (hInverse : ∀ i, ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hDeriv : ∀ i n q, ‖iteratedFDeriv ℝ (n + 2) (D i).shell.D q‖ ≤
      B * (R / (D i).shell.dStar.val) ^ n * (Nat.factorial (n + 2) : ℝ) ^ 2) :
    ∃ η S κ c₁ cΓ Cpoint : ℝ, 0 < η ∧ 0 < S ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      0 < Cpoint ∧ ∀ i, (D i).shell.dStar.val ≤ S →
        ∀ {κFlow ρ C : ℝ} (O : CoefficientRgMatchedBulkFlowOutput (D i) κFlow ρ),
          O.FlowIsCausal → O.HasCausalNormalization C → C * O.dBeta ^ 2 ≤ η →
          ∀ j, SourceRGShellBounds (D i) j κ c₁ cΓ (O.normalizedShells j) ∧
            ∀ l m : JetLeg × (ℤ × ℤ),
              ‖(sourceRGPairing (D i) O.normalizedShells j).value l m‖ *
                jetKernelOneStepLineWeight κ (infraredScale (D i).shell j) (l.2 - m.2) ≤
                Cpoint * (infraredScale (D i).shell j) ^ (1 + (l.1.2.order + m.1.2.order)) := by
  obtain ⟨E, Q, hE, hQ, hJet⟩ := coefficientRgRescaledRemainder_uniform_of_scaledHigherDerivatives
    (fun i => (D i).shell) hB hR (by positivity : 0 ≤ 2 * max I 1) hDeriv
  obtain ⟨η, t, A, T, hη, hηQuarter, ht, hA, hT, hSmall⟩ :=
    coefficientRgSmallOuterShell_uniformJets D χ hχ hProfile hM hI hE hQ hForward hInverse hJet
  obtain ⟨κ, c₁, cΓ, Cpoint, hκ, hc₁, hcΓ, hCpoint, hPair⟩ :=
    sourceRGShellPairing_mergerBounds_of_rescaledJets I A T hI hA hT
  let S := min 1 t
  refine ⟨η, S, κ, c₁, cΓ, Cpoint, hη, lt_min one_pos ht, hκ, hc₁, hcΓ, hCpoint, ?_⟩
  intro i hi κFlow ρ C O hCausal hNormalization hSmallNormalization j
  let d := D i
  let N := criticalCausalNormalization (criticalCanonicalNormalizationJet d O.flow.history.lambda)
  have hScalar (k : ℕ) : |N.z k| ≤ η := by
    cases k with
    | zero => rw [N.z_zero, abs_zero]; exact hη.le
    | succ k =>
      have hRatio : O.referenceNormalization (k + 1) / O.referenceNormalization k - 1 =
          N.z (k + 1) := hNormalization.ratio_eq_scalarJet k
      rw [← hRatio]
      exact (hNormalization.2.2 k).trans hSmallNormalization
  obtain ⟨_, _, _, _, _, hHistory, _, _, hShell, _, _⟩ := hCausal
  have hActual : O.normalizedShells = criticalCausalShells (criticalHalfCutoff d)
      (criticalMatchingShell (criticalHalfCutoff d) (adaptedInfraredCutoff d 0) false)
      N.z N.Z false := by
    dsimp only [N]
    rw [hHistory]
    exact hShell
  let s := infraredScale d.shell j
  let μ := s / N.Z (j - 1)
  obtain ⟨hμ, hμOuter⟩ := coefficientRgCausalShell_curvatureFactor_le_outer d.shell N.z N.Z
    N.Z_zero (fun k => (N.step k).2) j (fun k _ => (hScalar k).trans hηQuarter)
  have hμt : μ ≤ t := hμOuter.trans (hi.trans (min_le_right _ _))
  let G (w : Fin 2) := jetWickAdaptedRunningMultiplier d j w
    (fun q => 1 + (N.z j : ℂ) * (adaptedInfraredCutoff d j q : ℂ))
    (N.Z (j - 1)) (1 + (N.z j : ℂ)) false
  have hG : O.normalizedShells j = G := by
    rw [hActual, criticalCausalShells_eq_outer d N.z N.Z N.z_zero N.Z_zero false j]
  have hj (w : Fin 2) := hSmall i j w (N.z j) μ (hScalar j) hμ hμt
  have hSmooth (w : Fin 2) : ContDiff ℝ ∞ (G w) := by
    dsimp only [G]
    rw [jetWickAdaptedRunningMultiplier_eq_dilation]
    exact contDiff_const.mul ((hj w).1.comp (contDiff_id.const_smul _))
  have hSupport (w : Fin 2) : Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus d j :=
    jetWickAdaptedRunningMultiplier_support d j w _ _ _ false
  have hJets (w : Fin 2) : ShellRescaledGevreyJets (G w) s A T := by
    unfold ShellRescaledGevreyJets
    rw [show shellRescaledMultiplier (G w) s = criticalRescaledRunningShell d j w (N.z j) μ from
      funext (jetWickAdaptedRunningMultiplier_rescaled d j w (N.z j) (N.Z (j - 1)) false)]
    exact (hj w).2.1
  have hScale : s ≤ 1 := (infraredScale_le_dStar _ _).trans (hi.trans (min_le_left _ _))
  change SourceRGShellBounds d j κ c₁ cΓ (O.normalizedShells j) ∧
    ∀ l m : JetLeg × (ℤ × ℤ),
      ‖(sourceRGShellPairing d (O.normalizedShells j)).value l m‖ *
        jetKernelOneStepLineWeight κ s (l.2 - m.2) ≤ Cpoint * s ^ (1 + (l.1.2.order + m.1.2.order))
  rw [hG]
  exact hPair d j G (hInverse i) hScale hSmooth hSupport hJets

end TiltedIsing.Impl.RG

end
