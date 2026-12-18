-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledUniformSmallOuterShells
import TiltedIsing.Impl.RG.CoefficientRgScaledRemainderJets
import TiltedIsing.Impl.RG.CoefficientRgScaledDressedSymbol
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformWitness
import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedFixedSpatial
import TiltedIsing.Impl.RG.CoefficientRgSmallOuterShellJets
import Mathlib.Tactic

/-! # Common jets of the normalized multiplier at the sampled member -/

public section

namespace TiltedIsing.Impl.RG

open Dimers
open scoped ContDiff

/-- Choose the rescaled Gevrey constants before a family of adapted charts.
Shrinking the common outer scale keeps the entire physical causal history
in the uniform curvature regime (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
private theorem causalShells_uniformJets_of_scaledDerivatives
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData) (χ : ℝ × ℝ → ℝ)
    (hχ : IsGevreyTwo χ) (hprofile : ∀ i, (D i).shell.chi = χ)
    {M I B R : ℝ} (hM : 0 < M) (hI : 0 < I) (hB : 0 < B) (hR : 0 < R)
    (hmap : ∀ i, ‖(D i).A.toContinuousLinearMap‖ ≤ M)
    (hinv : ∀ i, ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hjets : ∀ i n q, ‖iteratedFDeriv ℝ (n + 2) (D i).shell.D q‖ ≤
      B * (R / (D i).shell.dStar.val) ^ n * (Nat.factorial (n + 2) : ℝ) ^ 2) :
    ∃ a S A T : ℝ, 0 < a ∧ 0 < S ∧ 0 < A ∧ 0 < T ∧
      ∀ i, (D i).shell.dStar.val ≤ S → ∀ (z Z : ℕ → ℝ), z 0 = 0 → Z 0 = 1 →
        (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
        ∀ j, (∀ k ≤ j, |z k| ≤ a) → ∀ w : Fin 2,
          let d := D i
          let g := criticalCausalShells (criticalHalfCutoff d)
            (criticalMatchingShell (criticalHalfCutoff d) (adaptedInfraredCutoff d 0) false)
            z Z false j w
          ContDiff ℝ ∞ g ∧ Function.support g ⊆ adaptedInfraredMomentumAnnulus d j ∧
            ShellRescaledGevreyJets g (infraredScale d.shell j) A T := by
  obtain ⟨E, Q, hE, hQ, hjet⟩ := coefficientRgRescaledRemainder_uniform_of_scaledHigherDerivatives
    (fun i => (D i).shell) hB hR (by positivity : 0 ≤ 2 * max I 1) hjets
  obtain ⟨a, S, A, T, ha, haq, hS, hA, hT, hsmall⟩ :=
    coefficientRgSmallOuterShell_uniformJets D χ hχ hprofile hM hI hE hQ hmap hinv hjet
  refine ⟨a, S, A, T, ha, hS, hA, hT, ?_⟩
  intro i hi z Z hz₀ hZ₀ hstep j hz w d g
  let μ := infraredScale d.shell j / Z (j - 1)
  obtain ⟨hμ, hμs⟩ := coefficientRgCausalShell_curvatureFactor_le_outer d.shell z Z hZ₀
    hstep j (fun k hk => (hz k hk).trans haq)
  have hj := hsmall i j w (z j) μ (hz j le_rfl) hμ (hμs.trans hi)
  dsimp only [g]
  rw [criticalCausalShells_eq_outer d z Z hz₀ hZ₀ false j]
  let G := jetWickAdaptedRunningMultiplier d j w
    (fun q => 1 + (z j : ℂ) * (adaptedInfraredCutoff d j q : ℂ)) (Z (j - 1)) (1 + (z j : ℂ)) false
  change ContDiff ℝ ∞ G ∧ Function.support G ⊆ adaptedInfraredMomentumAnnulus d j ∧ _
  refine ⟨?_, jetWickAdaptedRunningMultiplier_support d j w _ _ _ false, ?_⟩
  · dsimp only [G]
    rw [jetWickAdaptedRunningMultiplier_eq_dilation]
    exact contDiff_const.mul (hj.1.comp (contDiff_id.const_smul _))
  · unfold ShellRescaledGevreyJets
    rw [show shellRescaledMultiplier G (infraredScale d.shell j) =
        criticalRescaledRunningShell d j w (z j) μ from
      funext (jetWickAdaptedRunningMultiplier_rescaled d j w (z j) (Z (j - 1)) false)]
    exact hj.2.1

set_option backward.isDefEq.respectTransparency false in
/-- The moving support constant bounds the chart and the rescaled Gevrey
jets of the normalized physical shell uniformly, including as the outer
scale shrinks. The cutoff also gives room for the retained low tests
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledPhysicalCausalJets_uniform_of_supportBound (B : ℝ) (hB : 0 < B) :
    ∃ I M η S A T : ℝ, 0 < I ∧ 0 < M ∧ 0 < η ∧ 0 < S ∧
      0 < A ∧ 0 < T ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
        F.source.chart = kasteleynFamilyChart w →
        firstStepFamilyMovingSupportConstant F.source ≤ B → F.s₀.val ≤ S →
        ∀ (y : DressedSourceParameter F.s₀.val F.bStar) (D : AdaptedInfraredCutoffData),
          S2PhysicalChart F y D →
          ‖D.A.symm.toContinuousLinearMap‖ ≤ I ∧ ‖D.A.toContinuousLinearMap‖ ≤ M ∧
          (D.shell.dStar : ℝ) ≤ 1 ∧ (16 * I) * (D.shell.dStar : ℝ) ≤ Real.pi ∧
          ∀ (z Z : ℕ → ℝ), z 0 = 0 → Z 0 = 1 →
            (∀ j, Z (j + 1) = Z j * (1 + z (j + 1))) →
            ∀ j, (∀ k ≤ j, |z k| ≤ η) → ∀ w : Fin 2,
              let dh := criticalHalfCutoff D
              let χ₀ := adaptedInfraredCutoff D 0
              let g := criticalCausalShells dh (criticalMatchingShell dh χ₀ false) z Z false j w
              ContDiff ℝ ∞ g ∧ Function.support g ⊆ adaptedInfraredMomentumAnnulus D j ∧
                ShellRescaledGevreyJets g (infraredScale D.shell j) A T := by
  let I := 8 * B
  let M := 2 * B
  let T := min 1 (Real.pi / (16 * I))
  have hI : 0 < I := by dsimp [I]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hT : 0 < T := lt_min one_pos (div_pos Real.pi_pos (by positivity))
  let Index := {i : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
    i.2.1.source.chart = kasteleynFamilyChart i.1 ∧
    firstStepFamilyMovingSupportConstant i.2.1.source ≤ B ∧ i.2.1.s₀.val ≤ T ∧
    S2PhysicalChart i.2.1 i.2.2.1 i.2.2.2}
  let P (i : Index) := sourceFastSetup i.val.2.1 i.val.2.2.1
  let D (i : Index) := i.val.2.2.2
  have hPhysical (i : Index) : S2PhysicalChart i.val.2.1 i.val.2.2.1 (D i) :=
    i.property.2.2.2
  have hchart (i : Index) : (D i).A =
      dressedSourceAdaptedCoordinateEquiv i.val.2.1.toSmall i.val.2.2.1 := by
    apply ContinuousLinearEquiv.ext
    funext q
    rw [(hPhysical i).2.2.2.2.1 q]
    change physicalDispersionCoordinateMap
        (dressedDispersionSourceFamilySetup i.val.2.1.toSmall.toSourceFamily
          (i.val.2.1.toSmall.sourceParameter i.val.2.2.1)) q =
      dressedSourceAdaptedCoordinateMap i.val.2.1.toSmall i.val.2.2.1 q
    rw [show i.val.2.1.toSmall.sourceParameter i.val.2.2.1 = i.val.2.2.1 from Subtype.ext rfl]
    simp [physicalDispersionCoordinateMap, dressedSourceAdaptedCoordinateMap,
      physicalDispersionLinearPlusCLM_apply]
  have hmatrix (i : Index) : (dressedSourceChartControl i.val.2.1.source).matrixBound ≤ B :=
    (le_add_of_nonneg_right (dressedSourcePointEstimate i.val.2.1.source).pointBound_pos.le).trans
      i.property.2.1
  have hforward (i : Index) : ‖(D i).A.toContinuousLinearMap‖ ≤ M := by
    rw [hchart i]
    exact (i.val.2.1.toSmall.adaptedCoordinateEquiv_norm_le i.val.2.2.1).trans
      (mul_le_mul_of_nonneg_left (hmatrix i) (by norm_num))
  have hinverse (i : Index) : ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I := by
    rw [hchart i]
    refine (dressedSourceAdaptedCoordinateEquiv_inverse_norm_le _ _).trans ?_
    rw [dressedSourceAdaptedLinearLowerConstant, inv_inv]
    change 2 * (4 * (dressedSourceChartControl i.val.2.1.source).matrixBound) ≤ 8 * B
    linarith only [hmatrix i]
  have hprofile (i : Index) : (P i).chi = honeycombShellCutoff := by
    change i.val.2.1.source.chart.chi = _
    rw [i.property.1]
    rfl
  have hbare (i : Index) : (P i).mu = kasteleynSymbol i.val.1 := by
    funext q
    change i.val.2.1.source.chart.D.μ (physicalPlaneToComplex q) = _
    simpa only [i.property.1, kasteleynFamilyChart] using kasteleynBareDispersion_plane i.val.1 q
  have hsmall (i : Index) : (P i).s0.val ≤ 1 ∧ 4 * I * (P i).s0.val < Real.pi := by
    have ht : (P i).s0.val ≤ Real.pi / (16 * I) :=
      i.property.2.2.1.trans (min_le_right _ _)
    refine ⟨i.property.2.2.1.trans (min_le_left _ _), ?_⟩
    linarith [(le_div_iff₀ (by positivity : 0 < 16 * I)).mp ht, Real.pi_pos]
  have hparam (i : Index) : physicalChartParameterNorm (P i).y ≤ (P i).s0.val := by
    change physicalChartParameterNorm i.val.2.2.1.val ≤ i.val.2.1.s₀.val
    exact i.val.2.2.1.property.trans (mul_le_of_le_one_left i.val.2.1.s₀.property.le
      (i.val.2.1.bStar_small.trans (dressedSourceFastScale_spec i.val.2.1.source).2.2.2.2))
  obtain ⟨Bμ, Rμ, hBμ, hRμ, jets⟩ := kasteleynSymbol_gevrey_uniform
  obtain ⟨E, R, hE, hR, hjets⟩ := coefficientRgDressedSymbol_scaledHigherDerivatives P
    honeycombShellCutoff honeycombShellCutoff_gevreyTwo
    (fun q hq => honeycombShellCutoff_zero q hq.le) hprofile (fun i => (D i).A)
    hM hI hBμ hRμ hforward hinverse
    (fun i => i.val.2.1.source.bareMomentumGevreyTwo.1)
    (fun i n q => by rw [hbare i]; exact jets i.val.1 n q)
    (fun i q => ((hPhysical i).2.2.2.2.1 q).symm) hsmall hparam
  obtain ⟨η, S, A, T₁, hη, hS, hA, hT₁, hshell⟩ :=
    causalShells_uniformJets_of_scaledDerivatives D
      honeycombShellCutoff honeycombShellCutoff_gevreyTwo
      (fun i => (funext (hPhysical i).2.2.2.2.2).trans (hprofile i))
      hM hI hE hR hforward hinverse (fun i n q => by
        rw [show (D i).shell.D = _ from funext (hPhysical i).2.2.1,
          show (D i).shell.dStar = i.val.2.1.s₀ from (hPhysical i).1]
        exact hjets i n q)
  refine ⟨I, M, η, min T S, A, T₁, hI, hM, hη, lt_min hT hS, hA, hT₁, ?_⟩
  intro w F hw hF hScale y D' hD
  let i : Index := ⟨⟨w, F, y, D'⟩, hw, hF, hScale.trans (min_le_left _ _), hD⟩
  have hOuter : (D'.shell.dStar : ℝ) ≤ T := by
    rw [hD.1]
    exact i.property.2.2.1
  refine ⟨hinverse i, hforward i, hOuter.trans (min_le_left _ _), ?_, ?_⟩
  · have h := (le_div_iff₀ (by positivity : 0 < 16 * I)).mp (hOuter.trans (min_le_right _ _))
    rwa [mul_comm] at h
  intro z Z hz hZ hrec j hratio v
  have hDScale : (D i).shell.dStar.val ≤ S := by
    change D'.shell.dStar.val ≤ S
    rw [hD.1]
    exact hScale.trans (min_le_right _ _)
  exact hshell i hDScale z Z hz hZ hrec j hratio v

end TiltedIsing.Impl.RG
