-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputVacuumShell
public import TiltedIsing.Impl.RG.ReferenceUVTorusTheoremOne
import TiltedIsing.Impl.Reference.GMT20UVSmallPeriodPotential
import Mathlib.Tactic

/-! # Uniform native Gaussian scale bounds -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem cast_potentialBounds
    (w T L : ℝ) [Fact (0 < T)] [Fact (0 < w*T)] [Fact (0 < L)]
    (hw : 0 < w) (hT : 0 < T) (e : w*T = L) (κ A B D : ℝ)
    (H : ReferenceUVTorusPotentialBounds (w*T) κ A B D
      (referencePlanar_widthTorusPotential T w hT hw)) :
    ReferenceUVTorusPotentialBounds L κ A B D
      (fun z => referencePlanar_widthTorusPotential T w hT hw
        (cast (congrArg ReferenceUVSquareTorus e.symm) z)) := by
  subst L
  exact H

private theorem potentialBounds_mono {L κ A B D A' B' D' : ℝ} [Fact (0 < L)]
    {v : ReferenceUVSquareTorus L → ℂ} (H : ReferenceUVTorusPotentialBounds L κ A B D v)
    (hA : A ≤ A') (hB : B ≤ B') (hD : D ≤ D') :
    ReferenceUVTorusPotentialBounds L κ A' B' D' v := by
  obtain ⟨hv, he, hsup, hvar, hc, F, hm, hF, hnorm⟩ := H
  exact ⟨hv, he, fun z => (hsup z).trans hA, hvar.trans (ENNReal.ofReal_le_ofReal hB),
    hc, F, hm, hF, hnorm.trans (ENNReal.ofReal_le_ofReal hD)⟩

/-- Uniform Gaussian budgets at all periods used by the native UV input,
including when the width exceeds the side. -/
theorem nativeUVTorusPotential_uniformBounds (w κ : ℝ) (hw : 0 < w) (hκ : 0 ≤ κ) :
    ∃ A B D : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ D ∧
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
        ReferenceUVTorusPotentialBounds L κ A B D (nativeUVTorusPotential L w hL hw) := by
  obtain ⟨A₁, B₁, D₁, hA₁, hB₁, hD₁, H₁⟩ := referencePlanar_widthTorusPotential_bounds w κ hw hκ
  obtain ⟨A₂, B₂, D₂, hA₂, hB₂, hD₂, H₂⟩ := gmt20_widthTorusPotential_bounds_small w κ hw hκ
  refine ⟨max A₁ A₂, max B₁ B₂, max D₁ D₂, hA₁.trans (le_max_left _ _),
    hB₁.trans (le_max_left _ _), hD₁.trans (le_max_left _ _), ?_⟩
  intro L _ hL hside
  let T := L / w
  have hT : 0 < T := div_pos hL hw
  haveI periodT : Fact (0 < T) := ⟨hT⟩
  haveI periodScaled : Fact (0 < w*T) := ⟨mul_pos hw hT⟩
  have he : w*T = L := mul_div_cancel₀ _ hw.ne'
  refine cast_potentialBounds w T L hw hT he κ _ _ _ ?_
  rcases le_total 1 T with h | h
  · exact potentialBounds_mono (H₁ T hT h) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
  · exact potentialBounds_mono (H₂ T hT (he.symm ▸ hside) h)
      (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

/-- The cancellation and Hessian estimate of the proof of Lemma 5.49 [`lem:gaussian-uv-input`], with a
uniform constant for the native Gaussian and the same upper Fourier
carrier on both sides of the free bubble difference. -/
theorem nativeUVInput_smoothedBubble_difference (w : ℝ) (hw : 0 < w) :
    ∃ κ > 0, ∃ K ≥ 0,
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L → ∀ (M : ℕ) (h : ℤ) (n p : ℕ),
        0 ≤ h → h + ((n+p : ℕ) : ℤ) ≤ M → ∀ c,
        let v := nativeUVTorusPotential L w hL hw
        (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
          ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h (n+p) c) z -
            referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h n c) z‖ₑ) ≤
          ENNReal.ofReal K * referenceUV_uvNormScale (h + (n : ℤ)) := by
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    dsimp [ε]
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨κ, hκ, _, _, _, _, A, hA, _, hBubble, _⟩ := referenceUV_torusUniformComparison ε hε hsmall
  obtain ⟨vInf, v₁, v₂, _, _, hv₂, hv⟩ := nativeUVTorusPotential_uniformBounds w κ hw hκ.le
  exact ⟨κ, hκ, v₂*A, mul_nonneg hv₂ hA.le, fun L _ hL hs M h n p hh hM c =>
    hBubble L hL hs M h n p hh hM _ vInf v₁ v₂ (hv L hL hs) c⟩

/-- The scale induction of the proof of Lemma 5.49 [`lem:gaussian-uv-input`] in the Steiner majorant.
The same radii also give the comparison of two upper cutoffs on their
common carrier, with decay `(3/4)^n`. -/
theorem nativeUVInput_scaleComparison
    (w : ℝ) (hw : 0 < w) (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ κ > 0, ∃ b > 0, ∃ γ₀ > 0, ∃ K ≥ 0, ∃ d > 0,
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L → ∀ (M : ℕ) (γ : ℝ), 0 ≤ γ → γ ≤ γ₀ →
        let v := nativeUVTorusPotential L w hL hw
        let g := ENNReal.ofReal γ
        (∀ (h : ℤ) (n : ℕ), 0 ≤ h → h+(n : ℤ) ≤ M →
          let mass := referenceUV_torusSteinerInputMass L hL v M h n κ
            (referenceUV_fermionFugacity ε h)
          let ζ := referenceUV_sourceFugacity b h
          let τ := referenceUV_uvNormScale h
          τ * referenceUV_uvIrrelevantJointMass g ζ mass ≤ ENNReal.ofReal K ∧
            τ * referenceUV_uvJointMass g ζ mass ≤ ENNReal.ofReal (K+d)) ∧
        (∀ (h : ℤ) (n p : ℕ), 0 ≤ h → h+((n+p : ℕ) : ℤ) ≤ M →
          referenceUV_torusNormalizedCutoffDifference L hL M h (n+p) n v κ ε b g ≤
            ENNReal.ofReal (2*(K+d)*(3/4 : ℝ)^n)) := by
  obtain ⟨κ, hκ, b, hb, _, _, _, _, _, _, H⟩ := referenceUV_torusUniformComparison ε hε hsmall
  obtain ⟨vInf, v₁, v₂, hvInf, hv₁, hv₂, hv⟩ := nativeUVTorusPotential_uniformBounds w κ hw hκ.le
  obtain ⟨γ₀, hγ₀, K, hK, d, hd, _, hcmp⟩ := H vInf v₁ v₂ hvInf hv₁ hv₂
  exact ⟨κ, hκ, b, hb, γ₀, hγ₀, K, hK, d, hd, fun L _ hL hs M γ hγ hγle =>
    hcmp L hL hs M _ (hv L hL hs) γ hγ hγle⟩

end TiltedIsing.Impl.Reference
