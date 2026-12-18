-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthMassComparison
public import TiltedIsing.Impl.RG.ReferencePlanarWidthTorusComparison

/-! # Width-dependent planar uniform comparison -/

public section
open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

theorem referencePlanar_widthUniformComparison (w : ℝ) (hw : 0 < w) (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ κ > 0, ∃ ρ > 0, ∃ γ₀ > 0, ∃ K ≥ 0, ∃ d > 0, ∀ γ : ℝ, 0 ≤ γ → γ ≤ γ₀ →
      (∀ (h : ℤ) (n : ℕ), 0 ≤ h →
        referenceUV_uvNormScale h * referenceUV_uvIrrelevantJointMass (ENNReal.ofReal γ)
            (referenceUV_sourceFugacity ρ h)
            (referencePlanar_widthSteinerInputMass w h n κ (referenceUV_fermionFugacity ε h)) ≤
          ENNReal.ofReal K ∧
        referenceUV_uvNormScale h * referenceUV_uvJointMass (ENNReal.ofReal γ)
            (referenceUV_sourceFugacity ρ h)
            (referencePlanar_widthSteinerInputMass w h n κ (referenceUV_fermionFugacity ε h)) ≤
          ENNReal.ofReal (K + d)) ∧
      (∀ (h : ℤ) (n p : ℕ), 0 ≤ h →
        referencePlanar_widthNormalizedCutoffDifference w h (n + p) n κ ε ρ (ENNReal.ofReal γ) ≤
          ENNReal.ofReal (2 * (K + d) * (3 / 4 : ℝ) ^ n)) := by
  obtain ⟨κ, hκ, H⟩ := referencePlanar_widthTorusComparison w hw
  obtain ⟨ρ, hρ, γ₀, hγ₀, K, hK, d, hd, hcmp⟩ := H ε hε hsmall
  refine ⟨κ, hκ, ρ, hρ, γ₀, hγ₀, K, hK, d, hd, fun γ hγ hγγ₀ => ⟨fun h n hh => ?_,
    fun h n p hh => ?_⟩⟩
  · have hM : h + (n : ℤ) ≤ ((h + n).toNat : ℕ) := Int.self_le_toNat _
    have hT : ∀ᶠ k in atTop,
        referenceUV_uvNormScale h * referenceUV_uvIrrelevantJointMass (ENNReal.ofReal γ)
            (referenceUV_sourceFugacity ρ h)
            (referencePlanar_widthTorusInputMass w hw k (h + n).toNat h n κ
              (referenceUV_fermionFugacity ε h)) ≤ ENNReal.ofReal K ∧
        referenceUV_uvNormScale h * referenceUV_uvJointMass (ENNReal.ofReal γ)
            (referenceUV_sourceFugacity ρ h)
            (referencePlanar_widthTorusInputMass w hw k (h + n).toNat h n κ
              (referenceUV_fermionFugacity ε h)) ≤ ENNReal.ofReal (K + d) := by
      filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop w] with k hk
      letI : Fact (0 < referencePlanar_side k / w) := ⟨div_pos (referencePlanar_side_pos k) hw⟩
      letI : Fact (0 < w * (referencePlanar_side k / w)) := ⟨mul_pos hw Fact.out⟩
      have ht : 1 ≤ referencePlanar_side k / w := (one_le_div hw).2 hk
      have hs : 1 ≤ w * (referencePlanar_side k / w) := by
        rw [mul_div_cancel₀ _ (ne_of_gt hw)]
        exact referencePlanar_one_le_side k
      exact (hcmp _ Fact.out ht hs (h + n).toNat γ hγ hγγ₀).1 h n hh hM
    have hm := referencePlanar_widthSteinerInputMass_le_liminf w hw (h + n).toNat h n hh hM κ
      (referenceUV_fermionFugacity ε h) hκ.le
    have hτ : referenceUV_uvNormScale h ≠ ⊤ := ENNReal.ofReal_ne_top
    constructor
    · calc _ ≤ referenceUV_uvNormScale h * liminf (fun k =>
              referenceUV_uvIrrelevantJointMass (ENNReal.ofReal γ)
                (referenceUV_sourceFugacity ρ h)
                (referencePlanar_widthTorusInputMass w hw k (h + n).toNat h n κ
                  (referenceUV_fermionFugacity ε h))) atTop :=
            mul_le_mul' le_rfl (referencePlanar_uvIrrelevantJointMass_le_liminf _ _
              ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _ _ hm)
        _ = liminf (fun k => referenceUV_uvNormScale h *
              referenceUV_uvIrrelevantJointMass (ENNReal.ofReal γ)
                (referenceUV_sourceFugacity ρ h)
                (referencePlanar_widthTorusInputMass w hw k (h + n).toNat h n κ
                  (referenceUV_fermionFugacity ε h))) atTop :=
            (ENNReal.liminf_const_mul_of_ne_top hτ).symm
        _ ≤ _ := liminf_le_of_frequently_le' (hT.mono fun k hk => hk.1).frequently
    · calc _ ≤ referenceUV_uvNormScale h * liminf (fun k =>
              referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ h)
                (referencePlanar_widthTorusInputMass w hw k (h + n).toNat h n κ
                  (referenceUV_fermionFugacity ε h))) atTop :=
            mul_le_mul' le_rfl (referencePlanar_uvJointMass_le_liminf _ _
              ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _ _ hm)
        _ = liminf (fun k => referenceUV_uvNormScale h *
              referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ h)
                (referencePlanar_widthTorusInputMass w hw k (h + n).toNat h n κ
                  (referenceUV_fermionFugacity ε h))) atTop :=
            (ENNReal.liminf_const_mul_of_ne_top hτ).symm
        _ ≤ _ := liminf_le_of_frequently_le' (hT.mono fun k hk => hk.2).frequently
  · have hM : h + ((n + p : ℕ) : ℤ) ≤ ((h + (n + p : ℕ)).toNat : ℕ) := Int.self_le_toNat _
    have hM' : h + (n : ℤ) ≤ ((h + (n + p : ℕ)).toNat : ℕ) :=
      le_trans (by push_cast; omega) hM
    have hT : ∀ᶠ k in atTop,
        referenceUV_uvNormScale h * referenceUV_uvJointMass (ENNReal.ofReal γ)
            (referenceUV_sourceFugacity ρ h)
            (referencePlanar_widthTorusInputDifferenceMass w hw k (h + (n + p : ℕ)).toNat h (n + p) n κ
              (referenceUV_fermionFugacity ε h)) ≤
          ENNReal.ofReal (2 * (K + d) * (3 / 4 : ℝ) ^ n) := by
      filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop w] with k hk
      letI : Fact (0 < referencePlanar_side k / w) := ⟨div_pos (referencePlanar_side_pos k) hw⟩
      letI : Fact (0 < w * (referencePlanar_side k / w)) := ⟨mul_pos hw Fact.out⟩
      have ht : 1 ≤ referencePlanar_side k / w := (one_le_div hw).2 hk
      have hs : 1 ≤ w * (referencePlanar_side k / w) := by
        rw [mul_div_cancel₀ _ (ne_of_gt hw)]
        exact referencePlanar_one_le_side k
      exact (hcmp _ Fact.out ht hs (h + (n + p : ℕ)).toNat γ hγ hγγ₀).2 h n p hh hM
    have hm := referencePlanar_widthSteinerInputDifferenceMass_le_liminf w hw (h + (n + p : ℕ)).toNat h
      (n + p) n hh hM hM' κ (referenceUV_fermionFugacity ε h) hκ.le
    have hτ : referenceUV_uvNormScale h ≠ ⊤ := ENNReal.ofReal_ne_top
    unfold referencePlanar_widthNormalizedCutoffDifference
    calc _ ≤ referenceUV_uvNormScale h * liminf (fun k =>
            referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ h)
              (referencePlanar_widthTorusInputDifferenceMass w hw k (h + (n + p : ℕ)).toNat h (n + p) n κ
                (referenceUV_fermionFugacity ε h))) atTop :=
          mul_le_mul' le_rfl (referencePlanar_uvJointMass_le_liminf _ _
            ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _ _ hm)
      _ = liminf (fun k => referenceUV_uvNormScale h *
            referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ h)
              (referencePlanar_widthTorusInputDifferenceMass w hw k (h + (n + p : ℕ)).toNat h (n + p) n κ
                (referenceUV_fermionFugacity ε h))) atTop :=
          (ENNReal.liminf_const_mul_of_ne_top hτ).symm
      _ ≤ _ := liminf_le_of_frequently_le' hT.frequently

end TiltedIsing.Impl.RG
