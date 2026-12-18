-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthCompactPotential
public import TiltedIsing.Impl.RG.ReferencePlanarWidthUniformFixedExponent
import Mathlib.Tactic

/-! # Uniform UV bounds before choosing a Gaussian width -/

public section

open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The all-order torus bounds hold uniformly in the side and throughout the
same positive Gaussian width interval. -/
theorem referencePlanar_widthTorusComparison_Icc (lo hi : ℝ) (hlo : 0 < lo) (hih : lo ≤ hi) :
    ∃ κ > 0, ∀ (ε : ℝ), 0 < ε → Real.sqrt 1000 * ε ≤ 1 / 64 →
    ∃ ρ > 0, ∃ γ₀ > 0, ∃ K ≥ 0, ∃ d > 0,
      ∀ (w : ℝ) (hw : 0 < w), lo ≤ w → w ≤ hi →
      ∀ (T : ℝ) [Fact (0 < T)] [Fact (0 < w * T)] (hT : 0 < T),
        1 ≤ T → 1 ≤ w * T → ∀ (M : ℕ) (γ : ℝ), 0 ≤ γ → γ ≤ γ₀ →
        (∀ (h : ℤ) (n : ℕ), 0 ≤ h → h + (n : ℤ) ≤ M →
          let m := referenceUV_torusSteinerInputMass (w * T) (Fact.out : 0 < w * T)
            (referencePlanar_widthTorusPotential T w hT hw) M h n κ
              (referenceUV_fermionFugacity ε h)
          let ζ := referenceUV_sourceFugacity ρ h
          let τ := referenceUV_uvNormScale h
          τ * referenceUV_uvIrrelevantJointMass (ENNReal.ofReal γ) ζ m ≤ ENNReal.ofReal K ∧
          τ * referenceUV_uvJointMass (ENNReal.ofReal γ) ζ m ≤ ENNReal.ofReal (K + d)) ∧
        (∀ (h : ℤ) (n p : ℕ), 0 ≤ h → h + ((n + p : ℕ) : ℤ) ≤ M →
          referenceUV_torusNormalizedCutoffDifference (w * T) (Fact.out : 0 < w * T) M h
            (n + p) n (referencePlanar_widthTorusPotential T w hT hw) κ ε ρ
              (ENNReal.ofReal γ) ≤ ENNReal.ofReal (2 * (K + d) * (3 / 4 : ℝ)^n)) := by
  obtain ⟨κ, hκ, Hκ⟩ := referencePlanar_torusComparison_fixedExponent
  obtain ⟨vInf, v₁, v₂, hInf, h₁, h₂, hv⟩ :=
    referencePlanar_widthTorusPotential_bounds_Icc lo hi κ hlo hih hκ.le
  refine ⟨κ, hκ, ?_⟩
  intro ε hε hsmall
  obtain ⟨ρ, hρ, C, hC, A, hA, hs, hb, H⟩ := Hκ ε hε hsmall
  obtain ⟨γ₀, hγ₀, K, hK, d, hd, _, H⟩ := H vInf v₁ v₂ hInf h₁ h₂
  refine ⟨ρ, hρ, γ₀, hγ₀, K, hK, d, hd, ?_⟩
  intro w hw hlw hwh T _ _ hT hT₁ hside M γ hγ hγ₀'
  exact H (w * T) Fact.out hside M _ (hv w hw hlw hwh T hT hT₁) γ hγ hγ₀'

/-- The planar bounds use the torus estimates with the same common radius. -/
theorem referencePlanar_widthUniformComparison_Icc (lo hi : ℝ) (hlo : 0 < lo) (hih : lo ≤ hi) :
    ∃ κ > 0, ∀ (ε : ℝ), 0 < ε → Real.sqrt 1000 * ε ≤ 1 / 64 →
    ∃ ρ > 0, ∃ γ₀ > 0, ∃ K ≥ 0, ∃ d > 0,
    ∀ (w : ℝ) (hw : 0 < w), lo ≤ w → w ≤ hi → ∀ γ : ℝ, 0 ≤ γ → γ ≤ γ₀ →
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
  obtain ⟨κ, hκ, H⟩ := referencePlanar_widthTorusComparison_Icc lo hi hlo hih
  refine ⟨κ, hκ, ?_⟩
  intro ε hε hsmall
  obtain ⟨ρ, hρ, γ₀, hγ₀, K, hK, d, hd, hcmp⟩ := H ε hε hsmall
  refine ⟨ρ, hρ, γ₀, hγ₀, K, hK, d, hd, fun w hw hlw hwh γ hγ hγγ₀ => ⟨fun h n hh => ?_,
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
      exact (hcmp w hw hlw hwh _ Fact.out ht hs (h + n).toNat γ hγ hγγ₀).1 h n hh hM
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
      exact (hcmp w hw hlw hwh _ Fact.out ht hs (h + (n + p : ℕ)).toNat γ hγ hγγ₀).2 h n p hh hM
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

/-- The planar endpoint mass and successive cutoff difference on the common disc. -/
theorem referencePlanar_widthEndpoint_jointBounds_Icc (lo hi : ℝ) (hlo : 0 < lo) (hih : lo ≤ hi) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (ε : ℝ), 0 < ε →
      Real.sqrt 1000 * ε ≤ 1 / 64 →
    ∃ ρ γ : ℝ, ∃ B : ℝ≥0∞,
      0 < ρ ∧ 0 < γ ∧ B ≠ ⊤ ∧
      ∀ (width : ℝ) (hwidth : 0 < width), lo ≤ width → width ≤ hi →
      (∀ N : ℕ, referenceUV_uvNormScale 0 *
        referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ 0)
          (referencePlanar_widthSteinerInputMass width 0 N κ (referenceUV_fermionFugacity ε 0)) ≤ B) ∧
      (∀ N : ℕ, referencePlanar_widthNormalizedCutoffDifference width 0 (N + 1) N κ ε ρ
        (ENNReal.ofReal γ) ≤ 2 * B * (3 / 4 : ℝ≥0∞) ^ N) := by
  obtain ⟨κ, hκ, Hκ⟩ := referencePlanar_widthUniformComparison_Icc lo hi hlo hih
  refine ⟨κ, hκ, ?_⟩
  intro ε hε hsmall
  obtain ⟨ρ, hρ, γ₀, hγ₀, K, hK, d, hd, H⟩ := Hκ ε hε hsmall
  let γ := γ₀ / 2
  let B := ENNReal.ofReal (K + d)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγle : γ ≤ γ₀ := by dsimp [γ]; linarith
  refine ⟨ρ, γ, B, hρ, hγ, ENNReal.ofReal_ne_top, ?_⟩
  intro width hwidth hlow hupp
  obtain ⟨habs, hdiff⟩ := H width hwidth hlow hupp γ hγ.le hγle
  refine ⟨?_, ?_⟩
  · intro N
    exact (habs 0 N le_rfl).2
  · intro N
    refine (hdiff 0 N 1 le_rfl).trans_eq ?_
    dsimp [B]
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * (K + d)),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2), ENNReal.ofReal_pow]
    · norm_num [ENNReal.ofReal_div_of_pos]
    · positivity

end TiltedIsing.Impl.RG
