-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopFreeSmoothed
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopBubbleFixedExponent
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopFreeGain
import TiltedIsing.Impl.Reference.NativeUVInputC3TopFreeCutoff
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import Mathlib.Tactic

/-! # The actual free coefficient supplies the compact-width cutoff budget -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The signed zeroth-order scalar difference, after convolving with
the Gaussian, has the uniform upper-cutoff gain in the proof of Lemma 5.49 [`lem:gaussian-uv-input`].
Both source colors and both transported top dilations share the same
positive weight and bound. -/
theorem nativeUVC3TopSmoothedScalarCoefficient_free_cutoff_of_exponent
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Set.Ioi 0)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hf : κ ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le false).choose)
    (ht : κ ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le true).choose) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (width : ℝ) (hw : width ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L),
      1 ≤ L → ∀ (t t' : NativeUVC3TopDilation) (h M M' : ℕ), h ≤ M → M ≤ M' →
      ∀ (χ : Fin 2 → Bool) (j : Fin 0 ⊕ Fin 2)
        (hv : Continuous (nativeUVTorusPotential L width hL (hpos hw))),
      let α : Fin 0 → Bool × Bool := Fin.elim0
      let U t n := nativeUVC3TopCoefficient L width hL (hpos hw) t h n 0 χ α j
      nativeUVC3TopSmoothedScalarMass L κ (nativeUVTorusPotential L width hL (hpos hw)) hv
        (U t' M' - U t M) ≤ ENNReal.ofReal (C * (1/4 : ℝ)^M) := by
  obtain ⟨C₀, hC₀, H₀⟩ := nativeUVC3TopBubbleDifference_smoothed_le_of_exponent K hK hpos false κ hκ hf
  obtain ⟨C₁, hC₁, H₁⟩ := nativeUVC3TopBubbleDifference_smoothed_le_of_exponent K hK hpos true κ hκ ht
  refine ⟨C₀+C₁, add_pos hC₀ hC₁, ?_⟩
  intro width hw L _ hL hside t t' h M M' hh hMM' χ j hv α U
  let v := nativeUVTorusPotential L width hL (hpos hw)
  obtain ⟨_, _, _, _, _, _, ha⟩ := nativeUVTorusPotential_uniformBounds width 0 (hpos hw) le_rfl
  have hev := (ha L hL hside).even
  have hZ := nativeUVC3TopSmoothedScalarCoefficient_free_difference_le L width hL (hpos hw)
    t' t h M' M (by omega) (by omega) hv hev κ χ j
  refine hZ.trans ?_
  let B := nativeUVC3TopBubble L hL t h M (χ 0)
  let B' := nativeUVC3TopBubble L hL t' h M' (χ 0)
  let G := referenceUV_smoothBubble L v (B' - B)
  have hG (z : ReferenceUVSquareTorus L) :
      referenceUV_smoothBubble L v B' z - referenceUV_smoothBubble L v B z = G z := by
    let V (x : ℝ × ℝ) := v (z-referenceUV_toSquareTorus L x)
    have hto : Continuous (referenceUV_toSquareTorus L) :=
      ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
        ((AddCircle.continuous_mk' L).comp continuous_snd)
    have hV : Continuous V := hv.comp (continuous_const.sub hto)
    have hB : Continuous B := nativeUVC3TopBubble_continuous L hL t h M (χ 0)
    have hB' : Continuous B' := nativeUVC3TopBubble_continuous L hL t' h M' (χ 0)
    let E := Metric.closedBall (0 : ℝ × ℝ) (L/2)
    have hi : IntegrableOn (fun x => B x * V x) E :=
      (hB.mul hV).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hi' : IntegrableOn (fun x => B' x * V x) E :=
      (hB'.mul hV).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    change (∫ x in E, B' x * V x) - (∫ x in E, B x * V x) = ∫ x in E, (B' x-B x) * V x
    simp_rw [sub_mul]
    exact (integral_sub hi' hi).symm
  have hmono (k : ℝ) (hk : κ ≤ k) :
      (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z * ‖G z‖ₑ) ≤
        ∫⁻ z, referenceUV_torusScalarEdgeWeight L k z * ‖G z‖ₑ := by
    apply lintegral_mono
    intro z
    apply mul_le_mul' _ le_rfl
    unfold referenceUV_torusScalarEdgeWeight referenceUV_edgeWeight
    gcongr
  change (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
      ‖referenceUV_smoothBubble L v B' z - referenceUV_smoothBubble L v B z‖ₑ) ≤ _
  simp_rw [hG]
  cases hχ : χ 0 with
  | false =>
    refine (hmono κ le_rfl).trans ?_
    have H := H₀ width hw L hL t t' h M M' hside hh hMM'
    have he : (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z * ‖G z‖ₑ) ≤
        ENNReal.ofReal (C₀ * (1/4 : ℝ)^M) := by
      simpa only [G, B, B', hχ, v] using H
    exact he.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_add_of_nonneg_right hC₁.le))
  | true =>
    refine (hmono κ le_rfl).trans ?_
    have H := H₁ width hw L hL t t' h M M' hside hh hMM'
    have he : (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z * ‖G z‖ₑ) ≤
        ENNReal.ofReal (C₁ * (1/4 : ℝ)^M) := by
      simpa only [G, B, B', hχ, v] using H
    exact he.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_add_of_nonneg_left hC₀.le))

/-- The actual smoothed free coefficient itself is bounded by the same
compact-width constants, with the lower scale in the exponent. -/
theorem nativeUVC3TopSmoothedScalarCoefficient_free_bound_of_exponent
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Set.Ioi 0)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hf : κ ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le false).choose)
    (ht : κ ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le true).choose) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (width : ℝ) (hw : width ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L),
      1 ≤ L → ∀ (t : NativeUVC3TopDilation) (h M : ℕ), h ≤ M →
      ∀ (χ : Fin 2 → Bool) (j : Fin 0 ⊕ Fin 2)
        (hv : Continuous (nativeUVTorusPotential L width hL (hpos hw))),
      let α : Fin 0 → Bool × Bool := Fin.elim0
      nativeUVC3TopSmoothedScalarMass L κ (nativeUVTorusPotential L width hL (hpos hw)) hv
        (nativeUVC3TopCoefficient L width hL (hpos hw) t h M 0 χ α j) ≤
        ENNReal.ofReal (C * (1/4 : ℝ)^h) := by
  obtain ⟨C, hC, H⟩ := nativeUVC3TopSmoothedScalarCoefficient_free_cutoff_of_exponent K hK hpos κ hκ hf ht
  refine ⟨C, hC, ?_⟩
  intro width hw L _ hL hside t h M hh χ j hv α
  let v := nativeUVTorusPotential L width hL (hpos hw)
  let t₀ : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let U t n := nativeUVC3TopCoefficient L width hL (hpos hw) t h n 0 χ α j
  letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
  let S := referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v)
  obtain ⟨_, _, _, _, _, _, ha⟩ := nativeUVTorusPotential_uniformBounds width 0 (hpos hw) le_rfl
  have hev := (ha L hL hside).even
  have hzero : S (U t₀ h) = 0 := by
    have Hz := nativeUVC3TopSmoothedScalarCoefficient_free_eq L width hL (hpos hw)
      t₀ h h (by omega) hv hev χ j
    change S (U t₀ h) = _ at Hz
    rw [Hz]
    have hB : nativeUVC3TopBubble L hL t₀ h h (χ 0) = 0 :=
      topUnit_at_start_eq_zero L hL h (χ 0)
    simp [hB, referenceUV_smoothBubble]
    exact withDensityᵥ_zero
  have hfree := H width hw L hL hside t₀ t h h M le_rfl hh χ j hv
  change (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(S (U t M-U t₀ h)).variation) ≤ _ at hfree
  rw [map_sub, hzero, sub_zero] at hfree
  exact hfree

end TiltedIsing.Impl.Reference
