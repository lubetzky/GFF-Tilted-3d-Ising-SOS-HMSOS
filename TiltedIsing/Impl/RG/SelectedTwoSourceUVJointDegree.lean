-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformMass
import TiltedIsing.Impl.Reference.NativeUVInputTreeWeightComparison

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The finite two-source UV words pinned at the first field have a
joint degree and bare-order budget. This is the (q=2) slice of the
full positive-field norm, with the width-uniform source fugacity paid
before choosing the period, degree, or upper dilation. -/
theorem nativeUVC3Top_twoSourcePositive_jointDegree_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a) :
    ∃ κ > 0, ∃ γ > 0, ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ (w : K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (t : NativeUVC3TopDilation) (M : ℕ),
        (∑' r : ℕ, ENNReal.ofReal γ ^ r * ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
          ENNReal.ofReal (a^f) * ∑ χ : Fin 2 → Bool, ∑ α : Fin f → Bool × Bool,
            ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂
              (nativeUVC3TopCoefficient L w hL (hpos w.property) t 0 M r χ α
                (.inl ⟨0, by omega⟩)).variation
          else 0) ≤ A := by
  classical
  let ε : ℝ := min a⁻¹ (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  have haε : a ≤ ε⁻¹ := (le_inv_comm₀ ha hε).mpr (min_le_left _ _)
  obtain ⟨κ, hκ, ρ, hρ, γ, hγ, N, _, H⟩ :=
    nativeUVC3Top_uniformComparison_on_compact K hK hpos ε hε hsmall
  let p := (ENNReal.ofReal ρ)^2
  have hp : p ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hρ).ne'
  have hptop : p ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  refine ⟨κ, hκ, γ, hγ, p⁻¹*ENNReal.ofReal N,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hp) ENNReal.ofReal_ne_top, ?_⟩
  intro w L _ hL hside t M
  have hUV := ((H γ hγ.le le_rfl w w.property L hL hside).1 t M 0 (Nat.zero_le M)).2
  simp only [Nat.cast_zero] at hUV
  have h₀ : referenceUV_uvNormScale 0 = 1 := by simp [referenceUV_uvNormScale]
  have hζ : referenceUV_sourceFugacity ρ 0 = ENNReal.ofReal ρ := by simp [referenceUV_sourceFugacity]
  have hF : referenceUV_fermionFugacity ε 0 = ε⁻¹ := by simp [referenceUV_fermionFugacity]
  rw [h₀, one_mul, hζ, hF, referenceUV_uvJointMass] at hUV
  suffices h : p * _ ≤ ENNReal.ofReal N by
    have hscaled := mul_le_mul' (le_rfl (a := p⁻¹)) h
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hp hptop, one_mul] at hscaled
  rw [← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun r => ?_).trans hUV
  refine le_trans ?_ (ENNReal.le_tsum 2)
  rw [← mul_assoc, mul_comm p (ENNReal.ofReal γ ^ r), ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro f
  apply mul_le_mul' le_rfl
  by_cases hf : 2 ≤ f ∧ Even f
  · unfold nativeUVC3TopSteinerInputMass
    simp only [dite_eq_left hf]
    have hpin : (finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (f+2)) : Fin f ⊕ Fin 2) =
        .inl ⟨0, by omega⟩ := by
      apply finSumFinEquiv.injective
      simp
    simp only [hpin]
    apply mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le haε f))
    refine Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ => ?_
    haveI : Nonempty (Fin f ⊕ Fin 2) := ⟨.inr 0⟩
    exact lintegral_mono (nativeUVWeight_le_torusSteinerWeight L κ hκ.le)
  · simp [hf, nativeUVC3TopSteinerInputMass]

end TiltedIsing.Impl.Reference
