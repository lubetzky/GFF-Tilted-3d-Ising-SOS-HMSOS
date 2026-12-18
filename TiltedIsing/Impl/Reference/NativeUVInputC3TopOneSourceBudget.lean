-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopOneSourceOrder
import TiltedIsing.Impl.Reference.NativeUVInputC3TopAnchorMass
import TiltedIsing.Impl.RG.ReferenceUVTorusDegreeSeries
import TiltedIsing.Impl.RG.ReferenceUVTorusWrappedMeasure
import Mathlib.Tactic

/-! # The one-source quadratic mass in the absolute C.3 norm -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem topCoefficient_steinerMass_reanchor
    {r f q : ℕ} [Nonempty (Fin (r+q))]
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (h M : ℕ)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (κ : ℝ) (hf : Even f) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (a b : Fin f ⊕ Fin q) :
    let W j := nativeUVC3TopCoefficient L width hL hw top h M r χ α j
    (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(W a).variation) =
      ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(W b).variation := by
  intro W
  let : Nonempty (Fin f ⊕ Fin q) := ⟨a⟩
  let w := referenceUV_torusSteinerWeight (I := Fin f ⊕ Fin q) L κ
  have hle (j k : Fin f ⊕ Fin q) : (∫⁻ x, w x ∂(W k).variation) ≤ ∫⁻ x, w x ∂(W j).variation := by
    have he : W k = referenceUV_wrappedCoefficientReanchor L k (W j) :=
      nativeUVC3TopCoefficient_wrapReanchor L width hL hw top h M hv hf χ α j k
    rw [he]
    refine (lintegral_mono' (referenceUV_wrappedCoefficientReanchor_variation_le L k (W j)) le_rfl).trans_eq ?_
    rw [lintegral_map (referenceUV_torusSteinerWeight_measurable L κ) (referenceUV_wrapReanchor_measurable L k)]
    exact lintegral_congr (referenceUV_torusSteinerWeight_wrap L κ k)
  exact le_antisymm (hle b a) (hle a b)

/-- The source-pinned quadratic series is controlled by the full
field-pinned norm on the same coefficient family. Its normalization
factor is independent of the scale. -/
theorem nativeUVC3Top_oneSourceSeries_le_of_jointMass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (h M : ℕ)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (κ ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (γ N : ℝ≥0∞) :
    let τ := referenceUV_uvNormScale (h : ℤ)
    let ζ := referenceUV_sourceFugacity ρ (h : ℤ)
    let F := referenceUV_fermionFugacity ε (h : ℤ)
    let W := nativeUVC3TopSteinerInputMass L width hL hw top M h κ F
    τ * referenceUV_uvJointMass γ ζ W ≤ N →
    (∑' r, γ^r * ∑ χ : Fin 1 → Bool, ∑ α : Fin 2 → Bool × Bool,
      nativeUVC3TopOneSourceMass L κ
        (nativeUVC3TopCoefficient L width hL hw top h M r χ α (.inr 0))) ≤
      (ENNReal.ofReal (ρ/ε^2))⁻¹ * N := by
  intro τ ζ F W hN
  let a (r : ℕ) := ∑ χ : Fin 1 → Bool, ∑ α : Fin 2 → Bool × Bool,
    nativeUVC3TopOneSourceMass L κ (nativeUVC3TopCoefficient L width hL hw top h M r χ α (.inr 0))
  have hW r : W r 1 2 = ENNReal.ofReal (F^2)*a r := by
    classical
    unfold W a nativeUVC3TopSteinerInputMass nativeUVC3TopOneSourceMass
    rw [dite_eq_left (by decide : 2 ≤ (2 : ℕ) ∧ Even (2 : ℕ))]
    dsimp only
    have hpin : (finSumFinEquiv.symm (⟨0, by decide⟩ : Fin (2+1)) : Fin 2 ⊕ Fin 1) = .inl 0 := by
      decide
    rw [hpin]
    apply congrArg (ENNReal.ofReal (F^2) * ·)
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro α _
    exact topCoefficient_steinerMass_reanchor L width hL hw top h M hv κ (by decide) χ α
      (.inl 0) (.inr 0)
  have H := referenceUV_uvJointMass_degreeSeries_le γ ζ W 1 2
  simp_rw [hW, pow_one, show ∀ r, γ^r*ζ*(ENNReal.ofReal (F^2)*a r) =
      (ζ*ENNReal.ofReal (F^2))*(γ^r*a r) by intro; ac_rfl] at H
  rw [ENNReal.tsum_mul_left] at H
  let z := ENNReal.ofReal (ρ/ε^2)
  have hz : z ≠ 0 := by unfold z; positivity
  have hzt : z ≠ ⊤ := ENNReal.ofReal_ne_top
  have hscale : τ * (ζ * ENNReal.ofReal (F^2)) = z := by
    let p : ℝ := (2 : ℝ)^(h : ℤ)
    have hp : 0 < p := by unfold p; positivity
    have hF : F^2 = p/ε^2 := by
      unfold F referenceUV_fermionFugacity
      rw [div_pow, Real.sq_sqrt hp.le]
    have hτ : τ = ENNReal.ofReal (p^2)⁻¹ := by
      unfold τ referenceUV_uvNormScale p
      rw [show -2*(h : ℤ) = -((h : ℤ)*2) by ring, zpow_neg, zpow_mul]
      norm_num
    have hζ : ζ = ENNReal.ofReal (ρ*p) := rfl
    rw [hF, hτ, hζ, ← ENNReal.ofReal_mul (by positivity : 0 ≤ ρ*p),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (p^2)⁻¹)]
    congr 1
    field_simp
  have hA := (mul_le_mul' (le_refl τ) H).trans hN
  rw [← mul_assoc, hscale] at hA
  have hA' := mul_le_mul' (le_refl z⁻¹) hA
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hz hzt, one_mul] at hA'

end TiltedIsing.Impl.Reference
