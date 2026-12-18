-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoredSourceProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
import Mathlib.Tactic

/-! # The spatial source product of the actual coefficient family -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- The actual pinned coefficient is carried by the configurations
whose chosen anchor is zero, including the configurations on any
of the collision diagonals. -/
theorem referenceUV_torusCoefficient_anchor_eq_zero_ae
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    ∀ᵐ x ∂(referenceUV_torusCoefficient (r := r) L hL v χ α M h n j).variation, x j = 0 := by
  let W := referenceUV_torusCoefficient (r := r) L hL v χ α M h n j
  have hw : referenceUV_wrappedCoefficientReanchor L j W = W :=
    (referenceUV_torusCoefficient_wrapReanchor L hL v hv χ α M h n j j).symm
  change ∀ᵐ x ∂W.variation, x j = 0
  have hdom := referenceUV_wrappedCoefficientReanchor_variation_le L j W
  rw [hw] at hdom
  apply ae_mono hdom
  have hzero : MeasurableSet {x : (Fin f ⊕ Fin q) → ℝ × ℝ | x j = 0} :=
    (measurable_pi_apply j) (measurableSet_singleton 0)
  apply (ae_map_iff (referenceUV_wrapReanchor_measurable L j).aemeasurable hzero).mpr
  filter_upwards [] with x
  change referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x j-x j)) = 0
  rw [sub_self]
  exact referenceUV_squareCellLift_zero L

set_option backward.isDefEq.respectTransparency false in
/-- Centering the restored product of the two actual incoming
coefficients gives the actual pinned source product with its single
common Haar factor. -/
theorem referenceUV_torusCoefficientProduct_eq_pinnedRestoredProduct
    {r₁ r₂ q₁ q₂ f₁ f₂ : ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ₁ : Fin (q₁+1) → Bool) (χ₂ : Fin (q₂+1) → Bool)
    (α₁ : Fin f₁ → Bool × Bool) (α₂ : Fin f₂ → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (he₁ : Even f₁) (he₂ : Even f₂) :
    let k₁ : Fin f₁ ⊕ Fin (q₁+1) := .inr (Fin.last q₁)
    let k₂ : Fin f₂ ⊕ Fin (q₂+1) := .inr (Fin.last q₂)
    referenceUV_wrappedCoefficientReanchor L j
      (referenceUV_restoredSourceProduct L v
        (referenceUV_torusRestoredCoefficient (r := r₁) L hL v χ₁ α₁ M h n k₁)
        (referenceUV_torusRestoredCoefficient (r := r₂) L hL v χ₂ α₂ M h n k₂)) =
    (L^2 : ℝ) • referenceUV_torusSourceProductPinned L v j
      (referenceUV_torusCoefficient (r := r₁) L hL v χ₁ α₁ M h n k₁)
      (referenceUV_torusCoefficient (r := r₂) L hL v χ₂ α₂ M h n k₂) := by
  intro k₁ k₂
  haveI : Nonempty (Fin (r₁+(q₁+1))) := ⟨⟨0,by omega⟩⟩
  haveI : Nonempty (Fin (r₂+(q₂+1))) := ⟨⟨0,by omega⟩⟩
  let μ := referenceUV_torusCoefficient (r := r₁) L hL v χ₁ α₁ M h n k₁
  let ν := referenceUV_torusCoefficient (r := r₂) L hL v χ₂ α₂ M h n k₂
  haveI : IsFiniteMeasure μ.variation :=
    referenceUV_torusCoefficient_finiteVariation L hL v χ₁ α₁ M h n k₁
  haveI : IsFiniteMeasure ν.variation :=
    referenceUV_torusCoefficient_finiteVariation L hL v χ₂ α₂ M h n k₂
  rw [referenceUV_torusRestoredCoefficient_eq_restoreCoefficient L hL v hv χ₁ α₁ M h n k₁,
    referenceUV_torusRestoredCoefficient_eq_restoreCoefficient L hL v hv χ₂ α₂ M h n k₂]
  exact referenceUV_torusSourceProduct_eq_pinned_of_markedPins L hL v hv j μ ν
    (referenceUV_torusCoefficient_anchor_eq_zero_ae L hL v hv χ₁ α₁ M h n k₁)
    (referenceUV_torusCoefficient_anchor_eq_zero_ae L hL v hv χ₂ α₂ M h n k₂) he₁ he₂

end TiltedIsing.Impl.RG
