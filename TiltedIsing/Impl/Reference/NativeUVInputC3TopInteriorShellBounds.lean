-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3OneStep
import TiltedIsing.Impl.Reference.NativeUVInputTreeWeightComparison
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIncrementNorm
import Mathlib.Tactic

/-! # Transport of the interior scalar shell estimate to the native norm

The Steiner bound on the signed increment pays the observed-site
weight on every positive source order at the same shell.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- Shrinking both activities reduces the joint mass linearly when
the coefficient of the term with zero coupling and source orders
vanishes in every retained degree. -/
theorem uvJointMass_shrink_le_of_zero (W : ℕ → ℕ → ℕ → ℝ≥0∞)
    (hW : ∀ f, W 0 0 f = 0) (θ γ ζ : ℝ≥0∞) (hθ : θ ≤ 1) :
    referenceUV_uvJointMass (θ*γ) (θ*ζ) W ≤ θ * referenceUV_uvJointMass γ ζ W := by
  unfold referenceUV_uvJointMass
  simp only [← ENNReal.tsum_mul_left, mul_pow]
  refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q =>
    ENNReal.tsum_le_tsum fun f => ?_
  by_cases h : r+q = 0
  · have hr : r = 0 := by omega
    have hq : q = 0 := by omega
    subst r
    subst q
    simp only [hW, mul_zero, le_refl]
  · have hpow : θ^(r+q) ≤ θ := by
      simpa only [pow_one] using
        (pow_le_pow_right_of_le_one' hθ (show 1 ≤ r+q by omega))
    calc
      _ = θ^(r+q) * (γ^r * ζ^q * W r q f) := by rw [pow_add]; ac_rfl
      _ ≤ θ * (γ^r * ζ^q * W r q f) := mul_le_mul' hpow le_rfl
      _ = _ := by ac_rfl

/-- The true positive-field mass has no coefficient at coupling and
source order zero, so both activities can be shrunk together at
every scale. -/
theorem nativeUVC3TopSteinerInputMass_joint_shrink_le
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (M h : ℕ) (κ A : ℝ)
    (θ γ ζ : ℝ≥0∞) (hθ : θ ≤ 1) :
    let W := nativeUVC3TopSteinerInputMass L width hL hw top M h κ A
    referenceUV_uvJointMass (θ*γ) (θ*ζ) W ≤ θ * referenceUV_uvJointMass γ ζ W := by
  intro W
  refine uvJointMass_shrink_le_of_zero W (fun f => ?_) θ γ ζ hθ
  unfold W nativeUVC3TopSteinerInputMass
  split_ifs with hf
  · have hdegree : 4*0+2*0 < f := by omega
    simp only [nativeUVC3TopCoefficient_eq_zero_of_bareDegree_lt hdegree L width hL hw top h M,
      VectorMeasure.variation_zero, lintegral_zero_measure, Finset.sum_const_zero, mul_zero]
  · rfl

/-- The actual scalar shell mass in the native norm satisfies the
interior estimate of Lemma 5.49 [`lem:gaussian-uv-input`], given the usual incoming joint
budget. The source anchor is the one used by the compact UV target. -/
theorem nativeUVC3TopScalarShellMass_interior_le_of_shellBudget
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hh : 1 ≤ h) (hM : h ≤ M)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (κ ε b C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hb : 0 < b) (hC : 0 ≤ C)
    (hreserve : Real.sqrt 1000 * ε ≤ 1/64)
    (hEdge : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω κ z ∂volume) ≤
      ENNReal.ofReal (C * (2 : ℝ)^(-(h : ℤ)))) (γ : ℝ≥0∞) :
    let lam := ENNReal.ofReal (C/1000)
    let mass := nativeUVC3TopSteinerInputMass L width hL hw top M h κ
      (referenceUV_fermionFugacity ε h)
    let T := referenceUV_uvNormScale h *
      referenceUV_uvJointMass γ (referenceUV_sourceFugacity b h) mass
    lam*T ≤ 1 → ∀ m : ℕ, 0 < m →
      (∑' r, γ^r * nativeUVC3TopScalarShellMass L width hL hw top κ h M m r) ≤
        ENNReal.ofReal (b⁻¹^m * (2 : ℝ)^((h : ℤ) * (2 - (m : ℤ)))) *
          ((1/32 : ℝ≥0∞) * T + lam * T^2 / 2) := by
  intro lam mass T hT m hm
  let j : Fin m := ⟨0,hm⟩
  let slots : Nonempty (Fin 0 ⊕ Fin m) := ⟨.inr j⟩
  have H := (nativeUVC3Input_oneStep_of_shellBudget L width hL hw hL₁ top M h hh hM hv
    κ ε b C hκ hε hb hC hreserve hEdge γ hT).2 m j
  refine (ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl ?_).trans H
  have hs : h ≠ M+1 := by omega
  simp only [nativeUVC3TopScalarShellMass, ite_eq_right hs, min_eq_left hM, dite_eq_left hm]
  unfold nativeUVFamilyMass
  exact Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ =>
    lintegral_mono (nativeUVWeight_le_torusSteinerWeight L κ hκ)

end TiltedIsing.Impl.Reference
