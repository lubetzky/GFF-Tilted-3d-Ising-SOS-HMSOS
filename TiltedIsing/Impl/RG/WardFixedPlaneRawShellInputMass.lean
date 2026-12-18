-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlaneRawWrappedTail
public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellNative
import TiltedIsing.Impl.Reference.NativeUVInputC3TopBareWinding
import TiltedIsing.Impl.RG.ReferencePlanarAdaptedEndpointAssembly

/-! # Incoming signed mass in the Ward ultraviolet recursion -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger.Raw

open TiltedIsing.Impl.Reference

private theorem uvJointMass_at_zero_source (R : ℝ≥0∞) (W : ℕ → ℕ → ℕ → ℝ≥0∞) :
    referenceUV_uvJointMass R 0 W = ∑' r, ∑' f, R^r * W r 0 f := by
  unfold referenceUV_uvJointMass
  refine tsum_congr fun r => ?_
  rw [tsum_eq_single 0]
  · simp only [pow_zero, mul_one]
  · intro q hq
    simp only [zero_pow hq, mul_zero, zero_mul, tsum_zero]

/-- At each incoming scale the marked input of the arity sum is bounded by
the raw defect. The bare order-one difference vanishes in the same pin. -/
theorem unitInputDefect_le_D
    (a L : ℝ) (ha : 0 < a) (hL : 0 < L) (hL₁ : 1 ≤ L)
    (κ ε R : ℝ) (hR : 0 ≤ R) (n h : ℕ) (hn : h ≤ n) :
    let T := a*L
    let ht := mul_pos ha hL
    letI : Fact (0 < T) := ⟨ht⟩
    let K := nativeUVC3PinnedTorusInputs T a ht ha unitTop h n
    let J := nativeUVC3PinnedWrappedPlaneInputs T a unitTop h n
    let W := nativeUVC3PinnedInputMass T κ (referenceUV_fermionFugacity ε h)
      (fun r q f χ β => K r q f χ β - J r q f χ β)
    referenceUV_uvNormScale h * referenceUV_uvJointMass (ENNReal.ofReal R) 0 W ≤
      D T a ht ha κ ε R unitTop n h := by
  intro T ht K J W
  letI : Fact (0 < T) := ⟨ht⟩
  have hz (f : ℕ) : W 0 0 f = 0 := by
    simp [W, K, J, nativeUVC3PinnedInputMass, nativeUVC3PinnedTorusInputs,
      nativeUVC3PinnedWrappedPlaneInputs]
  have hfirst (f : ℕ) : W 1 0 f = 0 := by
    by_cases hf : 2 ≤ f ∧ Even f
    · have hp : 0 < f := by omega
      let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
      have hI (β : Fin f → Bool × Bool) := nativeUVC3Top_sourceFree_firstOrder_eq_wrapped
        a L ha hL hL₁ unitTop h n hn β j
      simp only [W, nativeUVC3PinnedInputMass, ite_eq_left hf, Fintype.sum_unique]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun β _ => ?_)
      have hχ : (default : Fin 0 → Bool) = Fin.elim0 := Subsingleton.elim _ _
      simp only [K, J, nativeUVC3PinnedTorusInputs, nativeUVC3PinnedWrappedPlaneInputs,
        Nat.add_zero, dite_eq_left hp, ite_eq_left (show 0 < 1 by omega), hχ]
      change (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂
        (nativeUVC3TopCoefficient T a ht ha unitTop h n 1 Fin.elim0 β j -
          referenceUV_wrappedCoefficientReanchor T j
            (nativeUVC3TopPlaneCoefficient (r := 1) unitTop a h n Fin.elim0 β j)).variation) = 0
      rw [hI β, sub_self, VectorMeasure.variation_zero, lintegral_zero_measure]
    · simp only [W, nativeUVC3PinnedInputMass, ite_eq_right hf]
  unfold D
  apply mul_le_mul' le_rfl
  rw [uvJointMass_at_zero_source, tsum_eq_zero_add' ENNReal.summable]
  simp only [hz, mul_zero, tsum_zero, zero_add]
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.zero_add, hfirst, mul_zero, tsum_zero, zero_add]
  unfold mass
  conv_rhs => rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun f => ?_
  by_cases hf : 2 ≤ f ∧ Even f
  · have hp : 0 < f := by omega
    have hr : 0 < r+2 := by omega
    have hχ : (default : Fin 0 → Bool) = Fin.elim0 := Subsingleton.elim _ _
    simp only [W, nativeUVC3PinnedInputMass, ite_eq_left hf, Fintype.sum_unique,
      K, J, nativeUVC3PinnedTorusInputs, nativeUVC3PinnedWrappedPlaneInputs, Nat.add_zero,
      dite_eq_left hp, ite_eq_left hr, hχ, dite_eq_left hf.1, diff, tor, wrap, pl]
    rw [referencePlanar_firstSlot_eq f hf.1, ← ENNReal.ofReal_pow hR]
    exact le_of_eq (by ac_rfl)
  · simp only [W, nativeUVC3PinnedInputMass, ite_eq_right hf, mul_zero, zero_le]

end TiltedIsing.Impl.RG.Weak51.WardMerger.Raw
