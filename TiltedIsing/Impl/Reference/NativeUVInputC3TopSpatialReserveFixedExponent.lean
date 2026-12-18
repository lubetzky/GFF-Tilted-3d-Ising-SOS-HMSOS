-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopNativeEndpoint
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopNativeEndpoint
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformFixedExponent
import TiltedIsing.Impl.RG.ReferenceUVTorusPotentialBudgets
import Mathlib.Tactic

/-! # A spatial reserve before the C.3 ultraviolet degree budget -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The compact-width C.3 ultraviolet endpoint admits a common native
spatial exponent for every prescribed positive fermion-degree weight.
The source weight and coupling radius can depend on that degree weight. -/
theorem nativeUVC3Top_nativeEndpoint_withSpatialReserve_on_compact_of_exponent
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (κ : ℝ) (hκ : 0 < κ)
    (hshell : κ ≤ (nativeUVC3TorusShellEdgeMass_le 1 (by norm_num)).choose)
    (htf : κ ≤ (nativeUVC3TopShellEdgeMass_le false).choose)
    (htt : κ ≤ (nativeUVC3TopShellEdgeMass_le true).choose)
    (hbf : κ ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le false).choose)
    (hbt : κ ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le true).choose) :
    ∀ a : ℝ, 0 < a → ∃ b > 0, ∃ γ > 0, ∃ C > 0,
      ∀ (w : ℝ) (hw : w ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (top : NativeUVC3TopDilation) (M : ℕ),
        let A := nativeUVC3TopEndpointMass L w hL (hpos hw) top M κ
        (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f*b^m) *
          ∑' r : ℕ, ENNReal.ofReal (γ^r) * A f m r) ≤ ENNReal.ofReal C ∧
        ∀ u : ℂ, ‖u‖ ≤ γ →
          (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f*b^m) *
            ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * A f m (r+1)) ≤
            ENNReal.ofReal (C / γ * ‖u‖) := by
  intro a ha
  let ε : ℝ := min a⁻¹ (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  have hεa : a ≤ ε⁻¹ := (le_inv_comm₀ ha hε).mpr (min_le_left _ _)
  obtain ⟨b,hb,γ,hγ,C,hC,H⟩ := nativeUVC3Top_uniformComparison_on_compact_of_exponent K hK hpos ε hε hsmall κ hκ hshell htf htt hbf hbt
  refine ⟨b,hb,γ,hγ,C,hC,?_⟩
  intro w hw L _ hL hside top M A
  have hB := ((H γ hγ.le le_rfl w hw L hL hside).1 top M 0 (Nat.zero_le M)).2
  dsimp only at hB
  simp only [Nat.cast_zero] at hB
  have h₀ : referenceUV_uvNormScale 0 = 1 := by simp [referenceUV_uvNormScale]
  have hζ : referenceUV_sourceFugacity b 0 = ENNReal.ofReal b := by simp [referenceUV_sourceFugacity]
  have hF : referenceUV_fermionFugacity ε 0 = ε⁻¹ := by simp [referenceUV_fermionFugacity]
  rw [h₀, one_mul, hζ, hF, referenceUV_uvJointMass] at hB
  let c (f m r : ℕ) := ENNReal.ofReal (a^f*b^m) * (ENNReal.ofReal (γ^r) * A f m r)
  have hA : (∑' f, ∑' m, ∑' r, c f m r) ≤ ENNReal.ofReal C := by
    calc
      (∑' f, ∑' m, ∑' r, c f m r) = ∑' m, ∑' f, ∑' r, c f m r := ENNReal.tsum_comm
      _ = ∑' m, ∑' r, ∑' f, c f m r := tsum_congr fun m => ENNReal.tsum_comm
      _ = ∑' r, ∑' m, ∑' f, c f m r := ENNReal.tsum_comm
      _ ≤ _ := by
        refine (ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun m =>
          ENNReal.tsum_le_tsum fun f => ?_).trans hB
        unfold c
        rw [ENNReal.ofReal_mul (pow_nonneg ha.le _), ENNReal.ofReal_pow hb.le,
          ENNReal.ofReal_pow hγ.le]
        calc
          _ = ENNReal.ofReal γ ^ r * ENNReal.ofReal b ^ m *
              (ENNReal.ofReal (a^f) * A f m r) := by ac_rfl
          _ ≤ _ := mul_le_mul' le_rfl
            (endpointMass_le L w hL (hpos hw) top M κ a ε⁻¹ hκ.le ha.le hεa f m r)
  have hEnd : (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f*b^m) *
      ∑' r : ℕ, ENNReal.ofReal (γ^r) * A f m r) ≤ ENNReal.ofReal C := by
    simpa only [c, ENNReal.tsum_mul_left] using hA
  exact ⟨hEnd, fun u hu => positive_orders_le hγ hEnd u hu⟩

end TiltedIsing.Impl.Reference
