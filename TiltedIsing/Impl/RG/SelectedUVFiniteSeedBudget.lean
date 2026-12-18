-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformMass

/-! # A joint spatial and degree budget at the actual finite UV cutoff -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The positive-field UV orders obey one mass bound at finite
cutoff, with independent source and field reserves. The constants
precede the width, period and upper dilation. -/
theorem nativeUVC3Top_finitePreparedSeed_jointDegree_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a) :
    ∃ κ > 0, ∃ ρ > 0, ∃ γ > 0, ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ (w : K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (t : NativeUVC3TopDilation) (M : ℕ),
        referenceUV_uvJointMass (ENNReal.ofReal γ) (ENNReal.ofReal ρ)
          (nativeUVC3TopSteinerInputMass L w hL (hpos w.property) t M 0 κ a) ≤ A := by
  let ε : ℝ := min a⁻¹ (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  have haε : a ≤ ε⁻¹ := (le_inv_comm₀ ha hε).mpr (min_le_left _ _)
  obtain ⟨κ,hκ,ρ,hρ,γ,hγ,N,_,H⟩ :=
    nativeUVC3Top_uniformComparison_on_compact K hK hpos ε hε hsmall
  refine ⟨κ,hκ,ρ,hρ,γ,hγ,ENNReal.ofReal N,ENNReal.ofReal_ne_top,?_⟩
  intro w L _ hL hside t M
  have h := ((H γ hγ.le le_rfl w w.property L hL hside).1 t M 0 (Nat.zero_le M)).2
  simp only [Nat.cast_zero] at h
  have h₀ : referenceUV_uvNormScale 0 = 1 := by simp [referenceUV_uvNormScale]
  have hζ : referenceUV_sourceFugacity ρ 0 = ENNReal.ofReal ρ := by simp [referenceUV_sourceFugacity]
  have hF : referenceUV_fermionFugacity ε 0 = ε⁻¹ := by simp [referenceUV_fermionFugacity]
  rw [h₀, one_mul, hζ, hF] at h
  refine le_trans ?_ h
  unfold referenceUV_uvJointMass
  apply ENNReal.tsum_le_tsum
  intro r
  apply ENNReal.tsum_le_tsum
  intro q
  apply ENNReal.tsum_le_tsum
  intro f
  apply mul_le_mul' le_rfl
  unfold nativeUVC3TopSteinerInputMass
  split_ifs
  · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le haε f)) le_rfl
  · exact le_rfl

/-- Evaluating a finite UV seed below the coupling reserve leaves
the spatial and degree bound on its entire source-degree slice. -/
theorem finitePreparedSeed_evaluatedSlice_le_of_jointDegree
    {γ ρ : ℝ≥0∞} {mass : ℕ → ℕ → ℕ → ℝ≥0∞} {A : ℝ≥0∞}
    (h : referenceUV_uvJointMass γ ρ mass ≤ A) {u : ℂ} (hu : ‖u‖ₑ ≤ γ) (m : ℕ) :
    ρ^m * (∑' f : ℕ, ∑' r : ℕ, ‖u‖ₑ ^ r * mass r m f) ≤ A := by
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine le_trans ?_ h
  unfold referenceUV_uvJointMass
  apply ENNReal.tsum_le_tsum
  intro r
  rw [← ENNReal.tsum_mul_left]
  refine le_trans (b := ∑' f : ℕ, γ^r * ρ^m * mass r m f) ?_
    (ENNReal.le_tsum (f := fun q : ℕ => ∑' f : ℕ, γ^r * ρ^q * mass r q f) m)
  apply ENNReal.tsum_le_tsum
  intro f
  rw [← mul_assoc, mul_comm (ρ ^ m) (‖u‖ₑ ^ r)]
  exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' hu _) le_rfl) le_rfl

end TiltedIsing.Impl.Reference
