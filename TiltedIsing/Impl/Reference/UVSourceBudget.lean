-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformMass
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOneSourceBudget
import TiltedIsing.Impl.Reference.NativeUVInputTreeWeightComparison
import Mathlib.Tactic

/-! # Source-pinned UV mass on the C.3 restart chart -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The sum of the positive field degrees and the colors of the
one-source C.3 coefficient, pinned at the source. The support
and winding convention are those of the finite UV coefficient. -/
@[expose] noncomputable def nativeC3SourcePinnedMass (L w : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) (top : NativeUVC3TopDilation) (M : ℕ)
    (κ a : ℝ) (r f : ℕ) : ℝ≥0∞ :=
  if 2 ≤ f ∧ Even f then
    ENNReal.ofReal (a ^ f) * ∑ χ : Fin 1 → Bool, ∑ α : Fin f → Bool × Bool,
      ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x)
        ∂(nativeUVC3TopCoefficient L w hL hw top 0 M r χ α (.inr 0)).variation
  else 0

private theorem nativeC3SourcePinnedMass_le
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w)
    (hv : Continuous (nativeUVTorusPotential L w hL hw))
    (top : NativeUVC3TopDilation) (M : ℕ) {κ a A : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hA : a ≤ A) (r f : ℕ) :
    nativeC3SourcePinnedMass L w hL hw top M κ a r f ≤
      nativeUVC3TopSteinerInputMass L w hL hw top M 0 κ A r 1 f := by
  classical
  by_cases hf : 2 ≤ f ∧ Even f
  · rw [nativeC3SourcePinnedMass, nativeUVC3TopSteinerInputMass, if_pos hf, dite_eq_left hf]
    have hpin : (finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (f + 1)) : Fin f ⊕ Fin 1) =
        .inl ⟨0, by omega⟩ := by
      apply finSumFinEquiv.injective
      simp
    rw [hpin]
    apply mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha hA f))
    apply Finset.sum_le_sum
    intro χ _
    apply Finset.sum_le_sum
    intro α _
    letI : Nonempty (Fin (r + 1)) := ⟨⟨0, by omega⟩⟩
    letI : Nonempty (Fin f ⊕ Fin 1) := ⟨.inr 0⟩
    exact (lintegral_mono (nativeUVWeight_le_torusSteinerWeight L κ hκ)).trans_eq
      (topCoefficient_steinerMass_reanchor L w hL hw top 0 M hv κ hf.2 χ α
        (.inr 0) (.inl ⟨0, by omega⟩))
  · simp [nativeC3SourcePinnedMass, nativeUVC3TopSteinerInputMass, hf]

/-- The positive-order source-pinned C.3 restart coefficients cost
O(|u|) in the native spatial weight, jointly in fermion degree and
coupling order. The compact-width constants precede the period and
upper dilation (Lemma 5.49 [`lem:gaussian-uv-input`]; the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). -/
theorem nativeC3SourcePinnedMass_positive_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a) :
    ∃ κ γ C : ℝ, 0 < κ ∧ 0 < γ ∧ 0 < C ∧
      ∀ (w : ℝ) (hw : w ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (top : NativeUVC3TopDilation) (M : ℕ) (u : ℂ), ‖u‖ ≤ γ →
        (∑' r : ℕ, ENNReal.ofReal (‖u‖ ^ (r + 1)) *
          ∑' f : ℕ, nativeC3SourcePinnedMass L w hL (hpos hw) top M κ a (r + 1) f) ≤
          ENNReal.ofReal (C * ‖u‖) := by
  let ε : ℝ := min a⁻¹ (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  have hεa : a ≤ ε⁻¹ := (le_inv_comm₀ ha hε).mpr (min_le_left _ _)
  obtain ⟨κ, hκ, b, hb, γ, hγ, N, hN, H⟩ := nativeUVC3Top_uniformComparison_on_compact K hK hpos ε hε hsmall
  refine ⟨κ, γ, N / (b * γ), hκ, hγ, by positivity, ?_⟩
  intro w hw L _ hL hside top M u hu
  have hUV := ((H γ hγ.le le_rfl w hw L hL hside).1 top M 0 (Nat.zero_le M)).2
  simp only [Nat.cast_zero] at hUV
  have h₀ : referenceUV_uvNormScale 0 = 1 := by simp [referenceUV_uvNormScale]
  have hζ : referenceUV_sourceFugacity b 0 = ENNReal.ofReal b := by simp [referenceUV_sourceFugacity]
  have hF : referenceUV_fermionFugacity ε 0 = ε⁻¹ := by simp [referenceUV_fermionFugacity]
  rw [h₀, one_mul, hζ, hF, referenceUV_uvJointMass] at hUV
  obtain ⟨_, _, _, _, _, _, hpotential⟩ := nativeUVTorusPotential_uniformBounds w κ (hpos hw) hκ.le
  have hv := (hpotential L hL hside).continuous
  let A r := ∑' f : ℕ, nativeC3SourcePinnedMass L w hL (hpos hw) top M κ a r f
  let G := ENNReal.ofReal γ
  let B := ENNReal.ofReal b
  have hjoint : B * ∑' r, G^r * A r ≤ ENNReal.ofReal N := by
    rw [← ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum fun r => ?_).trans hUV
    refine le_trans ?_ (ENNReal.le_tsum 1)
    simp only [pow_one, A, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro f
    calc
      _ = (G ^ r * B) * nativeC3SourcePinnedMass L w hL (hpos hw) top M κ a r f := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl
        (nativeC3SourcePinnedMass_le L w hL (hpos hw) hv top M hκ.le ha.le hεa r f)
  have hBout : B ≠ 0 := (ENNReal.ofReal_pos.mpr hb).ne'
  have hsum : ∑' r, G^r * A r ≤ ENNReal.ofReal (N / b) := by
    have h := mul_le_mul' (le_refl B⁻¹) hjoint
    rw [← mul_assoc, ENNReal.inv_mul_cancel hBout ENNReal.ofReal_ne_top, one_mul] at h
    simpa only [B, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hb.le), ENNReal.ofReal_inv_of_pos hb] using h
  have htail : ∑' r : ℕ, G^(r+1) * A (r+1) ≤ ENNReal.ofReal (N / b) := by
    refine le_trans ?_ hsum
    rw [tsum_eq_zero_add' (f := fun r : ℕ => G ^ r * A r) ENNReal.summable]
    exact le_add_self
  have ht : 0 ≤ ‖u‖ / γ := by positivity
  let t := ENNReal.ofReal (‖u‖ / γ)
  calc
    _ ≤ ∑' r : ℕ, t * (G^(r+1) * A (r+1)) := by
      apply ENNReal.tsum_le_tsum
      intro r
      rw [← mul_assoc]
      apply mul_le_mul' _ le_rfl
      rw [← ENNReal.ofReal_pow hγ.le, ← ENNReal.ofReal_mul ht]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = ‖u‖ ^ r * ‖u‖ := pow_succ _ _
        _ ≤ γ ^ r * ‖u‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu _) (norm_nonneg _)
        _ = ‖u‖ / γ * γ ^ (r + 1) := by rw [pow_succ]; field_simp
    _ ≤ t * ENNReal.ofReal (N / b) := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl htail
    _ = _ := by
      rw [← ENNReal.ofReal_mul ht]
      congr 1
      field_simp

end TiltedIsing.Impl.Reference.Packet7R1
