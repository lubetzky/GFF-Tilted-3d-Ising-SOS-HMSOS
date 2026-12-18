-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVMarkedPeriodMass
import TiltedIsing.Impl.Reference.NativeUVInputC3ConnectedDegree
import Mathlib.Tactic

/-! # A spatial reserve for every finite marked degree weight -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- One spatial exponent works for every finite degree fugacity. The
connected degree bound permits increasing the fugacity by reducing the
coupling disc while keeping the pinned signed limit coefficients. -/
theorem nativeUV_markedPeriodMass_with_degreeReserve_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ κ > 0, ∀ a : ℝ, 1 ≤ a → ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (w : K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∃ U : (f : ℕ) → (2 ≤ f ∧ Even f) → (Fin 1 → Bool) → (Fin f → Bool × Bool) →
          ℕ → VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ,
        (∀ f hf χ α r top, Tendsto (fun M : ℕ =>
          ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂
            (U f hf χ α r - nativeUVC3TopCoefficient L w hL (hpos w.property)
              top 0 M r χ α (.inr 0)).variation) atTop (𝓝 0)) ∧
        ∀ u : ℂ, ‖u‖ ≤ d →
          (∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) *
            ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
              ENNReal.ofReal (a^f) * ∑ χ, ∑ α, ∫⁻ x,
                nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂(U f hf χ α (r+1)).variation
            else 0) ≤ ENNReal.ofReal (C * ‖u‖) := by
  obtain ⟨κ, d, C, hκ, hd, hC, H⟩ :=
    nativeUV_markedPeriodMass_on_compact K hK hpos 1 zero_lt_one
  refine ⟨κ, hκ, fun a ha => ?_⟩
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  refine ⟨d/a^2, a^2*(C*a^2), by positivity, by positivity, ?_⟩
  intro w L _ hL hSide
  obtain ⟨U, hLimit, hMass⟩ := H w L hL hSide
  refine ⟨U, hLimit, fun u hu => ?_⟩
  let z : ℂ := (a : ℂ)^2 * u
  have hz : ‖z‖ = a^2 * ‖u‖ := by
    dsimp only [z]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
  have hz' : ‖z‖ ≤ d := by
    rw [hz, mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos ha₀)).mp hu
  let mass (r f : ℕ) (hf : 2 ≤ f ∧ Even f) :=
    ∑ χ, ∑ α, ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂(U f hf χ α r).variation
  have hZero (r f : ℕ) (hf : 2 ≤ f ∧ Even f) (h : 2*r+2 < f) : mass r f hf = 0 := by
    unfold mass
    apply Finset.sum_eq_zero
    intro χ _
    apply Finset.sum_eq_zero
    intro α _
    let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
    have hLimit' := hLimit f hf χ α r top
    simp only [nativeUVC3TopCoefficient_eq_zero_of_connectedDegree_lt
      (by omega : 0 < r+1) h L w hL (hpos w.property) hSide top 0 _ χ α (.inr 0),
      sub_zero] at hLimit'
    exact tendsto_nhds_unique tendsto_const_nhds hLimit'
  have hb := hMass z hz'
  simp only [one_pow, ENNReal.ofReal_one, one_mul] at hb
  have hOrder (r : ℕ) :
      ENNReal.ofReal (‖u‖^(r+1)) *
          (∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then ENNReal.ofReal (a^f) * mass (r+1) f hf else 0)
        ≤ ENNReal.ofReal (a^2) * (ENNReal.ofReal (‖z‖^(r+1)) *
          ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then mass (r+1) f hf else 0) := by
    simp only [ENNReal.tsum_mul_left.symm]
    apply ENNReal.tsum_le_tsum
    intro f
    by_cases hf : 2 ≤ f ∧ Even f
    · rw [dite_eq_left hf, dite_eq_left hf]
      by_cases h : 2*(r+1)+2 < f
      · simp only [hZero (r+1) f hf h, mul_zero, le_refl]
      · rw [← mul_assoc, ← mul_assoc (ENNReal.ofReal (a^2)),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ ‖u‖^(r+1)),
          ← ENNReal.ofReal_mul (sq_nonneg a)]
        apply mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have hpow := pow_le_pow_right₀ ha (Nat.le_of_not_gt h)
        rw [hz, mul_pow, ← pow_mul, mul_comm 2 (r+1)]
        calc
          _ ≤ ‖u‖^(r+1) * (a^(2*(r+1)) * a^2) := by
            rw [← pow_add]
            exact mul_le_mul_of_nonneg_left hpow (pow_nonneg (norm_nonneg u) _)
          _ = _ := by ring
    · simp only [dite_eq_right hf, mul_zero, le_refl]
  change (∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) *
    ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then ENNReal.ofReal (a^f) * mass (r+1) f hf else 0) ≤ _
  calc
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (a^2) * (ENNReal.ofReal (‖z‖^(r+1)) *
        ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then mass (r+1) f hf else 0) := ENNReal.tsum_le_tsum hOrder
    _ ≤ ENNReal.ofReal (a^2) * ENNReal.ofReal (C * ‖z‖) := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl hb
    _ = _ := by rw [← ENNReal.ofReal_mul (sq_nonneg a), hz]; congr 1; ring

end TiltedIsing.Impl.Reference.Packet7R1
