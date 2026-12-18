-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedCutoff
import TiltedIsing.Impl.Reference.NativeUVInputC3TopWeightedCutoffLimit
import Mathlib.Tactic

/-! # Fixed-period UV limit of the smoothed quadratic scalar -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The compact-width smoothed scalar has a single UV limit at each
fixed period, with weighted convergence uniform over the upper dilation. -/
theorem nativeUVC3TopSmoothedSeries_limit_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64) :
    ∃ κ > 0, ∃ γ > 0, ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ (width : ℝ) (hw : width ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ χ : Fin 2 → Bool, ∃ U : ℕ → VectorMeasure (ℝ × ℝ) ℂ,
      ∀ (top : NativeUVC3TopDilation) (M : ℕ),
        (∑' r, ENNReal.ofReal γ ^ r * ∫⁻ x, ENNReal.ofReal (referenceUV_edgeWeight κ ‖x‖)
          ∂(U r - nativeUVC3TopSmoothed L width hL (hpos hw) top M r χ).variation) ≤
          A*(3/4 : ℝ≥0∞)^M := by
  obtain ⟨κ,hκ,γ,hγ,C,hC,H⟩ := nativeUVC3TopSmoothed_cutoff_on_compact K hK hpos ε hε hsmall
  let G := ENNReal.ofReal γ
  let θ : ℝ≥0∞ := 3/4
  have hG : G ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  have hGt : G ≠ ⊤ := ENNReal.ofReal_ne_top
  have hθ : θ < 1 := by
    apply (ENNReal.toReal_lt_toReal (by unfold θ; finiteness) (by finiteness)).mp
    norm_num [θ, ENNReal.toReal_div]
  have hg : G/2*G⁻¹ = 1/2 := by
    rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel hG hGt, one_mul, one_div]
  have hGhalf : ENNReal.ofReal (γ/2) = G/2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  let A := (C*(1-θ)⁻¹+C)*(1-G/2*G⁻¹)⁻¹
  have hinv (x : ℝ≥0∞) (hx : x < 1) : (1-x)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hx).ne'
  refine ⟨κ,hκ,γ/2,half_pos hγ,A, ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hC (hinv _ hθ),hC⟩)
    (hinv _ (by rw [hg]; norm_num)), ?_⟩
  intro width hw L _ hL hside χ
  let unit : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let W t n r := nativeUVC3TopSmoothed L width hL (hpos hw) t n r χ
  let weight (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_edgeWeight κ ‖x‖)
  have hweight (x : ℝ × ℝ) : 1 ≤ weight x := by
    unfold weight referenceUV_edgeWeight
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x) : 1 ≤ 1+‖x‖))
      (Real.one_le_exp (by positivity))
  obtain ⟨U,hU⟩ := nativeUV_weighted_limit_of_signed_cutoffs unit weight hweight W G C θ
    hG hGt hC hθ (fun t t' n n' hn => H width hw L hL hside t t' n n' hn χ)
  refine ⟨U, fun t n => ?_⟩
  rw [hGhalf]
  exact hU t n

end TiltedIsing.Impl.Reference
