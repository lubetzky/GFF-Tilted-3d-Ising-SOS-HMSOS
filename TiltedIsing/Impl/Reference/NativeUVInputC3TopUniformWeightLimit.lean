-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopPositiveLimit
public import TiltedIsing.Impl.Reference.NativeUVInputTreeWeightComparison
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellUnarySum

/-! # Period-uniform UV removal in the native spanning-tree weight -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The fixed-period C.3 UV limit satisfies the native weighted error
estimate with a constant independent of the period, the width, and the
upper dilation. The cutoff is removed at fixed field and source degrees,
as in the proof of Lemma 5.49 [`lem:gaussian-uv-input`]. -/
theorem nativeUVC3Top_positiveSeries_uniformWeight_limit_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ κ > 0, ∃ γ > 0, ∀ (h q f : ℕ), 2 ≤ f →
      ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ (width : ℝ) (hw : width ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q),
      ∃ U : ℕ → VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ,
      ∀ (top : NativeUVC3TopDilation) (M : ℕ), h ≤ M →
        (∑' r, ENNReal.ofReal γ ^ r *
          ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂
            (U r - nativeUVC3TopCoefficient L width hL (hpos hw) top h M r χ α j).variation) ≤
          A * (3/4 : ℝ≥0∞) ^ (M-h) := by
  obtain ⟨κ, hκ, γ, hγ, H⟩ := nativeUVC3Top_positiveSeries_limit_on_compact K hK hpos ε hε hsmall
  refine ⟨κ, hκ, γ, hγ, ?_⟩
  intro h q f hf
  rcases Nat.even_or_odd f with he | ho
  · obtain ⟨A, hA, hLim⟩ := H h q f hf he
    refine ⟨A, hA, ?_⟩
    intro width hw L _ hL hside χ α j
    let slots : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
    obtain ⟨U, hU⟩ := hLim width hw L hL hside χ α j
    refine ⟨U, fun top M hM => ?_⟩
    refine (ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl
      (lintegral_mono (nativeUVWeight_le_torusSteinerWeight L κ hκ.le))).trans (hU top M hM)
  · refine ⟨0, ENNReal.zero_ne_top, ?_⟩
    intro width hw L _ hL hside χ α j
    refine ⟨fun _ => 0, fun top M _ => ?_⟩
    simp only [nativeUVC3TopCoefficient_eq_zero_of_odd ho L width hL (hpos hw) top h M,
      sub_zero, VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero, tsum_zero,
      zero_mul, le_refl]

end TiltedIsing.Impl.Reference
