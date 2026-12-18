-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowLiftProofs
import all TiltedIsing.Impl.RG.FiniteWindowLiftMajorant
import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation

/-! # Weighted variation under the signed minimizing-image lift -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- A torus majorant that bounds the plane test on every minimizing
image also bounds its integral against the variation of the full
signed lift. Boundary ties are averaged with total absolute weight one. -/
theorem finiteWindowTreeLift_weightedVariation_le_of_best
    {f m : ℕ} (L : ℝ) [Fact (0 < L)] (o : Slots f m)
    (μ : VM f m) (W G : Pos f m → ℝ≥0∞) (hW : Measurable W) (hG : Measurable G)
    (hBest : ∀ x a, a ∈ best L o (referenceUV_wrapReanchor L o x) →
      G (moved L a (referenceUV_wrapReanchor L o x)) ≤ W x) :
    (∫⁻ x, G x ∂(treeLift L o (referenceUV_wrappedCoefficientReanchor L o μ)).variation) ≤
      ∫⁻ x, W x ∂μ.variation := by
  classical
  let y := referenceUV_wrapReanchor L o
  let σ := referenceUV_wrappedCoefficientReanchor L o μ
  let wt := packet9_liftWeight L o
  let v (a : Slots f m → ℤ × ℤ) := σ.withDensity (wt a) (ContinuousLinearMap.mul ℝ ℂ)
  let term (a : Slots f m → ℤ × ℤ) := (v a).map (moved L a)
  have hy : Measurable y := referenceUV_wrapReanchor_measurable L o
  have hmove (a : Slots f m → ℤ × ℤ) : Measurable (moved L a) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).add measurable_const
  have hwt (a : Slots f m → ℤ × ℤ) : Measurable (fun x => ‖wt a x‖ₑ) :=
    measurable_enorm.comp (packet9_liftWeight_measurable L o a)
  have hterm (a : Slots f m → ℤ × ℤ) :
      (∫⁻ z, G z ∂(term a).variation) ≤
        ∫⁻ x, ‖wt a (y x)‖ₑ * W x ∂μ.variation := by
    have htrans : (σ.transpose (ContinuousLinearMap.mul ℝ ℂ)).variation = σ.variation :=
      VectorMeasure.variation_transpose_eq _ _ (by intro z c; simp [nnnorm_mul])
    have hwith : (v a).variation ≤ σ.variation.withDensity (fun x => ‖wt a x‖ₑ) := by
      simpa only [htrans] using
        (VectorMeasure.variation_WithDensity_le (μ := σ) (f := wt a)
          (B := ContinuousLinearMap.mul ℝ ℂ))
    calc
      _ ≤ ∫⁻ z, G z ∂(v a).variation.map (moved L a) :=
        lintegral_mono' VectorMeasure.variation_map_le le_rfl
      _ = ∫⁻ z, G (moved L a z) ∂(v a).variation :=
        lintegral_map hG (hmove a)
      _ ≤ ∫⁻ z, G (moved L a z) ∂σ.variation.withDensity (fun x => ‖wt a x‖ₑ) :=
        lintegral_mono' hwith le_rfl
      _ = ∫⁻ z, ‖wt a z‖ₑ * G (moved L a z) ∂σ.variation :=
        lintegral_withDensity_eq_lintegral_mul _ (hwt a) (hG.comp (hmove a))
      _ ≤ ∫⁻ z, ‖wt a z‖ₑ * G (moved L a z) ∂μ.variation.map y :=
        lintegral_mono' (referenceUV_wrappedCoefficientReanchor_variation_le L o μ) le_rfl
      _ = ∫⁻ x, ‖wt a (y x)‖ₑ * G (moved L a (y x)) ∂μ.variation :=
        lintegral_map ((hwt a).mul (hG.comp (hmove a))) hy
      _ ≤ _ := by
        apply lintegral_mono
        intro x
        by_cases h : a ∈ best L o (y x)
        · exact mul_le_mul' le_rfl (hBest x a h)
        · simp only [wt, packet9_liftWeight_enorm, if_neg h, zero_mul, le_refl]
  have htotal (z : Pos f m) : (∑ a ∈ images o, ‖wt a z‖ₑ) = 1 := by
    have hs : (images o).filter (fun a => a ∈ best L o z) = best L o z := by
      ext a
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    have hn : (best L o z).card ≠ 0 := (Finset.card_pos.mpr (best_nonempty L o z)).ne'
    simp only [wt, packet9_liftWeight_enorm]
    rw [← Finset.sum_filter, hs, Finset.sum_const, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top _)]
  calc
    _ ≤ ∑ a ∈ images o, ∫⁻ z, G z ∂(term a).variation :=
      referenceUV_weightedVariation_finsetSum_le (images o) term G
    _ ≤ ∑ a ∈ images o, ∫⁻ x, ‖wt a (y x)‖ₑ * W x ∂μ.variation :=
      Finset.sum_le_sum fun a _ => hterm a
    _ = _ := by
      rw [← lintegral_finsetSum' (images o) (f := fun a x => ‖wt a (y x)‖ₑ * W x)
        (fun a _ => (((hwt a).comp hy).mul hW).aemeasurable)]
      apply lintegral_congr
      intro x
      rw [← Finset.sum_mul, htotal, one_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
