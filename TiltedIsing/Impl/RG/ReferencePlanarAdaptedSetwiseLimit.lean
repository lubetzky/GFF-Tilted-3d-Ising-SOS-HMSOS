-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedSeriesLimit

/-! # Setwise convergence from variation convergence

Variation convergence supplies the setwise hypothesis of the adapted endpoint
series passage, including on collision sets.
-/

public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Convergence in total variation implies convergence on every set. -/
theorem referencePlanar_setwise_tendsto_of_variation
    {X : Type*} [MeasurableSpace X] (μ : ℕ → VectorMeasure X ℂ)
    (ν : VectorMeasure X ℂ)
    (h : Tendsto (fun N => (μ N - ν).variation univ) atTop (nhds 0)) :
    ∀ S, Tendsto (fun N => μ N S) atTop (nhds (ν S)) := by
  intro S
  rw [tendsto_iff_enorm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · exact fun _ => bot_le
  · intro N
    simpa only [VectorMeasure.sub_apply] using
      ((VectorMeasure.enorm_measure_le_variation (μ N - ν) S).trans
        (measure_mono (subset_univ S)))

/-- A geometric weighted cutoff estimate yields total-variation convergence,
also after multiplying by a fixed complex scalar. -/
theorem referencePlanar_scaledVariation_tendsto_of_weighted_geometric
    {X : Type*} [MeasurableSpace X] (μ : ℕ → VectorMeasure X ℂ)
    (ν : VectorMeasure X ℂ) (w : X → ℝ≥0∞) (hw : ∀ x, 1 ≤ w x)
    (A θ : ℝ≥0∞) (hA : A ≠ ⊤) (hθ : θ < 1) (c : ℂ)
    (h : ∀ N, (∫⁻ x, w x ∂(ν - μ N).variation) ≤ A * θ^N) :
    Tendsto (fun N => ((c • μ N) - (c • ν)).variation univ) atTop (nhds 0) := by
  have ht : Tendsto (fun N : ℕ => (‖c‖ₑ * A) * θ^N) atTop (nhds 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ)
      (Or.inr (ENNReal.mul_ne_top enorm_ne_top hA))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · exact fun _ => bot_le
  · intro N
    dsimp only
    rw [← smul_sub, VectorMeasure.variation_smul, Measure.smul_apply]
    have heq : (μ N - ν).variation = (ν - μ N).variation := by
      rw [← VectorMeasure.variation_neg (ν - μ N)]
      congr 1
      abel
    rw [heq]
    change ‖c‖ₑ * (ν - μ N).variation univ ≤ (‖c‖ₑ * A) * θ ^ N
    calc
      _ ≤ ‖c‖ₑ * (∫⁻ x, w x ∂(ν - μ N).variation) := by
        gcongr
        rw [← lintegral_one]
        exact lintegral_mono hw
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul' le_rfl (h N)

/-- Total-variation convergence of each shifted coefficient supplies the
setwise premise in the adapted frame limit. -/
theorem referencePlanar_frameLimit_of_variation_dominated
    {X : Type*} [MeasurableSpace X]
    (μ : ℕ → ℕ → VectorMeasure X ℂ) (ν : ℕ → VectorMeasure X ℂ)
    (g : ℂ) (hg : g ≠ 0)
    (hu : ∀ N, (∑' n, (g^n • μ N n).variation univ) ≠ ⊤)
    (hs : ∀ N, (∑' n, (g^(n+1) • μ N n).variation univ) ≠ ⊤)
    (he : (∑' n, (g^(n+1) • ν n).variation univ) ≠ ⊤)
    (b : ℕ → ℝ) (hb : Summable b)
    (hbound : ∀ N n S, ‖(g^(n+1) • μ N n) S‖ ≤ b n)
    (hlim : ∀ n, Tendsto (fun N =>
      ((g^(n+1) • μ N n) - (g^(n+1) • ν n)).variation univ)
      atTop (nhds 0)) :
    ∀ S, MeasurableSet S → Tendsto
      (fun N => referenceUV_sumCoefficients (fun n => g^n • μ N n) (hu N) S) atTop
      (nhds ((g⁻¹ • referenceUV_sumCoefficients (fun n => g^(n+1) • ν n) he) S)) := by
  apply referencePlanar_frameLimit_of_orderwise_dominated μ ν g hg hu hs he b hb hbound
  intro n S _
  exact referencePlanar_setwise_tendsto_of_variation _ _ (hlim n) S

/-- The weighted geometric endpoint estimates discharge orderwise convergence
in the adapted frame series. -/
theorem referencePlanar_frameLimit_of_weighted_geometric
    {X : Type*} [MeasurableSpace X]
    (μ : ℕ → ℕ → VectorMeasure X ℂ) (ν : ℕ → VectorMeasure X ℂ)
    (g : ℂ) (hg : g ≠ 0)
    (hu : ∀ N, (∑' n, (g^n • μ N n).variation univ) ≠ ⊤)
    (hs : ∀ N, (∑' n, (g^(n+1) • μ N n).variation univ) ≠ ⊤)
    (he : (∑' n, (g^(n+1) • ν n).variation univ) ≠ ⊤)
    (b : ℕ → ℝ) (hb : Summable b)
    (hbound : ∀ N n S, ‖(g^(n+1) • μ N n) S‖ ≤ b n)
    (w : X → ℝ≥0∞) (hw : ∀ x, 1 ≤ w x)
    (A : ℕ → ℝ≥0∞) (hA : ∀ n, A n ≠ ⊤) (θ : ℝ≥0∞) (hθ : θ < 1)
    (hlim : ∀ n N, (∫⁻ x, w x ∂(ν n - μ N n).variation) ≤ A n * θ^N) :
    ∀ S, MeasurableSet S → Tendsto
      (fun N => referenceUV_sumCoefficients (fun n => g^n • μ N n) (hu N) S) atTop
      (nhds ((g⁻¹ • referenceUV_sumCoefficients (fun n => g^(n+1) • ν n) he) S)) := by
  apply referencePlanar_frameLimit_of_variation_dominated μ ν g hg hu hs he b hb hbound
  intro n
  exact referencePlanar_scaledVariation_tendsto_of_weighted_geometric
    (fun N => μ N n) (ν n) w hw (A n) θ (hA n) hθ (g^(n+1)) (hlim n)

end TiltedIsing.Impl.RG
