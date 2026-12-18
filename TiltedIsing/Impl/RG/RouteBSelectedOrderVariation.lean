-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceScalarWindowLimit
import all TiltedIsing.Impl.RG.RouteBReferenceScalarWindowLimit

/-! # Tested limits on logarithmic-order fibres -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- A common variation price controls each tested order sum. The same price
gives a summable envelope across orders and permits passage to the limit on
every fibre of the order map. -/
theorem routeB_testedOrderSums_tendsto_of_variation
    {ι I X : Type*} [MeasurableSpace X] {l : Filter ι} [l.IsCountablyGenerated]
    (order : I → ℕ) (μ : ι → I → VectorMeasure X ℂ) (ν : I → VectorMeasure X ℂ)
    (T : ι → I → X → ℂ) (T₀ : I → X → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ᶠ i in l, ∀ o, Measurable (T i o) ∧ ∀ x, ‖T i o x‖ ≤ C)
    (hLim : ∀ o x, Tendsto (fun i => T i o x) l (𝓝 (T₀ o x)))
    (p : I → ℝ≥0∞) (hp : (∑' o, p o) ≠ ⊤)
    (hμ : ∀ᶠ i in l, ∀ o, (μ i o).variation univ ≤ p o)
    (hν : ∀ o, (ν o).variation univ ≤ p o)
    (hVar : ∀ o, Tendsto (fun i => VectorMeasure.etvDist (μ i o) (ν o)) l (𝓝 0)) :
    let F (n : ℕ) := {o // order o = n}
    let value (i : ι) (n : ℕ) := ∑' o : F n, ∫ᵛ x, T i o.val x ∂[Bmul; μ i o.val]
    let limit (n : ℕ) := ∑' o : F n, ∫ᵛ x, T₀ o.val x ∂[Bmul; ν o.val]
    let bound (n : ℕ) := ∑' o : F n, (C * ‖Bmul‖) * (p o.val).toReal
    Summable bound ∧ (∀ᶠ i in l, ∀ n, ‖value i n‖ ≤ bound n) ∧
      ∀ n, Tendsto (fun i => value i n) l (𝓝 (limit n)) := by
  intro F value limit bound
  have hPrice : Summable (fun o => (C * ‖Bmul‖) * (p o).toReal) :=
    (ENNReal.summable_toReal hp).mul_left _
  have hFin (o : I) : p o ≠ ⊤ := ne_top_of_le_ne_top hp (ENNReal.le_tsum o)
  refine ⟨(hPrice.hasSum.tsum_fiberwise order).summable, ?_, ?_⟩
  · filter_upwards [hT, hμ] with i hi hMass n
    have hNorm (o : F n) :
        ‖∫ᵛ x, T i o.val x ∂[Bmul; μ i o.val]‖ ≤
          (C * ‖Bmul‖) * (p o.val).toReal := by
      let : IsFiniteMeasure (μ i o.val).variation :=
        ⟨(hMass o.val).trans_lt (lt_top_iff_ne_top.mpr (hFin o.val))⟩
      exact (VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ (hi o.val).2)).trans
        (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hFin o.val) (hMass o.val))
          (mul_nonneg hC (norm_nonneg _)))
    have hFibre := hPrice.comp_injective (Subtype.val_injective (p := fun o => order o = n))
    have hSum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hNorm hFibre
    exact (norm_tsum_le_tsum_norm hSum).trans (hSum.tsum_le_tsum hNorm hFibre)
  · intro n
    refine tendsto_signedOccurrenceSum_of_variation
      (fun i (o : F n) => μ i o.val) (fun o => ν o.val)
      (fun i o => T i o.val) (fun o => T₀ o.val) hC
      (hT.mono fun _ h o => h o.val) (fun o => hLim o.val)
      (fun o => p o.val) ?_ (hμ.mono fun _ h o => h o.val)
      (fun o => hν o.val) (fun o => hVar o.val)
    exact ne_top_of_le_ne_top hp (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
