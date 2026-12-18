-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3CompactStatement
import TiltedIsing.Impl.Reference.C3SeedChiralitySupport
import TiltedIsing.Impl.Reference.C3SeedVolumeUniqueness

/-! # Separate chirality conservation of the compact-width UV seed -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The cutoff and volume estimates of the compact-width endpoint
preserve separate chirality conservation at every occupied coupling
and source order. -/
theorem routeBReferenceUVCoefficient_eq_zero_of_compactLimits
    {r f m : ℕ} (hlabels : 0 < r + m) (width : ℝ) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (χ : Fin m → Bool)
    (α : Fin f → Bool × Bool) (anchor : Fin f ⊕ Fin m)
    (ω : Bool)
    (hα : (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0)
    (U : Set.Ici (1 : ℝ) → ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (C δ : ℝ≥0∞) (hC : C ≠ ⊤) (hδ : 0 < δ)
    (hUV : ∀ (L : Set.Ici (1 : ℝ)) M, let hL := zero_lt_one.trans_le L.property
      letI : Fact (0 < L.val) := ⟨hL⟩
      (∑' k, δ ^ k * VectorMeasure.etvDist (U L k)
        (nativeUVC3TopCoefficient L width hL hw top 0 M k χ α anchor)) ≤
          C * (3/4 : ℝ≥0∞) ^ M)
    (hplane : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
      VectorMeasure.etvDist (U L r) V ≤ ε) :
    V = 0 := by
  apply packet7C3PlaneCoefficient_eq_zero_of_retainedChiralityCharge hlabels width hw top 0
    χ α anchor ω hα (fun L => U L r) V
  · intro L
    let hL := zero_lt_one.trans_le L.property
    letI : Fact (0 < L.val) := ⟨hL⟩
    exact packet7C3Seed_orderCutoff_tendsto_of_geometric (U L) _ hδ hC (hUV L) r
  · exact ENNReal.tendsto_nhds_zero.mpr hplane

end TiltedIsing.Impl.Reference
