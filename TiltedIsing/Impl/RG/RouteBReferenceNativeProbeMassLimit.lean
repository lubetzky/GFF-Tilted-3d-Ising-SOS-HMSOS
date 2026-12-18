-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledComparisonNorm
import TiltedIsing.Impl.Reference.SquareChartSourceDegree

/-! # Incoming field normalization in the period comparison -/

public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The weighted period difference converges to zero after the incoming
field normalization. The required degree price is the same for the
actual and the fixed incoming words. -/
theorem routeB_nativeProbe_scaled_difference_tendsto
    {ι I : Type*} {m : ℕ} {l : Filter ι}
    (f : I → ℕ) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (T : ι → ℝ) (κ ρ R b : ℝ) (hρ : 0 ≤ ρ) (hR : 0 ≤ R)
    (hb : 1 ≤ b) (d : ℂ) (hd : ‖d‖ ≤ b)
    (U V : ι → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hCmp : Tendsto (fun L => nativeJetFamilyMassAt f (T L) κ ρ R R dirs (U L - V L)) l (𝓝 0)) :
    Tendsto (fun L => nativeJetFamilyMassAt f (T L) κ (ρ / Real.sqrt b) R R dirs
      (fun i => d^(f i/2) • (U L i - V L i))) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCmp
    (fun _ => bot_le) fun L => ?_
  unfold nativeJetFamilyMassAt
  by_cases hT : 0 < R * T L
  · simp only [dite_eq_left hT, nativeJetFamilyMass]
    letI : Fact (0 < R * T L) := ⟨hT⟩
    exact ENNReal.tsum_le_tsum fun i =>
      nativeSquareSource_inputDegreeReserve (T L) κ ρ R R b hR hρ hb d hd (dirs i)
        (U L i - V L i)
  · simp [hT]

end TiltedIsing.Impl.Reference.Packet7R1
