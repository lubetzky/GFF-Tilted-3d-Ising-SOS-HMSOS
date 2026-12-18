-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumPinnedPair
public import TiltedIsing.Impl.Reference.PlanePlacementDilation
import Mathlib.Tactic

/-! # Dyadic transport of a signed history pushforward -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory

private theorem pinnedHistoryPushforward_apply_indicator
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (m : Measure Y) [SigmaFinite m] (D : X × Y → ℂ) (hD : Measurable D)
    (hInt : Integrable D (μ.variation.prod m))
    (keep : X × Y → Z) (hKeep : Measurable keep) {s : Set Z} (hs : MeasurableSet s) :
    pinnedHistoryPushforward μ m D keep s =
      ∫ᵛ x, (∫ y, s.indicator (fun _ => (1 : ℂ)) (keep (x, y)) * D (x, y) ∂m)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  have hT (z : Z) : ‖s.indicator (fun _ => (1 : ℂ)) z‖ ≤ 1 := by
    by_cases hz : z ∈ s <;> simp [hz]
  obtain ⟨hν, _, h⟩ := pinnedHistoryPushforward_spec μ m D hD hInt keep hKeep
  let : IsFiniteMeasure (pinnedHistoryPushforward μ m D keep).variation := hν
  have h := h _ (measurable_const.indicator hs) 1 hT
  rw [VectorMeasure.integral_indicator_const _ hs, ContinuousLinearMap.mul_apply', one_mul] at h
  exact h

/-- Halving the retained positions of a signed plane history gives the
pushforward on aligned incoming blocks, with one Jacobian of four per
tree displacement. The aligned density includes any scalar line factors. -/
theorem pinnedHistoryPushforward_half
    {X X' Z Z' : Type*} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Z]
    [MeasurableSpace Z'] {n : ℕ} (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (e : X ≃ᵐ X') (f : Z → Z') (hf : Measurable f)
    (D : X × (Fin n → ℝ × ℝ) → ℂ) (D' : X' × (Fin n → ℝ × ℝ) → ℂ)
    (keep : X × (Fin n → ℝ × ℝ) → Z) (keep' : X' × (Fin n → ℝ × ℝ) → Z')
    (hD : Measurable D) (hD' : Measurable D') (hKeep : Measurable keep)
    (hKeep' : Measurable keep')
    (hInt : Integrable D (μ.variation.prod volume))
    (hInt' : Integrable D' ((μ.map e).variation.prod volume))
    (hDensity : ∀ x y, D (x, y) = D' (e x, (1 / 2 : ℝ) • y))
    (hRetained : ∀ x y, f (keep (x, y)) = keep' (e x, (1 / 2 : ℝ) • y)) :
    (pinnedHistoryPushforward μ volume D keep).map f =
      (4 : ℝ)^n • pinnedHistoryPushforward (μ.map e) volume D' keep' := by
  let : IsFiniteMeasure (μ.map e).variation := by
    rw [e.measurableEmbedding.variation_map]
    infer_instance
  ext s hs
  rw [VectorMeasure.map_apply _ hf hs, smul_apply,
    pinnedHistoryPushforward_apply_indicator μ volume D hD hInt keep hKeep (hf hs),
    pinnedHistoryPushforward_apply_indicator (μ.map e) volume D' hD' hInt' keep' hKeep' hs,
    VectorMeasure.integral_map_equiv, ← VectorMeasure.integral_fun_smul]
  apply VectorMeasure.integral_congr_ae
  filter_upwards with x
  let F (y : Fin n → ℝ × ℝ) := s.indicator (fun _ => (1 : ℂ)) (keep' (e x, y)) * D' (e x, y)
  calc
    _ = ∫ y : Fin n → ℝ × ℝ, F ((1 / 2 : ℝ) • y) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [hDensity]
      dsimp only [F]
      rw [← hRetained]
      by_cases h : f (keep (x,y)) ∈ s <;> simp [h]
    _ = (4 : ℝ)^n • ∫ y, F y := integral_planeHistory_half_displacements F
    _ = _ := rfl

/-- Real engineering factors on the incoming measure pass through
the pinned coefficient, including when the factor vanishes. -/
theorem pinnedHistoryPushforward_real_smul
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (m : Measure Y) [SigmaFinite m]
    (D : X × Y → ℂ) (hD : Measurable D) (hInt : Integrable D (μ.variation.prod m))
    (keep : X × Y → Z) (hKeep : Measurable keep) (a : ℝ) :
    pinnedHistoryPushforward (a • μ) m D keep = a • pinnedHistoryPushforward μ m D keep := by
  have ha : Integrable D ((a • μ).variation.prod m) := by
    rw [VectorMeasure.variation_smul, Measure.prod_smul_left]
    exact hInt.smul_measure_nnreal
  ext s hs
  rw [smul_apply,
    pinnedHistoryPushforward_apply_indicator (a • μ) m D hD ha keep hKeep hs,
    pinnedHistoryPushforward_apply_indicator μ m D hD hInt keep hKeep hs,
    VectorMeasure.integral_smul_vectorMeasure]

end TiltedIsing.Impl.Reference.Packet7R1
