-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedRestartMeasures
import all TiltedIsing.Impl.Reference.C3QuarticOccupiedRestartMeasures
import Mathlib.Tactic

/-! # Identifying the sampled and native UV measures -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

/-- The geometric cutoff estimate in the sampled seed package implies
the fixed-order cutoff limit used by the native restart readout. -/
theorem packet7C3Seed_orderCutoff_tendsto_of_geometric
    {X : Type*} [MeasurableSpace X] (U : ℕ → VectorMeasure X ℂ)
    (C : ℕ → ℕ → VectorMeasure X ℂ) {δ A : ℝ≥0∞}
    (hδ : 0 < δ) (hA : A ≠ ⊤)
    (hBound : ∀ M, (∑' r, δ^r * VectorMeasure.etvDist (U r) (C M r)) ≤
      A * (3/4 : ℝ≥0∞)^M) (r : ℕ) :
    Tendsto (fun M => VectorMeasure.etvDist (U r) (C M r)) atTop (𝓝 0) := by
  let d : ℝ≥0∞ := min δ 1
  have hd : 0 < d := lt_min hδ zero_lt_one
  have hd' : d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine tendsto_etvDist_of_weightedCutoff (U r) (fun M => C M r) (fun _ => 1)
    (fun _ => le_rfl) (d^r) A (pow_ne_zero _ hd.ne') (ENNReal.pow_ne_top hd') hA ?_
  intro M
  rw [lintegral_one, ← VectorMeasure.etvDist]
  exact (mul_le_mul' (pow_le_pow_left' (min_le_left δ 1) r) le_rfl).trans
    ((ENNReal.le_tsum (f := fun k => δ^k * VectorMeasure.etvDist (U k) (C M k)) r).trans
      (hBound M))

/-- The volume limit of a pinned coefficient is independent of which
construction provided its fixed-period cutoff limit. The signed
coefficient at each cutoff is required to be the same. -/
theorem packet7C3Seed_plane_eq_of_iteratedCutoffLimits
    {X ι : Type*} [MeasurableSpace X] (l : Filter ι) [NeBot l]
    (C : ι → ℕ → VectorMeasure X ℂ) (U W : ι → VectorMeasure X ℂ)
    (V P : VectorMeasure X ℂ)
    (hU : ∀ L, Tendsto (fun M => VectorMeasure.etvDist (U L) (C L M)) atTop (𝓝 0))
    (hW : ∀ L, Tendsto (fun M => VectorMeasure.etvDist (W L) (C L M)) atTop (𝓝 0))
    (hV : Tendsto (fun L => VectorMeasure.etvDist (U L) V) l (𝓝 0))
    (hP : Tendsto (fun L => VectorMeasure.etvDist (W L) P) l (𝓝 0)) :
    V = P := by
  have hEq L : U L = W L := eq_of_etvDist_cutoffLimits _ _ (C L) (hU L) (hW L)
  have hSum := hV.add hP
  rw [zero_add] at hSum
  apply (VectorMeasure.etvDist_eq_zero_iff _ _).mp
  refine le_antisymm (ge_of_tendsto hSum (Eventually.of_forall fun L => ?_)) bot_le
  exact (VectorMeasure.etvDist_triangle V (U L) P).trans_eq
    (congrArg₂ (· + ·) (VectorMeasure.etvDist_comm V (U L))
      (congrArg (fun Q => VectorMeasure.etvDist Q P) (hEq L)))

/-- A common pin is preserved by convergence in total variation. -/
theorem packet7C3Seed_ae_of_tendsto_etvDist
    {X ι : Type*} [MeasurableSpace X] (l : Filter ι) [NeBot l]
    (U : ι → VectorMeasure X ℂ) (V : VectorMeasure X ℂ)
    (hV : Tendsto (fun i => VectorMeasure.etvDist V (U i)) l (𝓝 0))
    {p : X → Prop} (hU : ∀ᶠ i in l, ∀ᵐ x ∂(U i).variation, p x) :
    ∀ᵐ x ∂V.variation, p x := by
  rw [ae_iff]
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hV
  filter_upwards [hU] with i hi
  rw [ae_iff] at hi
  have h := VectorMeasure.variation_add_le (μ := V - U i) (ν := U i)
  rw [sub_add_cancel] at h
  calc
    V.variation {x | ¬p x} ≤ ((V - U i).variation + (U i).variation) {x | ¬p x} := h _
    _ = (V - U i).variation {x | ¬p x} := by rw [Measure.add_apply, hi, add_zero]
    _ ≤ VectorMeasure.etvDist V (U i) := measure_mono (subset_univ _)

end TiltedIsing.Impl.Reference
