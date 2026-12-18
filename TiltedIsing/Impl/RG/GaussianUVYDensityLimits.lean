-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.VectorMeasure.TotalVariation
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Absolute continuity of variation limits in the quadratic UV route -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- A total-variation limit of absolutely continuous measures has
absolutely continuous variation. This also applies to restrictions to a fixed disc. -/
theorem packet8UV_variation_absolutelyContinuous_of_tendsto
    {ι X : Type*} [MeasurableSpace X] {l : Filter ι} [NeBot l]
    (m : Measure X) (W : ι → VectorMeasure X ℂ) (U : VectorMeasure X ℂ)
    (hW : ∀ᶠ i in l, (W i).variation ≪ m)
    (hlim : Tendsto (fun i => VectorMeasure.etvDist (W i) U) l (𝓝 0)) :
    U.variation ≪ m := by
  intro E hE
  by_contra hne
  have hpos : 0 < U.variation E := pos_iff_ne_zero.mpr hne
  have hev : ∀ᶠ i in l, VectorMeasure.etvDist (W i) U < U.variation E :=
    (tendsto_order.mp hlim).2 _ hpos
  obtain ⟨i, hi, hiE⟩ := (hev.and hW).exists
  have hvar : U.variation ≤ (U - W i).variation + (W i).variation := by
    nth_rw 1 [← sub_add_cancel U (W i)]
    exact VectorMeasure.variation_add_le
  apply (not_lt_of_ge _ hi)
  calc
    U.variation E ≤ ((U - W i).variation + (W i).variation) E := hvar E
    _ = (U - W i).variation E := by rw [Measure.add_apply, hiE hE, add_zero]
    _ ≤ VectorMeasure.etvDist U (W i) := measure_mono (Set.subset_univ E)
    _ = VectorMeasure.etvDist (W i) U := VectorMeasure.etvDist_comm U (W i)

