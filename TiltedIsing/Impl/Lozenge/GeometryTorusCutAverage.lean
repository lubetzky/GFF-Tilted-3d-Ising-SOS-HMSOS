-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic

/-! # Averaging translated parallelogram cuts

See the proof of Lemma 5.14 [`lem:torus-entropy-patches`]: the cut phases are uniform in the two period coordinates.
The boundary strip is enclosed by two circular coordinate strips.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set MeasureTheory Metric
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Uniform phases of the two sides of a fundamental parallelogram,
the proof of Lemma 5.14 [`lem:torus-entropy-patches`]. -/
abbrev TorusCutPhase := UnitAddCircle × UnitAddCircle

/-- Product of normalized Haar measures on the two cut coordinates. -/
def torusCutMeasure : Measure TorusCutPhase := volume.prod volume

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

instance : IsProbabilityMeasure torusCutMeasure := by
  unfold torusCutMeasure
  infer_instance

/-- The enclosing coordinate strips of width δ around the translated cut. -/
def torusCutStrips (x : TorusCutPhase) (δ : ℝ) : Set TorusCutPhase :=
  (closedBall x.1 δ ×ˢ univ) ∪ (univ ×ˢ closedBall x.2 δ)

theorem measurableSet_torusCutStrips (x : TorusCutPhase) (δ : ℝ) :
    MeasurableSet (torusCutStrips x δ) :=
  (measurableSet_closedBall.prod MeasurableSet.univ).union
    (MeasurableSet.univ.prod measurableSet_closedBall)

/-- Each vertex is in a coordinate boundary strip with probability at most 4δ. -/
theorem torusCutStrips_measure_le (x : TorusCutPhase) (δ : ℝ) :
    torusCutMeasure (torusCutStrips x δ) ≤ ENNReal.ofReal (4*δ) := by
  calc
    _ ≤ torusCutMeasure (closedBall x.1 δ ×ˢ univ) +
        torusCutMeasure (univ ×ˢ closedBall x.2 δ) := measure_union_le _ _
    _ = ENNReal.ofReal (min 1 (2*δ)) + ENNReal.ofReal (min 1 (2*δ)) := by
      simp [torusCutMeasure, Measure.prod_prod, AddCircle.volume_closedBall]
    _ ≤ ENNReal.ofReal (2*δ) + ENNReal.ofReal (2*δ) :=
      add_le_add (ENNReal.ofReal_le_ofReal (min_le_right _ _))
        (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    _ = ENNReal.ofReal (4*δ) := by
      by_cases hδ : 0 ≤ δ
      · rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 2*δ) (by positivity : 0 ≤ 2*δ)]
        congr 1
        ring
      · have h₂ : 2*δ ≤ 0 := by linarith
        have h₄ : 4*δ ≤ 0 := by linarith
        simp [ENNReal.ofReal_of_nonpos h₂, ENNReal.ofReal_of_nonpos h₄]

/-- Averaging the finite vertex loss over uniform cut phases, the proof of Lemma 5.14 [`lem:torus-entropy-patches`]. -/
theorem torusCutStrips_some_cut {V : Type*} (S : Finset V)
    (x : V → TorusCutPhase) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ τ : TorusCutPhase,
      ((S.filter fun v => τ ∈ torusCutStrips (x v) δ).card : ℝ) ≤ 4*δ*S.card := by
  let f : TorusCutPhase → ENNReal := fun τ =>
    ∑ v ∈ S, (torusCutStrips (x v) δ).indicator (fun _ => 1) τ
  have hm (v : V) : Measurable
      ((torusCutStrips (x v) δ).indicator (fun _ => (1 : ENNReal))) :=
    measurable_const.indicator (measurableSet_torusCutStrips _ _)
  have hf : Measurable f := Finset.measurable_sum S fun v _ => hm v
  obtain ⟨τ,hτ⟩ := exists_le_lintegral (μ := torusCutMeasure) hf.aemeasurable
  have hi : (∫⁻ τ, f τ ∂torusCutMeasure) ≤
      ENNReal.ofReal (4*δ*S.card) := by
    calc
      _ = ∑ v ∈ S, torusCutMeasure (torusCutStrips (x v) δ) := by
        rw [show f = fun τ => ∑ v ∈ S,
          (torusCutStrips (x v) δ).indicator (fun _ => (1:ENNReal)) τ from rfl,
          lintegral_finsetSum S (fun v _ => hm v)]
        exact Finset.sum_congr rfl fun v _ =>
          lintegral_indicator_one (measurableSet_torusCutStrips (x v) δ)
      _ ≤ ∑ _v ∈ S, ENNReal.ofReal (4*δ) :=
        Finset.sum_le_sum fun v _ => torusCutStrips_measure_le (x v) δ
      _ = _ := by
        simp [ENNReal.ofReal_mul (by positivity : 0 ≤ 4*δ), mul_comm]
  have he : f τ = (S.filter fun v => τ ∈ torusCutStrips (x v) δ).card := by
    simp only [f, Set.indicator_apply]
    rw [← Finset.sum_filter]
    simp
  refine ⟨τ, ?_⟩
  have hh := ENNReal.toReal_mono (by finiteness) (hτ.trans hi)
  simpa only [he, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity :
    0 ≤ 4*δ*(S.card:ℝ))] using hh

end
end TiltedIsing.Impl.Lozenge
