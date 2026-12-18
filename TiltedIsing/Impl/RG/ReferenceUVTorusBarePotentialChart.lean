-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBareReanchor
import Mathlib.Tactic

/-! # Transport of the bare potential-weighted base measure

The interaction between the two bare density sites
of a vertex depends only on their torus displacement. Re-pinning the
incoming bare law preserves the potential factors and their moduli.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Product of the periodic potential factors at the polarized vertices. -/
@[expose] noncomputable def referenceUV_barePotentialDensity {r q : ℕ} (L : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (x : ReferenceUVBarePositions r q) : ℂ :=
  ∏ i : Fin r, v (referenceUV_toSquareTorus L
    (x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1)))

private theorem barePotentialDensity_wrap {r q : ℕ} (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (k : Fin (2*r+q)) (x : ReferenceUVBarePositions r q) :
    referenceUV_barePotentialDensity L v (referenceUV_wrapReanchor L k x) =
      referenceUV_barePotentialDensity L v x := by
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  change referenceUV_toSquareTorus L (referenceUV_wrapReanchor L k x (referenceUV_barePair i 0)) -
      referenceUV_toSquareTorus L (referenceUV_wrapReanchor L k x (referenceUV_barePair i 1)) =
    referenceUV_toSquareTorus L (x (referenceUV_barePair i 0)) -
      referenceUV_toSquareTorus L (x (referenceUV_barePair i 1))
  simp only [referenceUV_wrapReanchor, Function.comp_apply, referenceUV_squareCellLift_quotient,
    referenceUV_relativeTorusPositions, show ∀ x y : ℝ × ℝ,
      referenceUV_toSquareTorus L (x-y) = referenceUV_toSquareTorus L x -
        referenceUV_toSquareTorus L y from fun _ _ => rfl]
  exact sub_sub_sub_cancel_right _ _ _

private theorem barePotentialDensity_integrable {r q : ℕ} (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (k : Fin (2*r+q)) :
    Integrable (referenceUV_barePotentialDensity L v) (referenceUV_bareHaarOnLift L k) := by
  let m (i : Fin (2*r+q)) : Measure (ℝ × ℝ) :=
    if i = k then Measure.dirac 0 else volume.restrict (Metric.closedBall 0 (L/2))
  have (i : Fin (2*r+q)) : IsFiniteMeasure (m i) := by
    unfold m
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hV : Continuous (referenceUV_barePotentialDensity (r := r) (q := q) L v) := by
    unfold referenceUV_barePotentialDensity
    apply continuous_finsetProd
    intro i _
    apply hv.comp
    apply (((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' L).comp continuous_snd)).comp
    exact (continuous_apply _).sub (continuous_apply _)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  change Integrable _ (Measure.pi m)
  apply Integrable.of_bound hV.measurable.stronglyMeasurable.aestronglyMeasurable (|C|^r)
  filter_upwards with x
  rw [referenceUV_barePotentialDensity, norm_prod,
    show |C|^r = ∏ _ : Fin r, |C| by simp]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  exact (hC _ (Set.mem_univ _)).trans (le_abs_self _)

/-- Re-pinning and reducing into the central square transports the
potential-weighted bare law and its variation to the new bare site. -/
theorem referenceUV_barePinnedMeasure_map_wrapReanchor {r q : ℕ} (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (j k : Fin (2*r+q)) :
    (referenceUV_barePinnedMeasure L v j).map (referenceUV_wrapReanchor L k) =
        referenceUV_barePinnedMeasure L v k ∧
      (referenceUV_barePinnedMeasure L v j).variation.map (referenceUV_wrapReanchor L k) =
        (referenceUV_barePinnedMeasure L v k).variation := by
  let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
  let m := referenceUV_bareHaarOnLift L j
  let m' := referenceUV_bareHaarOnLift L k
  let e := referenceUV_wrapReanchor L k
  have he : Measurable e := referenceUV_wrapReanchor_measurable L k
  have hmap : m.map e = m' := referenceUV_bareHaarOnLift_map_wrapReanchor L j k
  have hj : Integrable P m := barePotentialDensity_integrable L v hv j
  have hk : Integrable P m' := barePotentialDensity_integrable L v hv k
  have hP : ∀ x, P (e x) = P x := barePotentialDensity_wrap L v k
  change (m.withDensityᵥ P).map e = m'.withDensityᵥ P ∧
    (m.withDensityᵥ P).variation.map e = (m'.withDensityᵥ P).variation
  constructor
  · ext A hA
    rw [VectorMeasure.map_apply _ he hA, withDensityᵥ_apply hj (he hA),
      withDensityᵥ_apply hk hA, ← hmap, Measure.restrict_map he hA]
    rw [MeasureTheory.integral_map he.aemeasurable]
    · simp_rw [hP]
    · rw [← Measure.restrict_map he hA, hmap]
      exact hk.aestronglyMeasurable.restrict
  · rw [Measure.variation_withDensityᵥ hj, Measure.variation_withDensityᵥ hk]
    ext A hA
    rw [Measure.map_apply he hA, withDensity_apply _ (he hA), withDensity_apply _ hA,
      ← hmap, Measure.restrict_map he hA]
    rw [lintegral_map' _ he.aemeasurable]
    · simp_rw [hP]
    · rw [← Measure.restrict_map he hA, hmap]
      exact hk.aestronglyMeasurable.restrict.enorm

end TiltedIsing.Impl.RG
