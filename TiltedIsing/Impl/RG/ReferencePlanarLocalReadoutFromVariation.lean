-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPlacedHistoryComparison
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusLocalReadout
import Mathlib.Tactic

/-! # Local tests controlled by the scaled quotient variation -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The scaled quotient Steiner weight dominates the constant test and
the displacement of any one retained coordinate on the central lift. -/
theorem referencePlanar_scaledTorus_localTest_le_weight
    {I : Type*} [Fintype I] [Nonempty I]
    (L s κ : ℝ) [Fact (0 < s*L)] (hκ : 0 ≤ κ)
    (x : I → ℝ × ℝ) (a b : I) :
    let q := fun i => referenceUV_toSquareTorus (s*L) (s • x i)
    ENNReal.ofReal (1 + ‖referenceUV_squareCellLift (s*L) (q a - q b)‖) ≤
      referenceUV_torusSteinerWeight (s*L) κ (fun i => s • x i) := by
  classical
  intro q
  let X := Finset.univ.image q
  have hX : X.Nonempty := Finset.univ_nonempty.image q
  have ha : q a ∈ (X : Set (ReferenceUVSquareTorus (s*L))) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hb : q b ∈ (X : Set (ReferenceUVSquareTorus (s*L))) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hd : ‖referenceUV_squareCellLift (s*L) (q a-q b)‖ ≤ Metric.diam (X : Set (ReferenceUVSquareTorus (s*L))) := by
    rw [referenceUV_squareCellLift_norm _ Fact.out, ← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem X.finite_toSet.isBounded ha hb
  change ENNReal.ofReal _ ≤ ENNReal.ofReal (referenceUV_steinerWeight κ X)
  apply ENNReal.ofReal_le_ofReal
  unfold referenceUV_steinerWeight
  calc
    _ ≤ 1 + Metric.diam (X : Set (ReferenceUVSquareTorus (s*L))) := by linarith
    _ ≤ (1 + Metric.diam (X : Set (ReferenceUVSquareTorus (s*L))))^2 := by
      nlinarith [Metric.diam_nonneg (s := (X : Set (ReferenceUVSquareTorus (s*L))))]
    _ ≤ _ := le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity [referenceUV_steinerLength_nonneg X hX]))

/-- A real local test dominated by the scaled quotient weight has a
readout difference bounded by variation in exactly that weight. -/
theorem referencePlanar_scaledTorus_localMoment_sub_le_of_variation
    {I : Type*} [Fintype I] [Nonempty I]
    (L s κ : ℝ) [Fact (0 < s*L)]
    (T P : VectorMeasure (I → ℝ × ℝ) ℂ)
    [IsFiniteMeasure T.variation] [IsFiniteMeasure P.variation]
    (F : (I → ℝ × ℝ) → ℝ) (hF : Measurable F)
    (hb : ∀ x, ‖F x‖ₑ ≤ referenceUV_torusSteinerWeight (s*L) κ (fun i => s • x i)) :
    ‖referenceTorus_localMoment T F - referenceTorus_localMoment P F‖ₑ ≤
      ∫⁻ x, referenceUV_torusSteinerWeight (s*L) κ (fun i => s • x i) ∂(T-P).variation := by
  obtain ⟨K, hK, hW⟩ := referencePlanar_torusSteinerWeight_bounded (I := I) (s*L) κ
  have hBound (x) : ‖F x‖ ≤ K := by
    apply (ENNReal.ofReal_le_ofReal_iff hK).mp
    rw [ofReal_norm]
    exact (hb x).trans (hW _)
  have hI (μ : VectorMeasure (I → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
      μ.Integrable F :=
    Integrable.of_bound hF.aestronglyMeasurable K (Filter.Eventually.of_forall hBound)
  unfold referenceTorus_localMoment
  rw [← VectorMeasure.integral_sub_vectorMeasure (hI T) (hI P)]
  refine VectorMeasure.enorm_integral_le_lintegral_enorm_transpose.trans ?_
  simp only [VectorMeasure.variation_transpose_lsmul]
  exact lintegral_mono hb

end TiltedIsing.Impl.RG
