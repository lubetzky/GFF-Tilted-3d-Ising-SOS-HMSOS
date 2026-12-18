-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledQuadraticBranches
import TiltedIsing.Impl.Reference.LabelledTrimDifference
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import Mathlib.Tactic

/-! # Signed differences of ordinary quadratic Taylor branches -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- With the branch labels and torus held fixed, Taylor transport
charges the signed input difference in the pretrim norm. -/
theorem nativeQuadraticWrappedBranch_difference_mass_le
    (T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ)
    (μ ν : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (k p : ℕ) (m : ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) → ℝ) (hm : Measurable m)
    (dirs out : Fin 2 → List (Fin 2)) (horder : ordinaryJetOrder out = ordinaryJetOrder dirs + p) :
    let u (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := referenceUV_wrapReanchor T (.inl 0) x (.inl 1)
    let J (V : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
      (referencePlanar_p115_taylorJetMeasure k
        (referenceUV_wrappedCoefficientReanchor T (.inl 0) V) u m).map nativeQuadraticJetPin
    (∀ x, ‖m x‖ ≤ ‖u x‖^p) →
    ordinaryJetMass T κ ρ (r/2) (r/2) out (J μ-J ν) ≤
      ENNReal.ofReal ((1/2 : ℝ)^p * (((2*p).factorial : ℝ) / (κ/2)^(2*p))) *
        ordinaryJetMass T κ ρ (r/2) r dirs (μ-ν) := by
  intro u J hmom
  let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
  let pin := referenceUV_wrappedCoefficientReanchor (f := 2) (q := 0) T (.inl 0)
  let η := pin μ
  let θ := pin ν
  have : IsFiniteMeasure η.variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le T (.inl 0) μ)
  have : IsFiniteMeasure θ.variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le T (.inl 0) ν)
  have : IsFiniteMeasure (μ-ν).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hu : Measurable u :=
    (measurable_pi_apply (.inl 1 : Fin 2 ⊕ Fin 0)).comp (referenceUV_wrapReanchor_measurable T (.inl 0 : Fin 2 ⊕ Fin 0))
  have hT : 0 < T := Fact.out
  have hub (x : X) : ‖u x‖ ≤ T/2 := by
    let q := referenceUV_toSquareTorus T (x (.inl 1)-x (.inl 0))
    change ‖referenceUV_squareCellLift T q‖ ≤ T/2
    rw [referenceUV_squareCellLift_norm T hT, Prod.norm_def]
    exact max_le
      (by simpa only [abs_of_pos hT] using AddCircle.norm_le_half_period (p := T) hT.ne' (x := q.1))
      (by simpa only [abs_of_pos hT] using AddCircle.norm_le_half_period (p := T) hT.ne' (x := q.2))
  have hbound (x : X) : ‖m x‖ ≤ (T/2)^p :=
    (hmom x).trans (pow_le_pow_left₀ (norm_nonneg _) (hub x) p)
  have hη : Integrable m η.variation :=
    Integrable.of_bound hm.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound)
  have hθ : Integrable m θ.variation :=
    Integrable.of_bound hm.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound)
  have hJ : J (μ-ν) = J μ-J ν := by
    change (VectorMeasure.mapGm nativeQuadraticJetPin)
      (referencePlanar_p115_taylorJetMeasure k (pin (μ-ν)) u m) =
        (VectorMeasure.mapGm nativeQuadraticJetPin)
          (referencePlanar_p115_taylorJetMeasure k η u m) -
        (VectorMeasure.mapGm nativeQuadraticJetPin)
          (referencePlanar_p115_taylorJetMeasure k θ u m)
    have hpin : pin (μ-ν) = η-θ := map_sub pin μ ν
    rw [hpin, nativeLabelledTaylorJetMeasure_sub k η θ u hu m hm hη hθ, map_sub]
  rw [← hJ]
  exact nativeQuadraticWrappedBranch_mass_le T κ ρ r hr hκ (μ-ν) k p m hm dirs out horder hmom

end TiltedIsing.Impl.Reference.Packet7R1
