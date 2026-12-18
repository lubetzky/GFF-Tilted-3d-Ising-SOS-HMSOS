-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedTreeIntegral
import all TiltedIsing.Impl.Reference.C3WardVacuumIntegratedRows
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality

/-! # Integrability of the retained-position marked tree readout -/

public section

open MeasureTheory Metric
open scoped Matrix.Norms.Elementwise

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Bounded measurable fast contractions and surviving vectors suffice for
integrability of the finite marked-tree readout against a finite measure.
This also applies with a different ordered set of surviving slots in
each term of the occupied cumulant. -/
theorem packet7C3_markedTree_integrable_of_bounded
    {X V : Type*} [MeasurableSpace X] [Fintype V] [LinearOrder V] {m q t d : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (u : Finset (Fin (2*d)))
    (C : X → Matrix (Fin m) (Fin m) ℂ) (e : X → Fin t → GeneratorSpace d)
    (hC : Measurable C) (he : Measurable e)
    (B : ℝ) (hBound : ∀ x, max ‖C x‖ ‖e x‖ ≤ B)
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] :
    μ.Integrable (fun x => gaussianMarkedTreeCoefficient a b w (e x) (C x) u) := by
  let Y := (Fin m → Fin m → ℂ) × (Fin t → GeneratorSpace d)
  let F (y : Y) := gaussianMarkedTreeCoefficient a b w y.2 y.1 u
  have hF : Continuous F := by
    unfold F gaussianMarkedTreeCoefficient
    apply continuous_finsetSum
    intro S hS
    apply continuous_finsetSum
    intro H _
    let D (y : Y) := (show Matrix (Fin m) (Fin m) ℂ from y.1).submatrix b w
    have hD : Continuous D := continuous_matrix fun i j =>
      (continuous_apply (w j)).comp ((continuous_apply (b i)).comp continuous_fst)
    have hE : Continuous (fun y : Y => (monomialBasis d).coord u
        (ExteriorAlgebra.ιMulti ℂ t y.2)) :=
      coordContinuous_ιMulti (fun i => (continuous_apply i).comp continuous_snd) u
    simp only [map_smul, smul_eq_mul]
    exact ((continuous_const.mul ((wardVacuumContractionProduct_continuous H).comp hD)).mul
      ((wardVacuumResidualIntegral_continuous S hS a.blackVertex a.whiteVertex H).comp hD)).mul hE
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Y) B).exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.of_bound (hF.measurable.comp (hC.prodMk he)).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => hM (C x,e x) ?_)
  exact mem_closedBall.mpr ((dist_zero_right _).trans_le (hBound x))

end TiltedIsing.Impl.Reference
