-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedChoices
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedReadout
import all TiltedIsing.Impl.Reference.C3WardVacuumIntegratedRows
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality

/-! # Integration of signed shell rows with their surviving Fourier probes -/

public section

open MeasureTheory Metric
open scoped Matrix.Norms.Elementwise

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Integrate each signed connected row against the same finite complex
measure. The varying exterior factor stays inside the integral with the
tree propagators and the residual determinant. -/
theorem packet7C3_integral_markedTree_eq_sum_of_bounded
    {X V : Type*} [MeasurableSpace X] [Fintype V] [LinearOrder V] {m q t d : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (u : Finset (Fin (2*d)))
    (C : X → Matrix (Fin m) (Fin m) ℂ) (e : X → Fin t → GeneratorSpace d)
    (hC : Measurable C) (he : Measurable e)
    (B : ℝ) (hBound : ∀ x, max ‖C x‖ ‖e x‖ ≤ B)
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] :
    let row (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length) (x : X) :=
      (monomialBasis d).coord u
        (((a.wickSign * (contractionHistorySign H : ℂ)) *
          contractionCovarianceProduct ((C x).submatrix b w) H *
          (∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix S a.blackVertex a.whiteVertex ((C x).submatrix b w) s H).det)) •
          ExteriorAlgebra.ιMulti ℂ t (e x))
    (∫ᵛ x, gaussianMarkedTreeCoefficient a b w (e x) (C x) u
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ∑ S ∈ wickSpanningTrees (V := V),
        ∑ H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          ∫ᵛ x, row S H x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro row
  let Y := (Fin m → Fin m → ℂ) × (Fin t → GeneratorSpace d)
  have hRow (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
      (H : ContractionHistory q S.toList.length) : μ.Integrable (row S H) := by
    let Sub (y : Y) : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => y.1 (b i) (w j)
    let F (y : Y) :=
      ((a.wickSign * (contractionHistorySign H : ℂ)) *
        contractionCovarianceProduct (Sub y) H *
        (∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S a.blackVertex a.whiteVertex (Sub y) s H).det)) *
        (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ t y.2)
    have hSub : Continuous Sub :=
      continuous_matrix fun i j => (continuous_apply (w j)).comp
        ((continuous_apply (b i)).comp continuous_fst)
    have hExt : Continuous (fun y : Y =>
        (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ t y.2)) :=
      coordContinuous_ιMulti (fun i => (continuous_apply i).comp continuous_snd) u
    have hF : Continuous F :=
      ((continuous_const.mul ((wardVacuumContractionProduct_continuous H).comp hSub)).mul
        ((wardVacuumResidualIntegral_continuous S hS a.blackVertex a.whiteVertex H).comp hSub)).mul hExt
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Y) B).exists_bound_of_continuousOn hF.continuousOn
    have hEq : row S H = fun x => F (C x,e x) := by
      funext x
      simp only [row, F, map_smul, smul_eq_mul]
      rfl
    rw [hEq]
    refine Integrable.of_bound (hF.measurable.comp (hC.prodMk he)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => hM (C x,e x) ?_)
    exact mem_closedBall.mpr ((dist_zero_right _).trans_le (hBound x))
  simp only [gaussianMarkedTreeCoefficient]
  rw [VectorMeasure.integral_finsetSum _ (fun S hS =>
    VectorMeasure.Integrable.fun_finsetSum _ (fun H _ => hRow S hS H))]
  exact Finset.sum_congr rfl fun S hS =>
    VectorMeasure.integral_finsetSum _ (fun H _ => hRow S hS H)

end TiltedIsing.Impl.Reference
