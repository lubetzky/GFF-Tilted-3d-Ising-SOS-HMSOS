-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletMarkedTaylor
import TiltedIsing.Impl.RG.CoefficientRgSourceResponse
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! # The selected ultraviolet Taylor readout under enlargement of the source set -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Enlarging the source set preserves the ordered UV readout at the original
labelled edges, including repetitions. The enlargement is extension by zero. -/
theorem physicalT3_nativeUV_outerTaylor_eq_of_sourceSubset
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (hMarked : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    {F E : Finset CoefficientRgEdge} (hFE : F ⊆ E) {m : ℕ} (e : Fin m → F) :
    coefficientRgSourceTaylorReadout (coefficientRgFirstStepUltravioletSource w F) e =
      coefficientRgSourceTaylorReadout (coefficientRgFirstStepUltravioletSource w E)
        (fun i => ⟨(e i).val, hFE (e i).property⟩) := by
  classical
  let ext : CoefficientRgFiniteSource F →L[ℂ] CoefficientRgFiniteSource E :=
    ContinuousLinearMap.pi fun j =>
      if h : j.val ∈ F then ContinuousLinearMap.proj (⟨j.val,h⟩ : F) else 0
  have hExt (A : CoefficientRgFiniteSource F) : ext A = coefficientRgSourceExtend hFE A := by
    ext j
    rcases em (j.val ∈ F) with hj | hj <;>
      simp [ext, coefficientRgSourceExtend, hj]
  let lift (i : Fin m) : E := ⟨(e i).val, hFE (e i).property⟩
  have hDir (i : Fin m) : ext (Pi.single (e i) (1 : ℂ)) = Pi.single (lift i) 1 := by
    rw [hExt]
    ext j
    by_cases hj : j = lift i
    · subst j
      simp [coefficientRgSourceExtend, lift, (e i).property]
    · have hne : j.val ≠ (e i).val := fun h => hj (Subtype.ext h)
      simp only [coefficientRgSourceExtend, Pi.single_eq_of_ne hj]
      split
      · exact Pi.single_eq_of_ne (fun h => hne (congrArg Subtype.val h)) 1
      · rfl
  obtain ⟨P,hP⟩ := coefficientRgUltraviolet_hasPowerSeries_of_markedNorm w a c ρ hρ hMarked E
  have hP₀ : HasFPowerSeriesOnBall (coefficientRgFirstStepUltravioletSource w E) P
      (ext (0 : CoefficientRgFiniteSource F)) (ENNReal.ofReal (ρ : ℝ)) := by
    rwa [map_zero]
  have hSeries := hP₀.compContinuousLinearMap (u := ext)
  have hEq : coefficientRgFirstStepUltravioletSource w E ∘ ext =
      coefficientRgFirstStepUltravioletSource w F :=
    funext fun A => (congrArg (coefficientRgFirstStepUltravioletSource w E) (hExt A)).trans
      (coefficientRgFirstStepUltravioletSource_extend w hFE A)
  unfold coefficientRgSourceTaylorReadout
  rw [← hEq, hSeries.iteratedFDeriv_eq_sum_of_completeSpace,
    hP.iteratedFDeriv_eq_sum_of_completeSpace]
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  change P m (fun i => ext (Pi.single (e (τ i)) 1)) = P m (fun i => Pi.single (lift (τ i)) 1)
  simp_rw [hDir]

end TiltedIsing.Impl.RG.Packet3
