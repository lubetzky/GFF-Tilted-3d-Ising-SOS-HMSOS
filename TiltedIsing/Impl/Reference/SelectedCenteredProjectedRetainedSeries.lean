-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedExpansion
import all TiltedIsing.Impl.Reference.C3AnnularPositiveSeries
import all TiltedIsing.Impl.Reference.NativeUVInputC3BareIntegratedLog
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability

/-! # Integrating the retained subsets of the actual restored word -/

public section

open MeasureTheory
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The restored connected word paired against an outgoing test is a
sum over retained subsets. An individual retained subset is integrated
once, in its original slot order and with its original signed input
measure (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem nativeCentered_restoredCumulant_integral_eq_retainedSubsets
    {b : ℕ} {f : Fin b → ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) :
    let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let V (y : Y) (i : Fin b) (l : Fin (f i)) :=
      packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))
    let X (y : Y) (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) (V y i)
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    let P (K : ∀ i, Finset (Fin (f i))) (y : Y) (i : Fin b) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l => if l ∈ K i then (0, phiGen (V y i l))
        else (nativeCenteredFastProbe c L T a (β i l) (y i (.inl l)), 0))
    (∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C
          (fun i => splitAlg (substitute (X y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ∑ K : (∀ i, Finset (Fin (f i))), ∫ᵛ y, read (phiEmbed
        (gaussianCovarianceJointCumulant C (P K y))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  intro Y V X μ P
  let m := irDim c L
  let R : Algebra m →ₗ[ℂ] ℂ := read.comp (phiEmbed (m := m)).toLinearMap
  let Lterm (K : ∀ i, Finset (Fin (f i))) (y : Y) := R (gaussianCovarianceJointCumulant C (P K y))
  have hpoint (y : Y) : read (phiEmbed (gaussianCovarianceJointCumulant C
          (fun i => splitAlg (substitute (X y i))))) = ∑ K, Lterm K y := by
    change R (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X y i)))) = _
    rw [nativeCentered_cumulant_eq_retainedSubsetSum c L T a C β y, map_sum]
  let externalAddGroup : IsTopologicalAddGroup (Algebra m) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  let jointAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra m m) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  let externalSMul : ContinuousSMul ℂ (Algebra m) := algebraContinuousSMul _
  let jointSMul : ContinuousSMul ℂ (GaussianExternalAlgebra m m) := algebraContinuousSMul _
  have hterm (K : ∀ i, Finset (Fin (f i))) : Continuous (Lterm K) := by
    apply R.continuous_of_finiteDimensional.comp
    apply referenceUV_gaussianCumulant_continuous_of_words
    intro i
    let Z (l : Fin (f i)) (y : Y) : GeneratorSpace m × GeneratorSpace m :=
      if l ∈ K i then (0, phiGen (V y i l))
      else (nativeCenteredFastProbe c L T a (β i l) (y i (.inl l)), 0)
    have hZ (l : Fin (f i)) : Continuous (Z l) := by
      have hpos : Continuous (fun y : Y => y i (.inl l)) :=
        (continuous_apply _).comp (continuous_apply _)
      have hV : Continuous (fun y : Y => V y i l) :=
        (retainedPositionProbe_continuous c L T a (β i l)).comp hpos
      unfold Z
      split_ifs
      · exact continuous_const.prodMk (phiGen.continuous_of_finiteDimensional.comp hV)
      · refine Continuous.prodMk ?_ continuous_const
        unfold nativeCenteredFastProbe
        split_ifs
        · exact continuous_finsetSum _ fun p _ =>
            ((continuous_apply (phiIdx p false)).comp hV).smul continuous_const
        · exact continuous_finsetSum _ fun p _ =>
            ((continuous_apply (phiIdx p true)).comp hV).smul continuous_const
    let E := Module.Basis.ExteriorAlgebra
      (((Pi.basisFun ℂ (Fin (2*m))).prod (Pi.basisFun ℂ (Fin (2*m)))).reindex finSumFinEquiv)
    have he : Continuous (fun y : Y => E.equivFun (P K y i)) :=
      continuous_pi fun u => wedgeCoord_continuous (E.coord u) Z hZ
    simpa only [Function.comp_def, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using
      E.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp he
  have hInt (K : ∀ i, Finset (Fin (f i))) : μ.Integrable (Lterm K) :=
    referenceUV_torusRestoreProduct_integrable T U _ (hterm K)
  simp only [hpoint]
  exact VectorMeasure.integral_finsetSum _ (fun K _ => hInt K)

end TiltedIsing.Impl.Reference.Packet7R1
