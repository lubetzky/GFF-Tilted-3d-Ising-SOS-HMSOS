-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledSubsetIntegral
public import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import all TiltedIsing.Impl.Reference.LabelledSubsetIntegral
import all TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import all TiltedIsing.Impl.Reference.NativeUVInputC3BareIntegratedLog
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout

/-! # Retained-subset expansion for independent finite position measures -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach
open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The retained-subset expansion can be integrated against independently chosen
finite measures. In particular the plain direction may have unbounded spatial
support, since at each fixed window the Fourier jets are bounded. -/
theorem nativeOrdinaryCumulantIntegral_eq_retainedSubsets_of_finiteVariation
    {b : ℕ} {f : Fin b → ℕ} (c L T : ℝ) (a : ℂ)
    (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (ℝ × ℝ))
    (μ : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation]
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) :
    let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let V (y : Y) (i : Fin b) (l : Fin (f i)) :=
      nativeOrdinaryOccurrenceJet c L T a (β i l) (dirs i l) (y i (.inl l))
    let X (y : Y) (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) (V y i)
    let P (K : ∀ i, Finset (Fin (f i))) (y : Y) (i : Fin b) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l => if l ∈ K i then (0, phiGen (V y i l))
        else (nativeOrdinaryFastJet c L T a (β i l) (dirs i l) (y i (.inl l)), 0))
    let ν := referenceUV_coefficientProduct μ
    (∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C
          (fun i => splitAlg (substitute (X y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) =
      ∑ K : (∀ i, Finset (Fin (f i))), ∫ᵛ y, read (phiEmbed
        (gaussianCovarianceJointCumulant C (P K y))) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
  classical
  intro Y V X P ν
  let m := irDim c L
  let R : Algebra m →ₗ[ℂ] ℂ := read.comp (phiEmbed (m := m)).toLinearMap
  let J := ∀ i, Fin (f i) → Gen m
  let fast (g : J) (i : Fin b) (l : Fin (f i)) : GeneratorSpace m :=
    if (β i l).2 then ∑ j, g i l (phiIdx j false) • blackVector j
    else ∑ j, g i l (phiIdx j true) • whiteVector j
  let split (K : ∀ i, Finset (Fin (f i))) (g : J) (i : Fin b) (l : Fin (f i)) :=
    if l ∈ K i then (0, phiGen (g i l)) else (fast g i l, 0)
  let term (K : ∀ i, Finset (Fin (f i))) (g : J) := R
    (gaussianCovarianceJointCumulant C (fun i => ExteriorAlgebra.ιMulti ℂ (f i) (split K g i)))
  have hpoint (y : Y) : read (phiEmbed (gaussianCovarianceJointCumulant C
          (fun i => splitAlg (substitute (X y i))))) =
      ∑ K, read (phiEmbed (gaussianCovarianceJointCumulant C (P K y))) := by
    change R _ = ∑ K, R _
    have h := nativeOrdinaryLabelled_cumulant_eq_retainedSubsetSum c L T a C β dirs y
    dsimp only at h
    rw [show gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X y i))) =
      ∑ K, gaussianCovarianceJointCumulant C (P K y) from h, map_sum]
  let externalAddGroup : IsTopologicalAddGroup (Algebra m) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  let jointAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra m m) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  let externalSMul : ContinuousSMul ℂ (Algebra m) := algebraContinuousSMul _
  let jointSMul : ContinuousSMul ℂ (GaussianExternalAlgebra m m) := algebraContinuousSMul _
  have hterm (K : ∀ i, Finset (Fin (f i))) : Continuous (term K) := by
    apply R.continuous_of_finiteDimensional.comp
    apply referenceUV_gaussianCumulant_continuous_of_words
    intro i
    have hSplit (l : Fin (f i)) : Continuous (fun g : J => split K g i l) := by
      have hv : Continuous (fun g : J => g i l) := (continuous_apply l).comp (continuous_apply i)
      unfold split
      split_ifs
      · exact continuous_const.prodMk (phiGen.continuous_of_finiteDimensional.comp hv)
      · refine Continuous.prodMk ?_ continuous_const
        unfold fast
        split_ifs
        · exact continuous_finsetSum _ fun p _ =>
            ((continuous_apply (phiIdx p false)).comp hv).smul continuous_const
        · exact continuous_finsetSum _ fun p _ =>
            ((continuous_apply (phiIdx p true)).comp hv).smul continuous_const
    let E := Module.Basis.ExteriorAlgebra
      (((Pi.basisFun ℂ (Fin (2*m))).prod (Pi.basisFun ℂ (Fin (2*m)))).reindex finSumFinEquiv)
    have he : Continuous (fun g : J => E.equivFun (ExteriorAlgebra.ιMulti ℂ (f i) (split K g i))) :=
      continuous_pi fun u => wedgeCoord_continuous (E.coord u) _ hSplit
    simpa only [Function.comp_def, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using
      E.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp he
  choose B hB using fun i l => nativeOrdinaryOccurrenceJet_norm_le c L T a (β i l) (dirs i l)
  let D : Set J := Set.pi Set.univ fun i => Set.pi Set.univ fun l => Metric.closedBall 0 (B i l)
  have hD : IsCompact D := isCompact_univ_pi fun i => isCompact_univ_pi
    fun l : Fin (f i) => isCompact_closedBall _ _
  have hV (y : Y) : V y ∈ D := fun i _ l _ => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hB i l _
  have hContinuous : Continuous V := continuous_pi fun i => continuous_pi fun l =>
    (nativeOrdinaryOccurrenceJet_continuous c L T a (β i l) (dirs i l)).comp
      ((continuous_apply (Sum.inl l)).comp (continuous_apply i))
  let : IsFiniteMeasure ν.variation := referenceUV_coefficientProduct_finite μ
  have hInt (K : ∀ i, Finset (Fin (f i))) : ν.Integrable (fun y =>
      read (phiEmbed (gaussianCovarianceJointCumulant C (P K y)))) := by
    obtain ⟨M, hM⟩ := hD.exists_bound_of_continuousOn (hterm K).continuousOn
    change ν.Integrable (term K ∘ V)
    exact Integrable.of_bound ((hterm K).comp hContinuous).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun y => hM _ (hV y))
  simp only [hpoint]
  exact VectorMeasure.integral_finsetSum _ (fun K _ => hInt K)

end TiltedIsing.Impl.Reference.Packet7R1
