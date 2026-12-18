-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowProfileCumulant
import all TiltedIsing.Impl.Reference.NativeSuccessorMixedPair

/-! # A marked cumulant as the finite sum over its retained field subsets -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The signed cumulant of fully restored vertices splits over the
retained field subsets under the original bounded source tests. -/
theorem packet8_finiteWindow_profileCumulant_integral_eq_retainedSubsets
    {b : ℕ} {f src : Fin b → ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (ℝ × ℝ))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (profile : ∀ i, (Fin (f i) ⊕ Fin (src i) → ℝ × ℝ) → ℂ)
    (hProfile : ∀ i, Measurable (profile i)) (B : Fin b → ℝ)
    (hB : ∀ i y, ‖profile i y‖ ≤ B i)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) :
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let V (y : Y) (i : Fin b) (l : Fin (f i)) :=
      nativeOrdinaryOccurrenceJet c L T a (β i l) (dirs i l) (y i (.inl l))
    let X (y : Y) (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) (V y i)
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    let P (K : ∀ i, Finset (Fin (f i))) (y : Y) (i : Fin b) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l => if l ∈ K i then (0, phiGen (V y i l))
        else (nativeOrdinaryFastJet c L T a (β i l) (dirs i l) (y i (.inl l)), 0))
    let G (y : Y) := ∏ i, profile i (y i)
    (∫ᵛ y, G y * read (phiEmbed (gaussianCovarianceJointCumulant C
          (fun i => splitAlg (substitute (X y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ∑ K : (∀ i, Finset (Fin (f i))), ∫ᵛ y, G y * read (phiEmbed
        (gaussianCovarianceJointCumulant C (P K y))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  intro Y V X μ P G
  let m := irDim c L
  let R : Algebra m →ₗ[ℂ] ℂ := read.comp (phiEmbed (m := m)).toLinearMap
  let Lterm (K : ∀ i, Finset (Fin (f i))) (y : Y) := R (gaussianCovarianceJointCumulant C (P K y))
  have hpoint (y : Y) : read (phiEmbed (gaussianCovarianceJointCumulant C
          (fun i => splitAlg (substitute (X y i))))) = ∑ K, Lterm K y := by
    change R (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X y i)))) = _
    have he : gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X y i))) =
        ∑ K, gaussianCovarianceJointCumulant C (P K y) :=
      nativeOrdinaryLabelled_cumulant_eq_retainedSubsetSum c L T a C β dirs
        (fun i => Sum.elim (fun l => y i (.inl l)) Fin.elim0)
    rw [he, map_sum]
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
      else (nativeOrdinaryFastJet c L T a (β i l) (dirs i l) (y i (.inl l)), 0)
    have hZ (l : Fin (f i)) : Continuous (Z l) := by
      have hpos : Continuous (fun y : Y => y i (.inl l)) :=
        (continuous_apply _).comp (continuous_apply _)
      have hV : Continuous (fun y : Y => V y i l) :=
        (nativeOrdinaryOccurrenceJet_continuous c L T a (β i l) (dirs i l)).comp hpos
      unfold Z
      split_ifs
      · exact continuous_const.prodMk (phiGen.continuous_of_finiteDimensional.comp hV)
      · refine Continuous.prodMk ?_ continuous_const
        unfold nativeOrdinaryFastJet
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
  have hG : Measurable G :=
    Finset.measurable_prod _ fun i _ => (hProfile i).comp (measurable_pi_apply i)
  have hGb (y : Y) : ‖G y‖ ≤ ∏ i, max 0 (B i) := by
    simp only [G, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
      (hB i (y i)).trans (le_max_right _ _)
  have hIG (K : ∀ i, Finset (Fin (f i))) : μ.Integrable (fun y => G y * Lterm K y) :=
    (hInt K).bdd_mul hG.aestronglyMeasurable (Filter.Eventually.of_forall hGb)
  simp_rw [hpoint, Finset.mul_sum]
  exact VectorMeasure.integral_finsetSum _ (fun K _ => hIG K)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
