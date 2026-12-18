-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledCoordinates
import all TiltedIsing.Impl.Reference.SelectedOrdinaryCumulantJet
import Mathlib.Tactic
import all TiltedIsing.Impl.Reference.C3AnnularPositiveSeries
import all TiltedIsing.Impl.Reference.NativeUVInputC3BareIntegratedLog
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability

/-! # Integrating the retained subsets of a restored labelled word -/

public section

open MeasureTheory
open scoped BigOperators
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem nativeOrdinaryOccurrenceJet_continuous
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (dirs : List (ℝ × ℝ)) :
    Continuous (nativeOrdinaryOccurrenceJet c L T a β dirs) := by
  unfold nativeOrdinaryOccurrenceJet
  refine continuous_finsetSum _ fun p _ => ?_
  have hphase : Continuous (fun x : ℝ × ℝ =>
      referenceDensityTorusRawFourierPhase T p.1.val (if β.2 then x else -x)) := by
    simp_rw [← retainedPhaseCLM_apply]
    exact (retainedPhaseCLM T p.1.val β.2).continuous
  by_cases hp : decide (p.2 = 1) = β.1
  · simp only [hp, ite_true]
    exact ((continuous_const.mul (Complex.continuous_exp.comp hphase)).mul
      continuous_const).smul continuous_const
  · simp only [hp, ite_false, zero_smul]
    exact continuous_const

/-- Expanding the native substitution before testing a coordinate gives
one term per retained subset. Every surviving probe stays in the original
occurrence order. The signed sum therefore carries no outgoing-degree
factorial from relabelling the same retained subset (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem nativeOrdinaryLabelled_cumulant_eq_retainedSubsetSum
    {b : ℕ} {f : Fin b → ℕ} (c L T : ℝ) (a : ℂ)
    (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (ℝ × ℝ))
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let V (i : Fin b) (l : Fin (f i)) :=
      nativeOrdinaryOccurrenceJet c L T a (β i l) (dirs i l) (y i (.inl l))
    let v (i : Fin b) (l : Fin (f i)) :=
      nativeOrdinaryFastJet c L T a (β i l) (dirs i l) (y i (.inl l))
    let X (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) (V i)
    let word (i : Fin b) (K : Finset (Fin (f i))) :=
      ExteriorAlgebra.ιMulti ℂ (f i)
        (fun l => if l ∈ K then (0, phiGen (V i l)) else (v i l, 0))
    gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X i))) =
      ∑ K : (∀ i, Finset (Fin (f i))), gaussianCovarianceJointCumulant C (fun i => word i (K i)) := by
  classical
  intro V v X word
  let G := GeneratorSpace (irDim c L)
  have hword (i : Fin b) : splitAlg (substitute (X i)) = ∑ K, word i K := by
    let F := (ExteriorAlgebra.ιMulti ℂ (f i) (M := G × G)).toMultilinearMap
    let slot (l : Fin (f i)) (h : Bool) : G × G :=
      if h then (0, phiGen (V i l)) else (v i l, 0)
    have hs (l : Fin (f i)) : (∑ h : Bool, slot l h) = (v i l, phiGen (V i l)) := by
      rw [Fintype.sum_bool]
      simp [slot]
    let e : (Fin (f i) → Bool) ≃ Finset (Fin (f i)) :=
      { toFun := fun m => Finset.univ.filter fun l => m l
        invFun := fun K l => decide (l ∈ K)
        left_inv := fun m => by
          funext l
          cases hl : m l <;> simp [hl]
        right_inv := fun K => by ext l; simp }
    have hsplit : splitAlg (substitute (X i)) = F (fun l => (v i l, phiGen (V i l))) := by
      simp only [X, substitute, splitAlg, ExteriorAlgebra.map_apply_ιMulti]
      change F (fun l => (LinearMap.prod xiGen phiGen) (shiftGen (V i l))) =
        F (fun l => (v i l, phiGen (V i l)))
      apply congrArg F
      funext l
      exact nativeOrdinary_split_shift_occurrenceJet c L T a (β i l) (dirs i l) (y i (.inl l))
    rw [hsplit]
    simp_rw [← hs]
    rw [F.map_sum]
    exact Fintype.sum_equiv e _ _ fun m => by
      suffices he : (fun l => slot l (m l)) =
          fun l => if l ∈ e m then (0, phiGen (V i l)) else (v i l, 0) by
        exact congrArg F he
      funext l
      cases hl : m l <;> simp [e, slot, hl]
  let M := firstSourceCumulantMultilinear (V := Fin b) (externalCovarianceFunctional (d := irDim c L) C)
  simp_rw [← firstSourceCumulantMultilinear_gaussian]
  change M (fun i => splitAlg (substitute (X i))) = ∑ K : (∀ i, Finset (Fin (f i))), M (fun i => word i (K i))
  simp_rw [hword]
  exact M.map_sum word

/-- The restored connected word paired against an outgoing test is a
sum over retained subsets. An individual retained subset is integrated
once, in its original slot order and with its original signed input
measure (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem nativeOrdinaryLabelled_restoredCumulant_integral_eq_retainedSubsets
    {b : ℕ} {f : Fin b → ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (ℝ × ℝ))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) :
    let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let V (y : Y) (i : Fin b) (l : Fin (f i)) :=
      nativeOrdinaryOccurrenceJet c L T a (β i l) (dirs i l) (y i (.inl l))
    let X (y : Y) (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) (V y i)
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    let P (K : ∀ i, Finset (Fin (f i))) (y : Y) (i : Fin b) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l => if l ∈ K i then (0, phiGen (V y i l))
        else (nativeOrdinaryFastJet c L T a (β i l) (dirs i l) (y i (.inl l)), 0))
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
    rw [nativeOrdinaryLabelled_cumulant_eq_retainedSubsetSum c L T a C β dirs y, map_sum]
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
  simp only [hpoint]
  exact VectorMeasure.integral_finsetSum _ (fun K _ => hInt K)

end TiltedIsing.Impl.Reference.Packet7R1
