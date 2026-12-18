-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedSelectedHistory
public import TiltedIsing.Impl.RG.FiniteWindowStagedSelectedSubsets
public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedCoefficient
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSubset
import TiltedIsing.Impl.Reference.LabelledPeriodSigns

import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryWickDensity

/-! # Signed tests of positive balanced subsets -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock TwoRun
open TiltedIsing.Impl.Grassmann

/-- The Wick expansion of a positive balanced subset reads on the signed sum
of its absolute-position coefficient measures. -/
theorem stagedSelectedSubset_pair_eq_retainedCoefficient_atPrescribedRatio
    (w : Window) (ζ : ℂ) (j : ℕ) {r p : ℕ}
    (tt : Fin (r+1) → StagedTerm w) (o : Fin p ↪ Fin (r+1))
    (read : Alg (irDim (packet7InitialRadius w.D) w.L) →ₗ[ℂ] ℂ)
    (S : {S : ∀ i, Finset (Fin (tt i).f) //
      0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced (fun i => (tt i).β) S}) :
    let f (i : Fin (r+1)) := (tt i).f
    let β (i : Fin (r+1)) := (tt i).β
    let K := nativePositionRetainedSubsetOfSlots (fun i => (tt i).even_f) β S
    let c := packet7InitialRadius w.D
    let T := stagedTorus w
    let a := stagedFieldUnit w
    let Y := ∀ i, Pos (f i) 0
    let P (y : Y) (i : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
        if l ∈ S.val i then (0, phiGen (stagedJet w (β i l) ((tt i).rdirs l) (y i (.inl l))))
        else (nativeOrdinaryFastJet c w.L T a (β i l) ((tt i).rdirs l) (y i (.inl l)), 0))
    let ord (i : Fin (r+1)) := @decide (i ∈ Set.range o) (Classical.propDecidable _)
    (∫ᵛ y : Y, read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (stagedShellCov w j ζ))
      (P y))) ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
      (stagedVertexMeasure tt ord)]) =
      ∫ᵛ x, nativeOrdinaryLabelledRetainedRead c w.L T a read K.colors
        (fun l => (K.directions (fun i => (tt i).dirs) l).map ![(1,0),(0,1)]) (x ∘ Sum.inl)
        ∂[ContinuousLinearMap.mul ℝ ℂ; stagedMixedRetainedCoefficient_atPrescribedRatio w ζ j tt o K 1] := by
  classical
  intro f β K c T a Y P ord
  let : Fact (0 < packet7InitialRadius w.D / 2 * w.L) :=
    ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let zero : Fin p → ReferenceUVSquareTorus T := 0
  let dirs (i : Fin (r+1)) := (tt i).dirs
  let τ (x : Pos K.degree 0) :=
    nativeOrdinaryLabelledRetainedRead c w.L T a read K.colors
      (fun l => (K.directions dirs l).map ![(1,0),(0,1)]) (x ∘ Sum.inl)
  let A := K.occurrences
  let I := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let wpos (y : Y) : Pos K.degree 0 := Sum.elim
    (fun l => y (K.pick (.inr (.inr l))).1 (.inl (K.pick (.inr (.inr l))).2)) Fin.elim0
  let b (i : Fin K.pairs) := K.pick (.inl i)
  let e (i : Fin K.pairs) := K.pick (.inr (.inl i))
  let B (y : Y) i := y (b i).1 (.inl (b i).2)
  let W (y : Y) i := y (e i).1 (.inl (e i).2)
  let χ (i : Fin K.pairs) := (β (b i).1 (b i).2).1
  let ψ (i : Fin K.pairs) := (β (e i).1 (e i).2).1
  let d (i : Fin K.pairs) := dirs (b i).1 (b i).2
  let d' (i : Fin K.pairs) := dirs (e i).1 (e i).2
  let G := selectedTorusGeometryAtRatio w.D ζ j w.L
  let cov (y : Y) := G.covariance χ ψ (B y) (W y) d d'
  let F (H : I) (y : Y) := τ (wpos y) * nativePositionHistoryDensity A (cov y) H.1.val H.2.val
  have heq (y : Y) : read (phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal (stagedShellCov w j ζ)) (P y))) = ∑ H : I, F H y := by
    let place := Classical.choice (centeredProjected_placement_exists S.val)
    let y' (i : Fin (r+1)) : Pos (f i) 0 := Sum.elim (fun l => y i (.inl l)) Fin.elim0
    have hWick := auxiliaryRetainedSubset_eq_wickDensities_atRatio w.D w.L ζ j
      (fun i => (tt i).even_f) β dirs S.val place.val place.property.1 place.property.2 S.property.2 y'
    dsimp only at hWick
    let V (l : Fin K.degree) := stagedJet w (K.colors l)
      ((K.directions dirs l).map ![(1,0),(0,1)]) (wpos y (.inl l))
    have hWick' : gaussianCovarianceJointCumulant (Matrix.diagonal (stagedShellCov w j ζ)) (P y) =
        (∑ H : I, nativePositionHistoryDensity A (cov y) H.1.val H.2.val) •
          ExteriorAlgebra.ιMulti ℂ K.degree (fun l => phiGen (V l)) := hWick
    rw [hWick', map_smul, map_smul, smul_eq_mul, Finset.sum_mul]
    have hWedge : phiEmbed (ExteriorAlgebra.ιMulti ℂ K.degree (fun l => phiGen (V l))) =
        ExteriorAlgebra.ιMulti ℂ K.degree V := by
      simp only [phiEmbed, ExteriorAlgebra.map_apply_ιMulti]
      congr 1
      funext l
      exact labelled_phiEmbedGen_occurrenceJet c w.L T a _ _ _
    rw [hWedge]
    exact Finset.sum_congr rfl fun H _ => mul_comm _ _
  obtain ⟨hRead, B₀, hB₀⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c w.L T a
    read K.colors (fun l => (K.directions dirs l).map ![(1,0),(0,1)])
  have hτ : Measurable τ := hRead.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hBound (y : Pos K.degree 0) : ‖τ y‖ ≤ B₀ := hB₀ (y ∘ Sum.inl)
  have hImage (y : Pos K.degree 0) (k : Fin K.degree ⊕ Fin 0 → ℤ × ℤ) :
      τ (fun l => y l + referenceUV_imageDisplacement T (k l)) = referenceUV_liftSign k * τ y := by
    unfold τ nativeOrdinaryLabelledRetainedRead
    simp only [Function.comp_apply, nativeOrdinaryOccurrenceJet_add_image c w.L T
      (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)]
    rw [AlternatingMap.map_smul_univ, map_smul, smul_eq_mul]
    rfl
  let μ := referenceUV_coefficientProduct (stagedVertexMeasure tt ord)
  let : ∀ i, IsFiniteMeasure (stagedVertexMeasure tt ord i).variation :=
    stagedVertexMeasure_finite tt ord
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite _
  have hF (H : I) : μ.Integrable (F H) := by
    have hB : Measurable B := Measurable.of_eval fun l =>
      (measurable_pi_apply _).comp (measurable_pi_apply (b l).1)
    have hW : Measurable W := Measurable.of_eval fun l =>
      (measurable_pi_apply _).comp (measurable_pi_apply (e l).1)
    have hX : Measurable wpos := by
      apply Measurable.of_eval
      intro l
      cases l with
      | inl l => exact (measurable_pi_apply _).comp (measurable_pi_apply (K.pick (.inr (.inr l))).1)
      | inr l => exact l.elim0
    exact auxiliaryTestedHistory_integrable_atRatio w.D w.L ζ j A H μ χ ψ d d' B W hB hW (τ ∘ wpos)
      (hτ.comp hX) B₀ (fun y => hBound (wpos y))
  let row (H : I) := stagedMixedRetainedHistoryRow_atPrescribedRatio w ζ j tt o K H 1
  have hRow (H : I) : (row H).Integrable τ := by
    let : IsFiniteMeasure (row H).variation := (stagedMixedRetainedHistoryRow_spec_atPrescribedRatio w ζ j tt o K H 1).2.1
    exact Integrable.of_bound hτ.aestronglyMeasurable B₀ (.of_forall hBound)
  simp_rw [heq]
  change (∫ᵛ y, (∑ H : I, F H y) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
    ∫ᵛ x, τ x ∂[ContinuousLinearMap.mul ℝ ℂ; ∑ H : I, row H]
  rw [VectorMeasure.integral_finsetSum _ (fun H _ => hF H),
    VectorMeasure.integral_finsetSum_vectorMeasure (fun H _ => hRow H)]
  refine Finset.sum_congr rfl fun H _ => ?_
  have hz (i : Fin (r+1)) : stagedOrdinaryShift o zero i = 0 := by
    unfold stagedOrdinaryShift
    split <;> rfl
  have hReadAtZero (y : Y) :
      τ (stagedMixedRetainedHistoryPositions tt o K (y,zero)) *
        stagedMixedRetainedHistoryDensity_atPrescribedRatio w ζ j tt o K H 1 (y,zero) = F H y := by
    have hPlace (l : Σ i, Fin (tt i).f) :
        stagedMixedHistoryPlacement tt o y zero l = y l.1 (.inl l.2) := by
      unfold stagedMixedHistoryPlacement
      rw [hz, referenceUV_squareCellLift_zero, add_zero]
    have hOut : stagedMixedRetainedHistoryPositions tt o K (y,zero) = wpos y := by
      funext l
      cases l with
      | inl l => exact hPlace (K.pick (.inr (.inr l)))
      | inr l => exact l.elim0
    rw [hOut]
    simp only [F, stagedMixedRetainedHistoryDensity_atPrescribedRatio, Function.comp_def, hPlace, one_mul]
    rfl
  refine (VectorMeasure.integral_congr_ae (.of_forall fun y => (hReadAtZero y).symm)).trans ?_
  exact stagedSelectedHistory_pair_eq_retainedRow_atPrescribedRatio_of_imageSigns w ζ j tt o K H τ hτ B₀ hBound hImage

/-- The signed retained subset read at the selected ratio. -/
theorem stagedSelectedSubset_pair_eq_retainedCoefficient
    (w : Window) (g : ℝ) (j : ℕ) {r p : ℕ}
    (tt : Fin (r+1) → StagedTerm w) (o : Fin p ↪ Fin (r+1))
    (read : Alg (irDim (packet7InitialRadius w.D) w.L) →ₗ[ℂ] ℂ)
    (S : {S : ∀ i, Finset (Fin (tt i).f) //
      0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced (fun i => (tt i).β) S}) :
    let f (i : Fin (r+1)) := (tt i).f
    let β (i : Fin (r+1)) := (tt i).β
    let K := nativePositionRetainedSubsetOfSlots (fun i => (tt i).even_f) β S
    let c := packet7InitialRadius w.D
    let T := stagedTorus w
    let a := stagedFieldUnit w
    let Y := ∀ i, Pos (f i) 0
    let P (y : Y) (i : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
        if l ∈ S.val i then (0, phiGen (stagedJet w (β i l) ((tt i).rdirs l) (y i (.inl l))))
        else (nativeOrdinaryFastJet c w.L T a (β i l) ((tt i).rdirs l) (y i (.inl l)), 0))
    let ord (i : Fin (r+1)) := @decide (i ∈ Set.range o) (Classical.propDecidable _)
    (∫ᵛ y : Y, read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (stagedStepCov w g j))
      (P y))) ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
      (stagedVertexMeasure tt ord)]) =
      ∫ᵛ x, nativeOrdinaryLabelledRetainedRead c w.L T a read K.colors
        (fun l => (K.directions (fun i => (tt i).dirs) l).map ![(1,0),(0,1)]) (x ∘ Sum.inl)
        ∂[ContinuousLinearMap.mul ℝ ℂ; stagedMixedRetainedCoefficient w g j tt o K 1] :=
  stagedSelectedSubset_pair_eq_retainedCoefficient_atPrescribedRatio w (zAt w g j) j tt o read S

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
