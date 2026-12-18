-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeBorderPressure
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeIncompleteStencil
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeCofactor
import TiltedIsing.Impl.RG.ForestFormulaTensor
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumHistoryMass
import Mathlib.Tactic

/-! # The unmixed left-patch Gram estimate -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix MeasureTheory
open scoped Classical InnerProductSpace TensorProduct

/-- Apply the patched Gram determinant estimate to one covariance.
The border costs precisely the deleted line slots. The determinant
multiplies the entire patch, even when a residual minor is singular. -/
theorem outerResidualIntegral_mul_leftPatchDet_le_of_deltaGram
    {V X H : Type*} [Fintype V] [LinearOrder V] [Nonempty V] [Nonempty X] [DecidableEq X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {q : ℕ} (tree : Finset (ForestPair V)) (b w : Fin q → V)
    (hist : ContractionHistory q tree.toList.length)
    (C A : Matrix (Fin q) (Fin q) ℂ)
    (hA : ∀ i j, A i j ≠ 0 → b i = b j)
    (x y : Fin q → X) (a : Fin q → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1)
    (U W : Fin q → H) {B : ℝ} (hB : ∀ k, (∑ i, ‖A i k‖) ≤ B)
    (hGram : ∀ i j, (A*C) i j = a i * (if x i = y j then 1 else 0) + ⟪U i,W j⟫_ℂ) :
    ‖outerResidualIntegral tree b w hist C‖ * ‖A.det‖ ≤
      ((∏ i, (1+‖U i‖)) * ∏ j, (1+‖W j‖)) *
        Real.exp ((B+1) * tree.toList.length) * (4 : ℝ)^tree.toList.length := by
  let g := forestEdgeSetGraph (fun a : ForestPair V => a.1.1) (fun a : ForestPair V => a.1.2) tree
  let p := forestEdgeParameters (fun a : ForestPair V => a.1.1) (fun a : ForestPair V => a.1.2) tree
  let cube := Set.Icc (fun _ : tree => (0 : ℝ)) (fun _ => 1)
  let _ : IsFiniteMeasure (volume.restrict cube) := ⟨by simp [cube, Real.volume_Icc_pi]⟩
  let budget := ((∏ i, (1+‖U i‖)) * ∏ j, (1+‖W j‖)) *
    Real.exp ((B+1) * tree.toList.length) * (4 : ℝ)^tree.toList.length
  have hpoint (t : tree → ℝ) : ‖(wickResidualMatrix tree b w C t hist).det * A.det‖ ≤ budget := by
    let ρ (i j : Fin q) : ℂ := forestInterpolation g (p t) (b i) (w j)
    let M : Matrix (Fin q) (Fin q) ℂ := fun i j => ρ i j * C i j
    have hmul (i j : Fin q) : (A*M) i j = ρ i j * (A*C) i j := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      change A i k * (ρ k j * C k j) = ρ i j * (A i k * C k j)
      by_cases h : A i k = 0
      · simp [h]
      · have hρ : ρ i j = ρ k j := by unfold ρ; rw [hA i k h]
        rw [hρ]
        ring
    obtain ⟨F,hF,hFn⟩ := forestInterpolation_tensor_gram (H := H) g (p t)
    have hM (i j : Fin q) : (A*M) i j =
        a i * (if x i = y j then (forestInterpolation g (p t) (b i) (w j) : ℂ) else 0) * (1 : ℂ) +
        ⟪U i ⊗ₜ[ℂ] F (b i),W j ⊗ₜ[ℂ] F (w j)⟫_ℂ := by
      rw [hmul, hGram, hF]
      by_cases h : x i = y j <;> simp [h, ρ] <;> ring
    let rows := contractionResidualBlack hist
    let cols := contractionResidualWhite hist
    let e := complementEquivOfEmbedding rows
    let f := complementEquivOfEmbedding cols
    have hD := vacuumFirstChange_borderedMinor_le_of_deltaGram e f M A g (p t)
      b w x y id (fun _ => false) a (fun _ => 1) ha (fun _ => by simp)
      (fun i => U i ⊗ₜ[ℂ] F (b i)) (fun j => W j ⊗ₜ[ℂ] F (w j)) hB
      (fun i j => by simpa only [Bool.false_eq_true, ite_false, id_eq, decide_eq_true_eq] using hM i j)
    rw [norm_mul]
    change ‖(M.submatrix rows cols).det‖ * ‖A.det‖ ≤ budget
    have hq : tree.toList.length ≤ q := vacuumPlanar_history_length_le hist
    simpa only [budget, e, f, Function.comp_def, complementEquivOfEmbedding_inl, hFn,
      Fintype.card_fin, Nat.sub_sub_self hq] using hD
  have hI := MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume.restrict cube)
    (C := budget) (Filter.Eventually.of_forall hpoint)
  rw [MeasureTheory.integral_mul_const, norm_mul] at hI
  simpa [outerResidualIntegral, cube, budget, Real.volume_Icc_pi, Measure.real] using hI

/-- Apply a unit delta plus a small remainder on each complete patch row.
An incomplete row incurs its own cap. The unit part costs one per
intact pair and the ordinary border charges the selected lines. -/
theorem outerResidualIntegral_mul_leftPatchDet_le_of_completeStencil
    {V X H K : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    [Nonempty X] [DecidableEq X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {q : ℕ} (tree : Finset (ForestPair V)) (b w : Fin q → V)
    (hist : ContractionHistory q tree.toList.length) (C A : Matrix (Fin q) (Fin q) ℂ)
    (hA : ∀ i j, A i j ≠ 0 → b i = b j)
    (x y : Fin q → X) (bad : Finset (Fin q)) {η M B : ℝ}
    (hη : 0 < η) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hrow : ∀ i, (∑ j, ‖A i j‖) ≤ B) (hcol : ∀ j, (∑ i, ‖A i j‖) ≤ B)
    (U W : Fin q → H) (F G : Fin q → K)
    (hC : ∀ i j, C i j = ⟪F i,G j⟫_ℂ)
    (hF : ∀ i, ‖F i‖ ≤ M) (hG : ∀ j, ‖G j‖ ≤ M)
    (hU : ∀ i, ‖U i‖ ≤ η/2) (hW : ∀ j, ‖W j‖ ≤ η/4)
    (hgood : ∀ i ∉ bad, ∀ j, (A*C) i j = (if x i = y j then 1 else 0) + ⟪U i,W j⟫_ℂ) :
    ‖outerResidualIntegral tree b w hist C‖ * ‖A.det‖ ≤
      (Real.exp (η*q) * (1+(4*(1+M)/η)*(B*M))^bad.card) *
        Real.exp ((B+1) * tree.toList.length) * (4 : ℝ)^tree.toList.length := by
  let D : Matrix (Fin q) (Fin q) ℂ := fun i j => if x i = y j then 1 else 0
  obtain ⟨V,Z,hVZ,hGood,hBad,hZ⟩ :=
    vacuumFirstChange_leftStencil_gram_with_incomplete A C D bad U W F G
      (show 0 < η / 2 by positivity) hM hrow hC hF hG hU
      (fun j => (hW j).trans_eq (by ring)) hgood
  let a (i : Fin q) : ℂ := if i ∈ bad then 0 else 1
  have ha (i : Fin q) : ‖a i‖ ≤ 1 := by by_cases hi : i ∈ bad <;> simp [a,hi]
  have hi (i j : Fin q) : (A*C) i j = a i * (if x i = y j then 1 else 0) + ⟪V i,Z j⟫_ℂ := by
    rw [hVZ]
    by_cases hi : i ∈ bad <;> simp [a,hi,D]
  have hg := outerResidualIntegral_mul_leftPatchDet_le_of_deltaGram tree b w hist C A hA
    x y a ha V Z hcol hi
  have hK : 0 ≤ (4*(1+M)/η)*(B*M) := by positivity
  have hs := vacuumFirstChange_stencilGramProduct_le bad (fun i => ‖V i‖) (fun j => ‖Z j‖)
    (show 0 ≤ η/2 by positivity) hK (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    hGood (fun i h => (hBad i h).trans (le_of_eq (by ring))) hZ
  simp only [Fintype.card_fin, show 2*(η/2) = η by ring] at hs
  exact hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _))
    (by positivity))

end TiltedIsing.Impl.RG.Packet3

