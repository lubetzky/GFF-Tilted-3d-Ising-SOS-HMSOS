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

/-! # Native left-patch Gram bounds with emitted occurrences -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix MeasureTheory
open scoped Classical InnerProductSpace TensorProduct

/-- Apply the patched Gram determinant estimate to one covariance.
The border charges one pair for each selected line and one pair for
each two emitted slots. The determinant
multiplies the entire patch, even when a residual minor is singular. -/
theorem physicalField_outerResidual_mul_leftPatchDet_le_of_deltaGram
    {V X H : Type*} [Fintype V] [LinearOrder V] [Nonempty V] [Nonempty X] [DecidableEq X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p q : ℕ} (tree : Finset (ForestPair V)) (b w : Fin p → V)
    (slotsB slotsW : Fin q ↪ Fin p)
    (hist : ContractionHistory q tree.toList.length)
    (C A : Matrix (Fin p) (Fin p) ℂ)
    (hA : ∀ i j, A i j ≠ 0 → b i = b j)
    (x y : Fin p → X) (a : Fin p → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1)
    (U W : Fin p → H) {B : ℝ} (hB : ∀ k, (∑ i, ‖A i k‖) ≤ B)
    (hGram : ∀ i j, (A*C) i j = a i * (if x i = y j then 1 else 0) + ⟪U i,W j⟫_ℂ) :
    ‖outerResidualIntegral tree (b ∘ slotsB) (w ∘ slotsW) hist (C.submatrix slotsB slotsW)‖ * ‖A.det‖ ≤
      ((∏ i, (1+‖U i‖)) * ∏ j, (1+‖W j‖)) *
        Real.exp ((B+1) * (p-q+tree.toList.length : ℕ)) * (4 : ℝ)^(p-q+tree.toList.length) := by
  let g := forestEdgeSetGraph (fun a : ForestPair V => a.1.1) (fun a : ForestPair V => a.1.2) tree
  let f₀ := forestEdgeParameters (fun a : ForestPair V => a.1.1) (fun a : ForestPair V => a.1.2) tree
  let cube := Set.Icc (fun _ : tree => (0 : ℝ)) (fun _ => 1)
  let _ : IsFiniteMeasure (volume.restrict cube) := ⟨by simp [cube, Real.volume_Icc_pi]⟩
  let budget := ((∏ i, (1+‖U i‖)) * ∏ j, (1+‖W j‖)) *
    Real.exp ((B+1) * (p-q+tree.toList.length : ℕ)) * (4 : ℝ)^(p-q+tree.toList.length)
  have hpoint (t : tree → ℝ) : ‖(wickResidualMatrix tree (b ∘ slotsB) (w ∘ slotsW)
      (C.submatrix slotsB slotsW) t hist).det * A.det‖ ≤ budget := by
    let ρ (i j : Fin p) : ℂ := forestInterpolation g (f₀ t) (b i) (w j)
    let M : Matrix (Fin p) (Fin p) ℂ := fun i j => ρ i j * C i j
    have hmul (i j : Fin p) : (A*M) i j = ρ i j * (A*C) i j := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      change A i k * (ρ k j * C k j) = ρ i j * (A i k * C k j)
      by_cases h : A i k = 0
      · simp [h]
      · have hρ : ρ i j = ρ k j := by unfold ρ; rw [hA i k h]
        rw [hρ]
        ring
    obtain ⟨F,hF,hFn⟩ := forestInterpolation_tensor_gram (H := H) g (f₀ t)
    have hM (i j : Fin p) : (A*M) i j =
        a i * (if x i = y j then (forestInterpolation g (f₀ t) (b i) (w j) : ℂ) else 0) * (1 : ℂ) +
        ⟪U i ⊗ₜ[ℂ] F (b i),W j ⊗ₜ[ℂ] F (w j)⟫_ℂ := by
      rw [hmul, hGram, hF]
      by_cases h : x i = y j <;> simp [h, ρ] <;> ring
    let rows := (contractionResidualBlack hist).trans slotsB
    let cols := (contractionResidualWhite hist).trans slotsW
    let e := complementEquivOfEmbedding rows
    let f := complementEquivOfEmbedding cols
    have hD := vacuumFirstChange_borderedMinor_le_of_deltaGram e f M A g (f₀ t)
      b w x y id (fun _ => false) a (fun _ => 1) ha (fun _ => by simp)
      (fun i => U i ⊗ₜ[ℂ] F (b i)) (fun j => W j ⊗ₜ[ℂ] F (w j)) hB
      (fun i j => by simpa only [Bool.false_eq_true, ite_false, id_eq, decide_eq_true_eq] using hM i j)
    rw [norm_mul]
    change ‖(M.submatrix rows cols).det‖ * ‖A.det‖ ≤ budget
    have hp : q ≤ p := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ slotsB.injective
    have hq : tree.toList.length ≤ q := vacuumPlanar_history_length_le hist
    have hmissing : p - (q-tree.toList.length) = p-q+tree.toList.length := by omega
    simpa only [budget, e, f, Function.comp_def, complementEquivOfEmbedding_inl, hFn,
      Fintype.card_fin, hmissing] using hD
  have hI := MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume.restrict cube)
    (C := budget) (Filter.Eventually.of_forall hpoint)
  rw [MeasureTheory.integral_mul_const, norm_mul] at hI
  simpa [outerResidualIntegral, cube, budget, Real.volume_Icc_pi, Measure.real] using hI

/-- Apply a unit delta plus a small remainder on each complete patch row.
An incomplete row incurs its own cap. The unit part costs one per
intact pair and the ordinary border charges the selected lines and
emitted occurrences. -/
theorem physicalField_outerResidual_mul_leftPatchDet_le_of_completeStencil
    {V X H K : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    [Nonempty X] [DecidableEq X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {p q : ℕ} (tree : Finset (ForestPair V)) (b w : Fin p → V)
    (slotsB slotsW : Fin q ↪ Fin p)
    (hist : ContractionHistory q tree.toList.length) (C A : Matrix (Fin p) (Fin p) ℂ)
    (hA : ∀ i j, A i j ≠ 0 → b i = b j)
    (x y : Fin p → X) (bad : Finset (Fin p)) {η M B : ℝ}
    (hη : 0 < η) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hrow : ∀ i, (∑ j, ‖A i j‖) ≤ B) (hcol : ∀ j, (∑ i, ‖A i j‖) ≤ B)
    (U W : Fin p → H) (F G : Fin p → K)
    (hC : ∀ i j, C i j = ⟪F i,G j⟫_ℂ)
    (hF : ∀ i, ‖F i‖ ≤ M) (hG : ∀ j, ‖G j‖ ≤ M)
    (hU : ∀ i, ‖U i‖ ≤ η/2) (hW : ∀ j, ‖W j‖ ≤ η/4)
    (hgood : ∀ i ∉ bad, ∀ j, (A*C) i j = (if x i = y j then 1 else 0) + ⟪U i,W j⟫_ℂ) :
    ‖outerResidualIntegral tree (b ∘ slotsB) (w ∘ slotsW) hist (C.submatrix slotsB slotsW)‖ * ‖A.det‖ ≤
      (Real.exp (η*p) * (1+(4*(1+M)/η)*(B*M))^bad.card) *
        Real.exp ((B+1) * (p-q+tree.toList.length : ℕ)) * (4 : ℝ)^(p-q+tree.toList.length) := by
  let D : Matrix (Fin p) (Fin p) ℂ := fun i j => if x i = y j then 1 else 0
  obtain ⟨V,Z,hVZ,hGood,hBad,hZ⟩ :=
    vacuumFirstChange_leftStencil_gram_with_incomplete A C D bad U W F G
      (show 0 < η / 2 by positivity) hM hrow hC hF hG hU
      (fun j => (hW j).trans_eq (by ring)) hgood
  let a (i : Fin p) : ℂ := if i ∈ bad then 0 else 1
  have ha (i : Fin p) : ‖a i‖ ≤ 1 := by by_cases hi : i ∈ bad <;> simp [a,hi]
  have hi (i j : Fin p) : (A*C) i j = a i * (if x i = y j then 1 else 0) + ⟪V i,Z j⟫_ℂ := by
    rw [hVZ]
    by_cases hi : i ∈ bad <;> simp [a,hi,D]
  have hg := physicalField_outerResidual_mul_leftPatchDet_le_of_deltaGram tree b w slotsB slotsW hist C A hA
    x y a ha V Z hcol hi
  have hK : 0 ≤ (4*(1+M)/η)*(B*M) := by positivity
  have hs := vacuumFirstChange_stencilGramProduct_le bad (fun i => ‖V i‖) (fun j => ‖Z j‖)
    (show 0 ≤ η/2 by positivity) hK (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    hGood (fun i h => (hBad i h).trans (le_of_eq (by ring))) hZ
  simp only [Fintype.card_fin, show 2*(η/2) = η by ring] at hs
  exact hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _))
    (by positivity))

end TiltedIsing.Impl.RG.Packet3

