-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeBorderGram
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumHistoryMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeCofactor
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumHistoryMass
import TiltedIsing.Impl.RG.ForestFormulaTensor
import Mathlib.Tactic

/-! # Bound the emitted minor with the determinant of the complete patch -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Matrix MeasureTheory
open scoped InnerProductSpace TensorProduct

/-- Every deleted pair in the native residual minor is either a tree
line or an uncontracted pair of exterior fields. The full original
patch determinant can be kept when the two incomplete fast-colour
blocks are embedded independently in the original patch. -/
theorem physicalField_outerResidual_mul_patchDet_le_of_embeddings
    {V H : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p q : ℕ} (tree : Finset (ForestPair V)) (b w : Fin p → V)
    (slotsB slotsW : Fin q ↪ Fin p) (hist : ContractionHistory q tree.toList.length)
    (C A : Matrix (Fin p) (Fin p) ℂ)
    (hA : ∀ i j, A i j ≠ 0 → w i = w j)
    (U W : Fin p → H) {B : ℝ} (hB : ∀ k, (∑ j, ‖A k j‖^2) ≤ B)
    (hGram : ∀ i j, (C*A) i j = ⟪U i,W j⟫_ℂ) :
    ‖outerResidualIntegral tree (b ∘ slotsB) (w ∘ slotsW) hist
      (C.submatrix slotsB slotsW)‖ * ‖A.det‖ ≤
      ((∏ i, max 1 ‖U i‖) * ∏ j, max 1 ‖W j‖) *
        Real.exp (((1+B)/2) * ((p-q+tree.toList.length : ℕ) : ℝ)) := by
  let g := forestEdgeSetGraph (fun a : ForestPair V => a.1.1) (fun a : ForestPair V => a.1.2) tree
  let f := forestEdgeParameters (fun a : ForestPair V => a.1.1) (fun a : ForestPair V => a.1.2) tree
  let cube := Set.Icc (fun _ : tree => (0 : ℝ)) (fun _ => 1)
  let _ : IsFiniteMeasure (volume.restrict cube) := ⟨by simp [cube, Real.volume_Icc_pi]⟩
  let budget := ((∏ i, max 1 ‖U i‖) * ∏ j, max 1 ‖W j‖) *
    Real.exp (((1+B)/2) * ((p-q+tree.toList.length : ℕ) : ℝ))
  have hpt (t : tree → ℝ) :
      ‖(wickResidualMatrix tree (b ∘ slotsB) (w ∘ slotsW) (C.submatrix slotsB slotsW) t hist).det *
        A.det‖ ≤ budget := by
    let ρ (i j : Fin p) : ℂ := forestInterpolation g (f t) (b i) (w j)
    let K : Matrix (Fin p) (Fin p) ℂ := fun i j => ρ i j * C i j
    have hprod (i j : Fin p) : (K*A) i j = ρ i j * (C*A) i j := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      change (ρ i k * C i k) * A k j = ρ i j * (C i k * A k j)
      by_cases h : A k j = 0
      · simp [h]
      · have hρ : ρ i k = ρ i j := by unfold ρ; rw [hA k j h]
        rw [hρ, mul_assoc]
    obtain ⟨F,hF,hFn⟩ := forestInterpolation_tensor_gram (H := H) g (f t)
    have hK (i j : Fin p) : (K*A) i j =
        ⟪U i ⊗ₜ[ℂ] F (b i),W j ⊗ₜ[ℂ] F (w j)⟫_ℂ := by
      rw [hprod,hGram,hF]
      exact mul_comm _ _
    let rows := (contractionResidualBlack hist).trans slotsB
    let cols := (contractionResidualWhite hist).trans slotsW
    let e := complementEquivOfEmbedding rows
    let d := complementEquivOfEmbedding cols
    have hD := vacuumFirstChange_borderedMinor_le_of_patchGram e d K A
      (fun i => U i ⊗ₜ[ℂ] F (b i)) (fun i => W i ⊗ₜ[ℂ] F (w i)) hK
      (fun i => hB (d (.inr i)))
    have hp : q ≤ p := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ slotsB.injective
    have hq : tree.toList.length ≤ q := vacuumPlanar_history_length_le hist
    have hc : p - (q-tree.toList.length) = p-q+tree.toList.length := by omega
    rw [norm_mul]
    change ‖(K.submatrix rows cols).det‖ * ‖A.det‖ ≤ budget
    simpa only [budget,e,d,Function.comp_def,complementEquivOfEmbedding_inl,hFn,
      Fintype.card_fin,hc] using hD
  have hI := MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume.restrict cube)
    (C := budget) (Filter.Eventually.of_forall hpt)
  rw [MeasureTheory.integral_mul_const, norm_mul] at hI
  simpa [outerResidualIntegral, cube, budget, Real.volume_Icc_pi, Measure.real] using hI

end TiltedIsing.Impl.RG.Packet3

