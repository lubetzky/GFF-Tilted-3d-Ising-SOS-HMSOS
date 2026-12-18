-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeCofactor
import Mathlib.Tactic

/-! # The unmarked residual on the omitted and selected-line rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix MeasureTheory
open scoped InnerProductSpace

/-- The residual integral that accompanies a changed selected line or
one bare planar cutoff needs only the single-covariance Gram budget.
Its border deletes exactly the tree slots. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem outerResidualIntegral_mul_patchDet_le
    {V H : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {q : ℕ} (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (hq : S.toList.length ≤ q)
    (C A : Matrix (Fin q) (Fin q) ℂ)
    (hA : ∀ i j, A i j ≠ 0 → w i = w j)
    (U W : Fin q → H) (hGram : ∀ i j, (C * A) i j = ⟪U i,W j⟫_ℂ)
    {B : ℝ} (hB : ∀ i, (∑ j, ‖A i j‖^2) ≤ B) :
    ‖outerResidualIntegral S b w h C‖ * ‖A.det‖ ≤
      ((∏ i, max 1 ‖U i‖) * ∏ j, max 1 ‖W j‖) *
        Real.exp (((1+B)/2) * S.toList.length) := by
  classical
  let g := forestEdgeSetGraph (fun a : ForestPair V => a.1.1) (fun a : ForestPair V => a.1.2) S
  let p := forestEdgeParameters (fun a : ForestPair V => a.1.1) (fun a : ForestPair V => a.1.2) S
  let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let _ : IsFiniteMeasure (volume.restrict cube) := ⟨by simp [cube, Real.volume_Icc_pi]⟩
  let budget := ((∏ i, max 1 ‖U i‖) * ∏ j, max 1 ‖W j‖) *
    Real.exp (((1+B)/2) * S.toList.length)
  have hpoint (t : S → ℝ) : ‖(wickResidualMatrix S b w C t h).det * A.det‖ ≤ budget := by
    rw [norm_mul]
    have hM := vacuumFirstChange_forestMinor_le_of_patchGram
      (contractionResidualBlack h) (contractionResidualWhite h) b w A C hA g (p t) U W hGram hB
    dsimp only at hM
    rw [Nat.sub_sub_self hq] at hM
    exact hM
  have hI := MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume.restrict cube)
    (C := budget) (Filter.Eventually.of_forall hpoint)
  rw [MeasureTheory.integral_mul_const, norm_mul] at hI
  simpa [outerResidualIntegral, cube, budget, Real.volume_Icc_pi, Measure.real] using hI

end TiltedIsing.Impl.RG.Packet3

