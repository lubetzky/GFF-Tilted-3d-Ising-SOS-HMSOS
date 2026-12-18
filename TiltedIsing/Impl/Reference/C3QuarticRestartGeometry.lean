-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SelectedFamily
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTopRevised
import Mathlib.Tactic

/-! # Common UV restart geometry on the selected C.3 charts -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Orienting the chart replaces the signed determinant by its absolute
value, which is the discriminant in the native coupling conversion. -/
theorem packet7C3_discriminant_eq_abs_det (D : AdaptedInfraredCutoffData) :
    (packet7C3Parameters D).discriminant = |D.A.toLinearEquiv.toLinearMap.det| := by
  have hMatrix : (referenceLatticeAdaptedMatrix D).det = D.A.toLinearEquiv.toLinearMap.det := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ)]
    congr 1
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [referenceLatticeAdaptedMatrix]
  rw [packet7C3_discriminant_eq, ← hMatrix]
  unfold referenceLatticeOrientedMatrix referenceLatticeOriented
  split_ifs with h
  · exact (abs_of_pos h).symm
  · rw [referenceLatticeAdaptedMatrix_flavorExchange_det, abs_of_nonpos (le_of_not_gt h)]

/-- Below one scale cap, the physical discriminant has common positive
lower and upper bounds. At a supplied member's scale `s`, the transported
UV width lies in one compact interval contained in `(0, ∞)` before the
weight and dressed parameter are chosen. -/
theorem packet7C3Selected_restartGeometry (support : ℝ) (hsupport : 0 < support) :
    ∃ S d M : ℝ, 0 < S ∧ 0 < d ∧ 0 < M ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ i : W.weights × DressedSourceParameter s.val b,
          let D := packet7C3SelectedChart P i
          d ≤ (packet7C3Parameters D).discriminant ∧
            (packet7C3Parameters D).discriminant ≤ M ∧
            packet7InitialRadius D / 2 ∈
              Set.Icc (s.val / 2 / Real.sqrt M) (s.val / 2 / Real.sqrt d) := by
  obtain ⟨S, d, M, hS, hd, hM, H⟩ :=
    GMT17Printed.printedPhysicalQuartic_detBounds_on_resizes support hsupport
  refine ⟨S, d, M, hS, hd, hM, ?_⟩
  intro W s b P hs i D
  have hDet := H W s b P hs i.1 i.2 D.shell.dStar le_rfl
  have hBounds : d ≤ (packet7C3Parameters D).discriminant ∧
      (packet7C3Parameters D).discriminant ≤ M := by
    rw [packet7C3_discriminant_eq_abs_det]
    exact hDet
  have hScale : D.shell.dStar = movingNativeScale s :=
    congrArg movingNativeScale (show (P.O i.1 i.2).shell.dStar = s from (P.chart i.1 i.2).1)
  have hWidth : packet7InitialRadius D / 2 =
      s.val / 2 / Real.sqrt (packet7C3Parameters D).discriminant := by
    unfold packet7InitialRadius
    rw [← packet7C3_discriminant_eq, hScale]
    change (2 * (s.val / 2) / Real.sqrt (packet7C3Parameters D).discriminant) / 2 = _
    ring
  refine ⟨hBounds.1, hBounds.2, ?_⟩
  rw [hWidth]
  exact ⟨div_le_div_of_nonneg_left (half_pos s.property).le
      (Real.sqrt_pos.mpr (hd.trans_le hBounds.1)) (Real.sqrt_le_sqrt hBounds.2),
    div_le_div_of_nonneg_left (half_pos s.property).le
      (Real.sqrt_pos.mpr hd) (Real.sqrt_le_sqrt hBounds.1)⟩

end TiltedIsing.Impl.Reference
