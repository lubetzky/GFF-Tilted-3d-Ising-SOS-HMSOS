-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51

/-- Enlarge the receiving-window budget while keeping the comparison frame
and evaluated coefficient windows. This allows a nonnegative budget to be
supplied to the zero-source initializer. -/
theorem S8NativeWindowsAt.mono_budget
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {hβ : β ∈ (F.D.slice β).betaRange} {ξ : F.K} {i : W.weights}
    {y : DressedSourceParameter S.s.val S.b} {sites : ℕ ≃ HexCoord}
    {hw : S8MarkedAt hβ ξ i y sites} {N : ℕ} {Buv B rate : ℝ} (hB : Buv ≤ B)
    (hWindows : S8NativeWindowsAt hβ ξ i y sites hw N Buv rate) :
    S8NativeWindowsAt hβ ξ i y sites hw N B rate := by
  intro T hT hSize hShape G hTwist
  obtain ⟨frame, hf, hy, hAt⟩ := hWindows hT hSize hShape G hTwist
  refine ⟨frame, hf, hy, ?_⟩
  intro h₀
  obtain ⟨r, plane, row, window, hr, hPlane, hWindow, hBalance, hRead, hMass⟩ := hAt h₀
  refine ⟨r, plane, row, window, hr, hPlane, hWindow, hBalance, hRead, ?_⟩
  intro A
  have hδ : 0 ≤ coefficientRgMovingScale S.Cd S.cd β := by
    unfold coefficientRgMovingScale
    positivity [S.Cd.property]
  filter_upwards [hMass A] with t ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB hδ) (Real.exp_nonneg _))

end TiltedIsing.Impl.RG.Packet3
