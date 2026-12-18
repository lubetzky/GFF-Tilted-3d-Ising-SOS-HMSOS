-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVPhysicalPlaneWave
import TiltedIsing.Impl.Reference.C3WardFreeCalibration
import Mathlib.Tactic

/-! # The single-mode physical insertion in the canonical Ward test -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- The single-transfer Ward test at unit calibration is the bare
plane-wave insertion. The equality holds even for transfers outside the
difference set of the finite momentum carrier. -/
theorem packet9UV_planeWaveInsertion_eq_freeWardTest
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (N : ℤ)
    (w : ℤˣ) (n : ℤ × ℤ) :
    gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
      (packet8UVPlaneWave L w (packet8UVTransfer D L n)) =
      packet7C3WardTestedDensity D 0 L N w (fun p => if p = n then 1 else 0) := by
  classical
  rw [packet9UV_planeWaveInsertion_eq_densityMode D hL N w n, packet7C3WardTestedDensity,
    packet7C3WardInitialDensity_zero, packet7C3_bareField_eq_one, Complex.ofReal_one, div_one]
  by_cases h : n ∈ packet7C3WardTransferSet L N
  · simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', h, ite_true]
  · have hz : packet7C3WardDensityMode D L N w n = 0 := by
      unfold packet7C3WardDensityMode
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun a ha =>
        Finset.sum_eq_zero fun d hd => ?_)
      apply ite_eq_right
      intro hda
      exact h (Finset.mem_image.mpr ⟨(a,d), Finset.mem_product.mpr ⟨ha,hd⟩, hda.1⟩)
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', h, ite_false, hz, smul_zero]

end TiltedIsing.Impl.RG.Weak51
