-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInput
public import TiltedIsing.Impl.RG.GaussianUVYCoefficientBridge
import TiltedIsing.Impl.RG.GaussianUVYStep3Readout
import TiltedIsing.Impl.RG.ReferencePlanarWidthTorusFourier
import TiltedIsing.Impl.RG.SharpTwoEdgeWardCarrierQuartic
import TiltedIsing.Impl.Reference.GMT20UVGaussianTransfer
import Mathlib.Tactic

/-! # Fixed-period Fourier dictionary -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock

/-- The finite-period connected scalar is the Fourier coefficient of the
 `Y` series after division by the Gaussian multiplier. The scalar is the
full mixed logarithmic derivative, including the zero-transfer contact term. -/
theorem packet8UVFinitePeriodPlaneScalar_eq_YCoefficient_divGaussian
    (D : AdaptedInfraredCutoffData) (r : ℕ) (L : ℝ) (hL : 0 < L) (N : ℤ)
    (ω₁ ω₂ : ℤˣ) (n : ℤ × ℤ) :
    ((r.factorial : ℂ)⁻¹) *
      iteratedDeriv r (fun u : ℂ => packet8UVTwoDensity D u L N ω₁ ω₂ n) 0 =
        packet8UVYcoeff D r L N ω₁ ω₂ n /
          packet7Gaussian.fourier
            (2 * Real.pi / L * (n.1 : ℝ), 2 * Real.pi / L * (n.2 : ℝ)) := by
  let q : ℝ × ℝ :=
    (2 * Real.pi / L * (n.1 : ℝ), 2 * Real.pi / L * (n.2 : ℝ))
  let s := packet7InitialRadius D / 2
  have hs : 0 < s := by
    dsimp [s, packet7InitialRadius]
    exact div_pos (div_pos (mul_pos (by norm_num) D.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))) (by norm_num)
  letI : Fact (0 < s * L) := ⟨mul_pos hs hL⟩
  have hTransfer : packet7Gaussian.fourier q =
      gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian s hs) (s * L) (-n) := by
    simpa [q, s] using packet8YStep3_gaussianWidthTransfer D hL n
  have hTransferNe :
      gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian s hs) (s * L) (-n) ≠ 0 := by
    have h := gmt20NativeUVWidthGaussian_transfer_eq_torus
      (packet7C3Parameters D) s L hs hL (-n)
    rw [referencePlanar_widthTorusPotential_fourier L s hL hs] at h
    rw [gaussianWeight_eq_exp] at h
    rw [h]
    exact_mod_cast Real.exp_ne_zero _
  have hVhat : packet7Gaussian.fourier q ≠ 0 := by
    intro hz
    apply hTransferNe
    rw [← hTransfer]
    exact hz
  rw [packet8UVYcoeff_eq_gaussian_mul_twoDensityCoeff]
  simpa [q] using (mul_div_cancel_left₀ _ hVhat).symm

end TiltedIsing.Impl.RG.Weak51

end
