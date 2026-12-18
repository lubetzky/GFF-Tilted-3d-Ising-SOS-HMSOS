-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticeWeight
import TiltedIsing.Impl.Reference.NativeUVInputC3Radius
import TiltedIsing.Impl.Reference.C3NativeRun
import Mathlib.Tactic

/-! # The selected C.3 Gaussian and upper cutoff under the same length change -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

/-- At every cofinal finite cutoff, the same change of length units
transports the upper multiplier and the normalized Gaussian of the
selected run. The residual real dilation in the top stays explicit. -/
theorem packet7C3_cutoff_and_gaussian_transport (G : AdaptedInfraredCutoffData) :
    let s := packet7InitialRadius G / 2
    ∃ hs : 0 < s, ∃ k : ℤ, ∃ t : NativeUVC3TopDilation,
      ∀ (L : ℝ), 0 < L → ∀ (M : ℕ) (n : ℤ × ℤ),
        (packet7C3Parameters G).uvCutoff L ((M : ℤ) + k + 1) n =
          nativeUVC3TopCutoff (s*L) t M n ∧
        gmt20NativeUVTransfer packet7Gaussian L n =
          gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian s hs) (s*L) n := by
  intro s
  have hs : 0 < s := by
    unfold s packet7InitialRadius
    exact div_pos (div_pos (mul_pos (by norm_num) G.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos G))) (by norm_num)
  obtain ⟨k,t,H⟩ := packet7C3_transportedUVProfile G
  refine ⟨hs,k,t,fun L hL M n => ⟨H L hL M n,?_⟩⟩
  exact (nativeUVC3_widthGaussian_transfer_dilate L s hL hs n).symm

/-- The selected finite UV covariance in the compact-width units.
The volume/field factors are explicit and the residual top is the
same one as in `packet7C3_cutoff_and_gaussian_transport`. -/
theorem packet7C3_covariance_transport (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let s := packet7InitialRadius G / 2
    ∃ k : ℤ, ∃ t : NativeUVC3TopDilation,
      (∀ (L : ℝ), 0 < L → ∀ (M : ℕ) (n : ℤ × ℤ),
        P.uvCutoff L ((M : ℤ) + k + 1) n = nativeUVC3TopCutoff (s*L) t M n) ∧
      ∀ (L : ℝ), 0 < L → ∀ (M : ℕ),
        let N := (M : ℤ) + k + 1
        let T := s*L
        ∀ i : Fin (irDim (gmt20NativeUVRadius N) L),
          let a := (irEquiv (gmt20NativeUVRadius N) L).symm i
          let ω := decide (a.2 = 1)
          gmt20NativeUVCovariance P packet7C3UVProfile (packet7InitialRadius G) L N i =
            ((s : ℂ)^3)⁻¹ * (P.sqrtDisc : ℂ)⁻¹ *
              ((T : ℂ)^2 * nativeUVC3TopBandMultiplier T t 0 M ω a.1.val) := by
  intro P s
  obtain ⟨hs,k,t,H⟩ := packet7C3_cutoff_and_gaussian_transport G
  refine ⟨k,t,fun L hL M n => (H L hL M n).1,?_⟩
  intro L hL M N T i a ω
  let n := a.1.val
  let p := adaptedMode T n
  have ht := (H L hL M n).1
  have huv : GMT17Native.chartProfile (s*(2 : ℝ)^(-N)*planeNorm p) =
      nativeUVC3TopCutoff T t M n := by
    rw [← nativeUVC3_uvCutoff_dilate s L hs hL, nativeUVC3ScaleCutoff_eq_uvCutoff]
    exact ht
  have hir : P.irCutoff 2 0 p = nativeUVC3ScaleCutoff T 0 n := by
    have hχ : P.chi = GMT17Native.chartProfile := rfl
    unfold irCutoff irProfile nativeUVC3ScaleCutoff
    rw [hχ, show referenceDensityShellMomentum T n = p from rfl, neg_zero, zpow_zero, one_mul,
      pow_zero, one_mul, show 2*planeNorm p/2 = planeNorm p by ring]
    rfl
  have hd : P.dispersion a.2 (P.chart p) = (P.sqrtDisc : ℂ) *
      referenceDensityShellDispersion ω (referenceDensityShellMomentum T n) := by
    rw [show referenceDensityShellMomentum T n = p from rfl, P.dispersion_chart]
    rcases Int.units_eq_one_or a.2 with h | h <;>
      norm_num [ω, h, referenceDensityShellDispersion, referenceDensityDiracDispersion,
        Complex.mul_re, Complex.mul_im]
  rw [packet7C3_uvCovariance_dilate G L hL N i]
  change ((s : ℂ)^3)⁻¹ * ((T : ℂ)^2 *
    ((GMT17Native.chartProfile (s*(2 : ℝ)^(-N)*planeNorm p) - P.irCutoff 2 0 p : ℝ) : ℂ) /
      P.dispersion a.2 (P.chart p)) = _
  rw [huv, hir, hd, nativeUVC3TopBandMultiplier]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end TiltedIsing.Impl.Reference
