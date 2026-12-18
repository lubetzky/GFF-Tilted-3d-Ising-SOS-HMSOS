-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3FourierBand
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import Mathlib.Tactic

/-! # Transport of the Appendix C.3 cutoff to a different initial radius

The dilation to canonical radius two also dilates the antiperiodic period.
At a general radius, the upper regulator in the dilated coordinates is a
real shift of the dyadic scales. The identities below keep that shift in
the multiplier.
-/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG

/-- Dilating the sides gives the same integer label at the inverse momentum
dilation. -/
theorem nativeUVC3_adaptedMode_dilate (s L : ℝ) (hs : 0 < s) (hL : 0 < L)
    (n : ℤ × ℤ) : adaptedMode L n = s • adaptedMode (s * L) n := by
  ext <;> simp only [adaptedMode, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp [hs.ne', hL.ne']

/-- The retained cutoff at radius `2*s` is exactly the cutoff at radius two
on the rescaled torus, at every infrared depth. -/
theorem nativeUVC3_irCutoff_dilate (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s)
    (hL : 0 < L) (j : ℕ) (n : ℤ × ℤ) :
    P.irCutoff (2*s) j (adaptedMode L n) = P.irCutoff 2 j (adaptedMode (s*L) n) := by
  unfold irCutoff irProfile
  rw [nativeUVC3_adaptedMode_dilate s L hs hL n, planeNorm_smul, abs_of_pos hs]
  congr 1
  field_simp [hs.ne']

/-- The UV multiplier after this dilation retains the factor `s` in its
argument. The upper grid index has not been rounded to an integer. -/
theorem nativeUVC3_uvCutoff_dilate (s L : ℝ) (hs : 0 < s) (hL : 0 < L)
    (N : ℤ) (n : ℤ × ℤ) :
    nativeUVC3ScaleCutoff L N n =
      GMT17Native.chartProfile (s * (2 : ℝ)^(-N) * planeNorm (adaptedMode (s*L) n)) := by
  unfold nativeUVC3ScaleCutoff
  change GMT17Native.chartProfile ((2 : ℝ)^(-N) * planeNorm (adaptedMode L n)) = _
  rw [nativeUVC3_adaptedMode_dilate s L hs hL n, planeNorm_smul, abs_of_pos hs]
  congr 1
  ring

/-- The same momentum labels survive in the two infrared exterior algebras. -/
theorem nativeUVC3_irModes_dilate (s L : ℝ) (hs : 0 < s) (hL : 0 < L) :
    irModes (2*s) L = irModes 2 (s*L) := by
  have hmem (c T : ℝ) (hc : 0 < c) (hT : 0 < T) (n : ℤ × ℤ) :
      n ∈ irModes c T ↔ planeNorm (adaptedMode T n) < c := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => ?_⟩
    by_contra hn
    exact (not_lt_of_ge (le_planeNorm_of_not_mem_irModes hc hT hn)) h
  ext n
  rw [hmem _ _ (by positivity) hL, hmem _ _ (by norm_num) (mul_pos hs hL),
    nativeUVC3_adaptedMode_dilate s L hs hL, planeNorm_smul, abs_of_pos hs, mul_comm (2 : ℝ) s]
  exact mul_lt_mul_iff_right₀ hs

/-- The same coordinate change sends a normalized Gaussian of width `w`
to one of width `s*w`, with its spatial Jacobian. -/
theorem nativeUVC3_gaussian_dilate (s w : ℝ) (hs : 0 < s) (hw : 0 < w) (x : ℝ × ℝ) :
    (gmt20NativeUVWidthGaussian (s*w) (mul_pos hs hw)).toFun (s • x) =
      s⁻¹^2 * (gmt20NativeUVWidthGaussian w hw).toFun x := by
  have hscale : (s*w)⁻¹ * s = w⁻¹ := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
  simp only [gmt20NativeUVWidthGaussian, referenceLatticeWardDilatedGaussian, smul_smul, hscale]
  rw [mul_inv_rev, mul_pow]
  ring

/-- The C.3 UV covariance on the selected chart, after changing the
initial radius to two. It has the transported UV multiplier and the
factor `s⁻³` in Fourier-generator units. -/
theorem packet7C3_uvCovariance_dilate (G : AdaptedInfraredCutoffData)
    (L : ℝ) (hL : 0 < L) (N : ℤ) (i : Fin (irDim (gmt20NativeUVRadius N) L)) :
    let P := packet7C3Parameters G
    let s := packet7InitialRadius G / 2
    let T := s * L
    let a := (irEquiv (gmt20NativeUVRadius N) L).symm i
    let p := adaptedMode T a.1.val
    gmt20NativeUVCovariance P packet7C3UVProfile (packet7InitialRadius G) L N i =
      ((s : ℂ)^3)⁻¹ * ((T : ℂ)^2 *
        ((GMT17Native.chartProfile (s * (2 : ℝ)^(-N) * planeNorm p) - P.irCutoff 2 0 p : ℝ) : ℂ) /
        P.dispersion a.2 (P.chart p)) := by
  intro P s T a p
  have hs : 0 < s := by
    unfold s packet7InitialRadius
    exact div_pos (div_pos (mul_pos (by norm_num) G.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos G))) (by norm_num)
  have hrad : 2*s = packet7InitialRadius G := by dsimp only [s]; ring
  have huv : packet7C3UVProfile.cutoff P L N a.1.val =
      GMT17Native.chartProfile (s * (2 : ℝ)^(-N) * planeNorm p) := by
    rw [packet7C3_uvCutoff_eq, ← nativeUVC3ScaleCutoff_eq_uvCutoff,
      nativeUVC3_uvCutoff_dilate s L hs hL]
  have hir : P.irCutoff (packet7InitialRadius G) 0 (adaptedMode L a.1.val) =
      P.irCutoff 2 0 p := hrad ▸ nativeUVC3_irCutoff_dilate P s L hs hL 0 a.1.val
  have hd : P.dispersion a.2 (P.modeMomentum L a.1.val) =
      (s : ℂ) * P.dispersion a.2 (P.chart p) := by
    unfold modeMomentum
    rw [nativeUVC3_adaptedMode_dilate s L hs hL, dispersion_chart_smul]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  change (L : ℂ)^2 *
    ((packet7C3UVProfile.cutoff P L N a.1.val -
      P.irCutoff (packet7InitialRadius G) 0 (adaptedMode L a.1.val) : ℝ) : ℂ) /
      P.dispersion a.2 (P.modeMomentum L a.1.val) = _
  rw [huv, hir, hd]
  simp only [T, Complex.ofReal_mul, div_eq_mul_inv, mul_inv_rev]
  have hscale : ((L : ℂ)^2) * (s : ℂ)⁻¹ =
      (((s : ℂ)^3)⁻¹) * ((s : ℂ) * (L : ℂ))^2 := by
    field_simp [hsC]
  rw [show ∀ z A B D : ℂ, A * z * (D * B) = (A * B) * (z * D) by intros; ring,
    hscale]
  ring

/-- A dyadic dilation translates the UV cutoff index by its exponent,
while the lower cutoff stays at radius two in the new coordinates. -/
theorem nativeUVC3_uvCutoff_dyadicShift (k N : ℤ) (r : ℝ) :
    GMT17Native.chartProfile ((2 : ℝ)^k * (2 : ℝ)^(-N) * r) =
      GMT17Native.chartProfile ((2 : ℝ)^(-(N-k)) * r) := by
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [show k + -N = -(N-k) by omega]

/-- Every positive dilation sits between consecutive dyadic dilations.
The same integer shift is used for every upper cutoff index. -/
theorem nativeUVC3_dyadicShift_exists (s : ℝ) (hs : 0 < s) :
    ∃ k : ℤ, (2 : ℝ)^k ≤ s ∧ s ≤ (2 : ℝ)^(k+1) := by
  let a := Real.logb 2 s
  have ha : (2 : ℝ)^a = s := Real.rpow_logb (by norm_num) (by norm_num) hs
  refine ⟨⌊a⌋, ?_, ?_⟩
  · rw [← ha, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le a)
  · rw [← ha, ← Real.rpow_intCast, Int.cast_add, Int.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.lt_floor_add_one a).le

/-- The non-dyadic change of upper regulator is confined to one
upper annulus. This support statement keeps the actual shifted
regulator and compares it to the integer-indexed canonical cutoff. -/
theorem nativeUVC3_uvCutoff_shiftRemainder_support
    (s r : ℝ) (k N : ℤ) (hr : 0 ≤ r)
    (hlo : (2 : ℝ)^k ≤ s) (hhi : s ≤ (2 : ℝ)^(k+1))
    (hne : GMT17Native.chartProfile (s * (2 : ℝ)^(-N) * r) ≠
      GMT17Native.chartProfile ((2 : ℝ)^(-(N-k)) * r)) :
    (2 : ℝ)^(N-k-1) < r ∧ r < 2 * (2 : ℝ)^(N-k) := by
  let B : ℝ := (2 : ℝ)^(N-k)
  have hB : 0 < B := by dsimp [B]; positivity
  have hprod : (2 : ℝ)^k * (2 : ℝ)^(-N) = B⁻¹ := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    dsimp [B]
    rw [← zpow_neg]
    congr 1
    omega
  have hprev : (2 : ℝ)^(N-k-1) = B/2 := by
    dsimp [B]
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have hlo' : B⁻¹ ≤ s * (2 : ℝ)^(-N) := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_right hlo (by positivity)
  have hhi' : s * (2 : ℝ)^(-N) ≤ 2 * B⁻¹ := by
    calc
      _ ≤ (2 : ℝ)^(k+1) * (2 : ℝ)^(-N) :=
        mul_le_mul_of_nonneg_right hhi (by positivity)
      _ = _ := by rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm _ 2,
        mul_assoc, hprod]
  have hcanon : (2 : ℝ)^(-(N-k)) = B⁻¹ := zpow_neg _ _
  rw [hprev]
  rw [hcanon] at hne
  constructor
  · by_contra! hsmall
    have hupper : s * (2 : ℝ)^(-N) * r ≤ 1 := by
      apply (mul_le_mul_of_nonneg_right hhi' hr).trans
      rw [mul_comm 2 B⁻¹, mul_assoc, inv_mul_le_iff₀ hB, mul_one]
      linarith
    have hcanonical : B⁻¹ * r ≤ 1 := by
      rw [inv_mul_le_iff₀ hB, mul_one]
      linarith
    exact hne ((GMT17Native.chartProfile.eq_one _ hupper).trans
      (GMT17Native.chartProfile.eq_one _ hcanonical).symm)
  · by_contra! hlarge
    have hcanonical : 2 ≤ B⁻¹ * r := by
      rw [le_inv_mul_iff₀ hB, mul_comm B 2]
      exact hlarge
    have hupper := hcanonical.trans (mul_le_mul_of_nonneg_right hlo' hr)
    exact hne ((GMT17Native.chartProfile.eq_zero _ hupper).trans
      (GMT17Native.chartProfile.eq_zero _ hcanonical).symm)

end TiltedIsing.Impl.Reference
