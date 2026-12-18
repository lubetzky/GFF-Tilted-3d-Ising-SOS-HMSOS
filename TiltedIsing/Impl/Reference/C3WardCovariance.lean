-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardCutoff
public import TiltedIsing.Impl.Reference.C3WardLabelledWeight
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import Mathlib.Tactic

/-! # Finite mode support and covariance in the Ward field units

The proof of Proposition 5.50 [`thm:sharp-source-flow`]. At positive period the active Ward momenta
are included among the native UV modes. Restoring the retained scale-zero
covariance then gives the original ultraviolet cutoff in canonical units.
-/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

/-- The active canonical mode has an address in the native UV algebra
and a nonzero native mask at the same cutoff. -/
theorem packet7C3WardActiveMode_mem_irModes
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (L : ℝ) (hL : 0 < L) (N : ℕ) (n : ℤ × ℤ) :
    n ∈ referenceLatticeRetainedModeSet G.shell.referenceLatticeProfile (L • 1) N ↔
      n ∈ irModes (gmt20NativeUVRadius N) L ∧
        packet7C3UVProfile.cutoff (packet7C3Parameters G) L N n ≠ 0 := by
  change referenceLatticeCutoffMultiplier G.shell.referenceLatticeProfile (L • 1) N n ≠ 0 ↔ _
  rw [packet7C3WardCutoff_eq_native G hχ L hL, ← packet7C3_uvCutoff_eq]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  by_contra hn
  have hb : 0 < gmt20NativeUVRadius N := by unfold gmt20NativeUVRadius; positivity
  have hp := le_planeNorm_of_not_mem_irModes hb hL hn
  apply h
  apply packet7C3UVProfile.eq_zero
  rw [modeMomentum, chartInv_chart]
  simpa only [gmt20NativeUVRadius, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    neg_add_cancel_left, zpow_one] using mul_le_mul_of_nonneg_left hp
      (show 0 ≤ (2 : ℝ) ^ (-(N : ℤ)) by positivity)

/-- The retained scale-zero covariance on a UV label is extended by zero
when that label lies outside the retained native carrier. -/
noncomputable def packet7C3WardRetainedModeCovariance
    (G : AdaptedInfraredCutoffData) (L : ℝ) (n : ℤ × ℤ) (ω : ℤˣ) : ℂ := by
  classical
  exact if h : n ∈ irModes (packet7InitialRadius G) L then
    packet7C3RetainedCovariance G L 0
      (irEquiv (packet7InitialRadius G) L (⟨n, h⟩, ω))
    else 0

private theorem retainedModeCovariance_eq_cutoff
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (n : ℤ × ℤ) (ω : ℤˣ) :
    let P := packet7C3Parameters G
    packet7C3WardRetainedModeCovariance G L n ω =
      (L : ℂ)^2 * (P.irCutoff (packet7InitialRadius G) 0 (adaptedMode L n) : ℂ) /
        P.dispersion ω (P.modeMomentum L n) := by
  intro P
  classical
  unfold packet7C3WardRetainedModeCovariance
  split_ifs with h
  · simp only [packet7C3RetainedCovariance, Equiv.symm_apply_apply, P]
  · have hc : 0 < packet7InitialRadius G := by
      unfold packet7InitialRadius
      exact div_pos (mul_pos (by norm_num) G.shell.dStar.property)
        (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos G))
    have hp := le_planeNorm_of_not_mem_irModes hc hL h
    have hcut : P.irCutoff (packet7InitialRadius G) 0 (adaptedMode L n) = 0 := by
      unfold irCutoff irProfile
      rw [pow_zero, one_mul]
      apply P.chi.eq_zero
      exact (le_div_iff₀ hc).mpr (mul_le_mul_of_nonneg_left hp (by norm_num))
    rw [hcut, Complex.ofReal_zero, mul_zero, zero_div]

/-- On each active UV mode the UV-band and retained covariances reconstruct
the full canonical multiplier. The canonical Fourier covariance has the
same torus area and one additional factor of the square-root determinant. -/
theorem packet7C3WardUV_add_retained_eq_canonicalMode
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (L : ℝ) (hL : 0 < L) (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
    (N : ℕ) (n : ReferenceLatticeRetainedMode G.shell.referenceLatticeProfile (L • 1) hB N)
    (ω : ℤˣ) :
    let P := packet7C3Parameters G
    let hn := ((packet7C3WardActiveMode_mem_irModes G hχ L hL N n.val).mp n.property).1
    let i := irEquiv (gmt20NativeUVRadius N) L (⟨n.val, hn⟩, ω)
    (P.sqrtDisc : ℂ) *
        (gmt20NativeUVCovariance P packet7C3UVProfile (packet7InitialRadius G) L N i +
          packet7C3WardRetainedModeCovariance G L n.val ω) =
      (referenceLatticeVolume (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) : ℂ) *
        referenceLatticePropagatorMultiplier G.shell.referenceLatticeProfile (L • 1) hB N
          (decide (ω = 1)) n := by
  intro P hn i
  have hR : packet7C3WardRetainedModeCovariance G L n.val ω =
      (L : ℂ)^2 * (P.irCutoff (packet7InitialRadius G) 0 (adaptedMode L n.val) : ℂ) /
        P.dispersion ω (P.modeMomentum L n.val) := retainedModeCovariance_eq_cutoff G L hL _ _
  rw [hR]
  simp only [gmt20NativeUVCovariance, i, Equiv.symm_apply_apply, Complex.ofReal_sub, mul_sub,
    sub_div, sub_add_cancel]
  rw [referenceLatticeVolume_smul_one_eq, Complex.ofReal_pow,
    referenceLatticePropagatorMultiplier, referenceLatticeTorusMomentum_smul_one_eq hL.ne',
    packet7C3WardCutoff_eq_native G hχ L hL, ← packet7C3_uvCutoff_eq]
  rw [modeMomentum, packet7C3WardDispersion_chart_eq_shellDispersion]
  have hs : (P.sqrtDisc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.sqrtDisc_pos.ne'
  rw [← mul_div_assoc, mul_div_mul_left _ _ hs, mul_div_assoc]
  rfl

end TiltedIsing.Impl.Reference
