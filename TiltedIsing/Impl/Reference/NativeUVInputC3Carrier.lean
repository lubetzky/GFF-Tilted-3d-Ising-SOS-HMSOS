-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3Radius
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import Mathlib.Tactic

/-! # Exact support of the finite Appendix C.3 Fourier carrier -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

/-- The proof carrier is the entire open disk of radius `2 * 2^M`.
Its definition via the project cutoff does not restrict the (C.3)
band to a smaller set of momenta. -/
theorem nativeUVC3_mem_retainedModeSet_iff (L : ℝ) (M : ℕ) (n : ℤ × ℤ) :
    n ∈ referenceDensityRetainedModeSet L M ↔
      momentumNorm (referenceDensityShellMomentum L n) < 2 * (2 : ℝ)^M := by
  let s : ℝ := (2 : ℝ)^M
  let p := referenceDensityShellMomentum L n
  have hs : 0 < s := by dsimp [s]; positivity
  have hnorm : momentumNorm (s⁻¹ • p) = s⁻¹ * momentumNorm p :=
    momentumNorm_scale p s⁻¹ (inv_pos.mpr hs)
  change honeycombShellCutoff (s⁻¹ • p) ≠ 0 ↔ momentumNorm p < 2 * s
  have hr : momentumNorm (s⁻¹ • p) < 2 ↔ momentumNorm p < 2*s := by
    rw [hnorm, inv_mul_lt_iff₀ hs, mul_comm s 2]
  rw [← hr]
  constructor
  · intro hn
    by_contra! h
    exact hn (honeycombShellCutoff_zero _ h)
  · intro hn
    let q := s⁻¹ • p
    have hq : momentumNorm q ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hsquare := (sq_lt_sq₀ (momentumNorm_nonneg q) (by norm_num : (0 : ℝ) ≤ 2)).mpr hn
    unfold honeycombShellCutoff
    exact (Real.smoothTransition.pos_of_pos (by nlinarith only [hq, hsquare] :
      0 < (4 - (q.1 ^ 2 + q.2 ^ 2)) / 3)).ne'

/-- All the modes of the upper band are accounted for by this finite
carrier, at any lower scale and at any upper scale up to its cap. -/
theorem nativeUVC3ScaleCutoff_zero_of_notMem_retainedModeSet
    (L : ℝ) (M : ℕ) (h : ℤ) (hM : h ≤ M) (n : ℤ × ℤ)
    (hn : n ∉ referenceDensityRetainedModeSet L M) :
    nativeUVC3ScaleCutoff L h n = 0 := by
  have hr : 2 * (2 : ℝ)^M ≤ momentumNorm (referenceDensityShellMomentum L n) :=
    le_of_not_gt ((nativeUVC3_mem_retainedModeSet_iff L M n).not.mp hn)
  have hs : 0 < (2 : ℝ)^h := by positivity
  have hscale : (2 : ℝ)^h ≤ (2 : ℝ)^M := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) hM
  unfold nativeUVC3ScaleCutoff
  apply GMT17Native.chartProfile.eq_zero
  rw [zpow_neg, le_inv_mul_iff₀ hs, mul_comm]
  exact (mul_le_mul_of_nonneg_left hscale (by norm_num)).trans hr

/-- The finite restarted UV action and the (C.3) coefficient use
identical sets of integer labels at each nonnegative upper cutoff. -/
theorem nativeUVC3_mem_retainedModeSet_iff_mem_irModes (L : ℝ) (hL : 0 < L)
    (M : ℕ) (n : ℤ × ℤ) :
    n ∈ referenceDensityRetainedModeSet L M ↔ n ∈ irModes (gmt20NativeUVRadius M) L := by
  have hrad : gmt20NativeUVRadius M = 2 * (2 : ℝ)^M := by
    simp [gmt20NativeUVRadius, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
  rw [nativeUVC3_mem_retainedModeSet_iff, ← hrad]
  change planeNorm (adaptedMode L n) < gmt20NativeUVRadius M ↔ _
  refine ⟨fun h => ?_, fun h => (Finset.mem_filter.mp h).2⟩
  by_contra hn
  have hp : 0 < gmt20NativeUVRadius M := by rw [hrad]; positivity
  exact (not_lt_of_ge (le_planeNorm_of_not_mem_irModes hp hL hn)) h

end TiltedIsing.Impl.Reference
