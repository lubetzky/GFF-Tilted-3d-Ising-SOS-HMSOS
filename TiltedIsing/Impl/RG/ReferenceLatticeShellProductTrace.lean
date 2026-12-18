-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShellRadialTrace
public import TiltedIsing.Impl.RG.ReferenceLatticeTorusGreen

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped ContDiff

/-- Every physical shell propagator is smooth. -/
theorem referenceLatticeShellProfilePropagator_contDiff
    (χ : ReferenceLatticeProfile) (h : ℤ) (chirality : Bool) :
    ContDiff ℝ ∞ (referenceLatticeShellProfilePropagator χ h chirality) := by
  change ContDiff ℝ ∞ (fun q => referenceLatticeShellProfilePropagator χ h chirality q)
  simp_rw [referenceLatticeShellProfilePropagator_rescale χ h chirality]
  exact contDiff_const.mul ((referenceLatticeShellProfilePropagator_zero_contDiff χ chirality).comp
    (by fun_prop))

/-- Each physical shell propagator is compactly supported. -/
theorem referenceLatticeShellProfilePropagator_hasCompactSupport
    (χ : ReferenceLatticeProfile) (h : ℤ) (chirality : Bool) :
    HasCompactSupport (referenceLatticeShellProfilePropagator χ h chirality) := by
  let s : ℝ := (2 : ℝ) ^ (-h)
  have hs : 0 < s := by dsimp [s]; positivity
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ × ℝ) (2 / s))
  intro q hq
  by_contra hball
  have hn : 2 / s < ‖q‖ := lt_of_not_ge (by
    intro hnorm
    exact hball (by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm))
  have hrad : 2 ≤ momentumNorm (s • q) := by
    change 2 ≤ momentumNorm (s * q.1, s * q.2)
    rw [momentumNorm_scale q s hs]
    have := momentumProductNorm_le q
    nlinarith [(div_lt_iff₀ hs).mp hn]
  apply hq
  rw [referenceLatticeShellProfilePropagator_rescale]
  simp only [← Complex.ofReal_zpow]
  change (s : ℂ) * referenceLatticeShellProfilePropagator χ 0 chirality (s • q) = 0
  rw [referenceLatticeShellProfilePropagator,
    referenceLatticeShellProfileCutoff_zero_above χ (s • q) hrad]
  simp

/-- Products of physical shell propagators are integrable. -/
theorem referenceLattice_shellProduct_integrable
    (χ : ReferenceLatticeProfile) (chirality : Bool) (h j : ℤ) :
    Integrable (fun q => referenceLatticeShellProfilePropagator χ h chirality q *
      referenceLatticeShellProfilePropagator χ j chirality q) := by
  exact ((referenceLatticeShellProfilePropagator_contDiff χ h chirality).continuous.mul
    (referenceLatticeShellProfilePropagator_contDiff χ j chirality).continuous).integrable_of_hasCompactSupport
      (referenceLatticeShellProfilePropagator_hasCompactSupport χ h chirality).mul_right

/-- The continuum zero-momentum mixed shell bubble vanishes at every pair of scales. -/
theorem referenceLattice_shellProduct_continuum_integral_eq_zero
    (χ : ReferenceLatticeProfile) (chirality : Bool) (h j : ℤ) :
    (∫ q : ℝ × ℝ, referenceLatticeShellProfilePropagator χ h chirality q *
      referenceLatticeShellProfilePropagator χ j chirality q) = 0 := by
  convert referenceLattice_mixed_endpoint_continuum_trace_eq_zero χ chirality h (h - 1) j (j - 1) using 1
  congr 1
  funext q
  simp only [referenceLatticeShellProfilePropagator, referenceLatticeShellProfileCutoff,
    Complex.ofReal_sub, Complex.ofReal_mul, div_mul_div_comm, ← pow_two]

end TiltedIsing.Impl.RG
