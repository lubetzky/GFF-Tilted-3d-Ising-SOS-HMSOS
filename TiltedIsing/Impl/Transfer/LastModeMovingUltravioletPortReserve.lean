-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
import Mathlib.Tactic

/-! # Size reserve for the lifted ports of a regular ultraviolet input -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

/-- Two ports of a common lifted planar pattern can be charged one pattern
size in the square-root metric used by the moving fast kernel. The change
to mode coordinates reflects one axis and the common period lift cancels.
This bound pays the two-path pattern reserve for the ultraviolet winding
estimate (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_liftedPatternPort_sqrtDist_le_size
    (P : RGPlanarPattern) {a b : HexVertex}
    (ha : a ∈ rgPlanarPatternSupportFinset P) (hb : b ∈ rgPlanarPatternSupportFinset P)
    (p : HexCoord) :
    Real.sqrt ‖jetShellSite (torusFirstStepModeCoordinates (-a.1) - p) -
        jetShellSite (torusFirstStepModeCoordinates (-b.1) - p)‖ ≤
      (rgPlanarPatternSize P : ℝ) := by
  have hd := torusFirstStep_planarPatternSupport_dist_le P ha hb
  have hnorm :
      ‖jetShellSite (torusFirstStepModeCoordinates (-a.1) - p) -
        jetShellSite (torusFirstStepModeCoordinates (-b.1) - p)‖ =
      ‖jetShellSite a.1 - jetShellSite b.1‖ := by
    simp only [jetShellSite, Complex.norm_def, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, torusFirstStepModeCoordinates, AddEquiv.coe_mk, Equiv.coe_fn_mk,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Int.cast_sub, Int.cast_neg]
    congr 1
    ring
  rw [hnorm]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [sq_nonneg ((rgPlanarPatternSize P : ℝ) - 1)]⟩

end TiltedIsing.Impl.Transfer
