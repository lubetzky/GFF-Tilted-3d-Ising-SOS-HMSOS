-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSampledShell
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickChartScaling
import Mathlib.Tactic

/-! # Support of the native shell multiplier on the selected chart

On the selected chart, a mode at which the native shell multiplier of either flavour does not
vanish lies strictly inside the adapted sampling radius `2 * infraredScale D.shell j`.  This is the
support hypothesis `hsupp` of `packet7C3NativeWickRoutedIntegral_hasSum_tuples`.  It follows from
`packet7C3Selected_shellMultiplier_eq_sampled` (the native multiplier at `chartInv m` is the sampled
multiplier at `m`) and `criticalComplexReferenceShell_adaptedNorm_lt`. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

/-- On the selected chart, the native shell multiplier of either flavour at `chartInv m` is nonzero
only if the adapted norm of `m` is below `2 * infraredScale D.shell j`. -/
theorem packet7C3Selected_shellMultiplier_support
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
    {b : ℝ} (B : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    (j : ℕ) (z : ℕ → ℂ) :
    let D := packet7C3SelectedChart B i
    ∀ (f : Fin 2) (m : ℝ × ℝ),
      (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j (z j)
        (packet7C3Chirality (referenceLatticeOrientedFlavor D f))
        ((packet7C3Parameters D).chartInv m) ≠ 0 →
      momentumNorm (D.A m) < 2 * infraredScale D.shell j := by
  intro D f m hm
  rw [packet7C3Selected_shellMultiplier_eq_sampled B i j z f m] at hm
  exact criticalComplexReferenceShell_adaptedNorm_lt D z j f m hm

end TiltedIsing.Impl.Reference.Packet7R1
