-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # Ordered two-source mode readout before the joint stop -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT20Parameters
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The full preterminal two-source coefficient is the signed finite sum
over both ordered mode and chirality choices. The inverse initial-density
factor is included in each slot through the calibrated mode history. -/
theorem packet8_finiteWindowTwoSource_eq_entryShell_sum_of_regular
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (j : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    gmt20MixedDerivative
      (shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j) =
    ∑ r : Fin 2 → PilotEntry w,
      gmt20MixedDerivative (fun t : Fin 2 → ℂ => entryShell w g J r j t) := by
  have hfun : (fun t : Fin 2 → ℂ => packet9PilotAmplitudeShell w g J j (fun i _ => t i)) =
      shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j := by
    funext t
    rw [packet9PilotAmplitudeShell_allModes_eq_piecewise w g J j t, ite_eq_left hj]
  rw [← hfun]
  exact packet9PilotAmplitudeShell_mixedDerivative_eq_entryShell_sum w g J j
    (packet9PilotAmplitudeShell_analyticAt_of_regular w g J hreg j)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
