-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceWindowLogOrders
public import TiltedIsing.Impl.RG.RouteBSelectedExitFromMarkedWindows
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedScalarEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarLogSum
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # Finite-window logarithmic summation for the two-mark exit -/

public section

open Filter
open scoped SchwartzMap Topology
open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The physical scalar window guards give the signed logarithmic expansion
for two source slots with their full profiles. The vacuum log supplies an
envelope at this window. -/
theorem routeB_twoMarkWindow_hasSum_logOrders_of_scalarRegularity
    (w : Window) (g : ℝ) (j : ℕ) (hj : j < jointStop w)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hreg : RouteBScalarWindowRegularity w g j) :
    let F := packet9BareProfileFourier J (packet9InitialDensity w.D g)
    HasSum (fun n => gmt20MixedDerivative (routeBWindowShellLogOrder w g F j n))
      (gmt20MixedDerivative (shell w g F j)) := by
  intro F
  let a : Fin 2 → PilotEntry w → ℂ := fun _ _ => 1
  have hHist (t : Fin 2 → ℂ) :
      packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j = W w g F j t := by
    simpa only [a, mul_one] using packet9PilotAmplitudeHistory_allModes_eq_W w g J j t
  have hOrder (n : ℕ) :
      finiteWindowScalarLogOrder w g J a j n = routeBWindowShellLogOrder w g F j n := by
    funext t
    simp only [finiteWindowScalarLogOrder, routeBWindowShellLogOrder, hHist]
  have hShell :
      (fun t => packet9PilotAmplitudeShell w g J j (fun i e => t i * a i e)) = shell w g F j := by
    funext t
    simpa only [a, mul_one, ite_eq_left hj, F] using
      packet9PilotAmplitudeShell_allModes_eq_piecewise w g J j t
  have hPrefix (l : ℕ) (hl : l ≤ j) :=
    packet9PilotAmplitudeVacuum_ne_zero w g J (hreg.2.1 J) l (hl.trans hj.le)
  obtain ⟨R, hR, E, hE, _, hEnv⟩ :=
    finiteWindowPreparedLogOrder_envelope_of_zeroVacuumSummable_and_vacuumPrefix
      w g J a j hPrefix hreg.2.2
  have hSum := packet8_finiteWindowScalarLog_mixedDerivative_hasSum_of_regular_and_ballEnvelope
    w g J a j hj (hreg.2.1 J) R hR (E ∅) (hE ∅)
    (fun n t ht => (hEnv t ht).2 n ∅)
  simpa only [hOrder, hShell] using hSum

/-- On the regular window tails of the physical passage, the two-mark
logarithmic expansion holds at every sufficiently large cutoff. -/
theorem routeB_twoMarkWindow_eventually_hasSum_logOrders_of_scalarRegularity
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hreg : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      RouteBScalarWindowRegularity ⟨D,L,hL,N⟩ g j) :
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      HasSum (fun n => gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n))
        (gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) := by
  intro F
  filter_upwards [hreg, packet8_fixedShell_eventually_lt_jointStop D j] with L hReg hStop
  intro hL
  exact (hReg hL).mono fun N h =>
    routeB_twoMarkWindow_hasSum_logOrders_of_scalarRegularity ⟨D,L,hL,N⟩ g j (hStop hL N) J h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
