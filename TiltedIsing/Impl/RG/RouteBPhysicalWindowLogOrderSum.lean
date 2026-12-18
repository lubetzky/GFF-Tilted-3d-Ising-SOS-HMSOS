-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceWindowLogOrders
public import TiltedIsing.Impl.RG.FiniteWindowMarkedVacuumLogSum
import all TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # Physical logarithmic-order summation at positive source arity -/

public section

open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- On a regular window the signed logarithmic orders reconstruct the physical
mixed shell derivative for the full ordered profile list. -/
theorem routeB_window_hasSum_logOrders_of_scalarRegularity
    (w : Window) (g : ℝ) (j : ℕ) (hj : j < jointStop w)
    {m : ℕ} (hm : 0 < m) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let F := packet9BareProfileFourier J (packet9InitialDensity w.D g)
    let X₀ := substitute (gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))
    ScalarHistoryRegularity w g F (jointStop w) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z) X₀ n)‖) →
    HasSum (fun n => gmt20MixedDerivative (routeBWindowShellLogOrder w g F j n))
      (gmt20MixedDerivative (shell w g F j)) := by
  intro c P z F X₀ hreg hVac
  let a : Fin m → PilotEntry w → ℂ := fun _ _ => 1
  have hHist (t : Fin m → ℂ) :
      packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j = W w g F j t := by
    simpa only [a, mul_one] using packet9PilotAmplitudeHistory_allModes_eq_W w g J j t
  have hOrder (n : ℕ) :
      packet9MarkedScalarLogOrder w g J a j n = routeBWindowShellLogOrder w g F j n := by
    funext t
    simp only [packet9MarkedScalarLogOrder, routeBWindowShellLogOrder, hHist]
  have hShell :
      (fun t => packet9PilotAmplitudeShell w g J j (fun i e => t i * a i e)) = shell w g F j := by
    funext t
    simpa only [a, mul_one, ite_eq_left hj, F] using
      packet9PilotAmplitudeShell_allModes_eq_piecewise w g J j t
  have hSum := packet9MarkedScalarLog_mixedDerivative_hasSum_of_zeroVacuumSummable
    w g hm J a j hj hreg hVac
  have hZero : routeBWindowShellLogOrder w g F j 0 = 0 := by
    funext t
    simp [routeBWindowShellLogOrder, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
  have hDerivZero : gmt20MixedDerivative (routeBWindowShellLogOrder w g F j 0) = 0 := by
    simp [hZero, gmt20MixedDerivative]
  rw [hShell] at hSum
  apply (hasSum_nat_add_iff' 1).mp
  simpa only [hOrder, Finset.sum_range_one, hDerivZero, sub_zero] using hSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
