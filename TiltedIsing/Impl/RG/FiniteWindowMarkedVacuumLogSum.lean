-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedLogSummation
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedScalarEnvelope
import all TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # Normal summation of marked scalar orders from the ordinary vacuum log -/

public section

open Filter Metric
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- Absolute summability of the ordinary vacuum logarithm at a fixed regular window
pays for summing the marked scalar derivatives over positive connected orders. -/
theorem packet9MarkedScalarLog_mixedDerivative_hasSum_of_zeroVacuumSummable
    (w : Window) (g : ℝ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin m → PilotEntry w → ℂ) (j : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let X₀ := substitute (gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z) X₀ n)‖) →
    HasSum (fun r => gmt20MixedDerivative (packet9MarkedScalarLogOrder w g J a j (r + 1)))
      (gmt20MixedDerivative (fun t =>
        packet9PilotAmplitudeShell w g J j (fun i e => t i * a i e))) := by
  intro c P z X₀ hVacuum
  obtain ⟨R, hR, E, hE, hAnalytic, hValue⟩ :=
    finiteWindowPreparedLogOrder_envelope_of_zeroVacuumSummable_and_vacuumPrefix w g J a j
      (fun k hk => packet9PilotAmplitudeVacuum_ne_zero w g J hreg k (hk.trans hj.le)) hVacuum
  have hVac : ∀ᶠ t : Fin m → ℂ in 𝓝 0,
      scalarPart (packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j) ≠ 0 := by
    filter_upwards [ball_mem_nhds (0 : Fin m → ℂ) hR] with t ht
    exact (hValue t ht).1
  have hAll := packet9MarkedScalarLog_mixedDerivative_hasSum_of_ballEnvelope w g hm J a j hj
    R hR (E ∅) (hE ∅) hVac (fun n => hAnalytic n ∅)
    (fun n t ht => (hValue t ht).2 n ∅)
  have hZero : packet9MarkedScalarLogOrder w g J a j 0 = 0 := by
    funext t
    simp [packet9MarkedScalarLogOrder, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
  have hDerivZero : gmt20MixedDerivative (packet9MarkedScalarLogOrder w g J a j 0) = 0 := by
    simp [hZero, gmt20MixedDerivative]
  have hTail := (hasSum_nat_add_iff' 1).mpr hAll
  simpa only [Finset.sum_range_one, hDerivZero, sub_zero] using hTail

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
