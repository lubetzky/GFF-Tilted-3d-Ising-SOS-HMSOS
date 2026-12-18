-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarLogSum
public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarTest
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferFibre
import Mathlib.Tactic

/-! # Grouping the signed periodic occurrence readout by logarithmic order -/

public section

open Filter MeasureTheory
open scoped Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- An order-by-order signed identity for the calibrated transfer readout
assembles to the full occurrence sum. The occurrence index retains both
source colours and all compatible histories within each arity. -/
theorem packet8_finiteWindowScalarMode_hasSum_of_logOrders
    (w : Window) (g : ℝ) (j : ℕ) (hj : j < jointStop w)
    (U : SelectedPlaneWords) (q : ℤ × ℤ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (R : ℝ) (hR : 0 < R) (B : ℕ → ℝ) (hB : Summable B) :
    let s := packet7InitialRadius w.D / 2
    let tr (e : PilotEntry w) : ℤ × ℤ := e.2.1.val - e.1.val
    let a (i : Fin 2) (e : PilotEntry w) : ℂ := if i = 0 ∨ tr e = -q then 1 else 0
    let phase (x : Pos 0 2) := Complex.exp (Complex.I *
      (dot (packet7C3WardPeriodicMode w.L q) (s⁻¹ • (x (.inr 0) - x (.inr 1))) : ℂ))
    let test (o : SelectedP180ScalarOccurrence) := (s : ℂ)^2 *
      ∫ᵛ x, phase x ∂[ContinuousLinearMap.mul ℝ ℂ;
        selectedP180FiniteWindowOccurrenceTerm w g j U o]
    let arity (o : SelectedP180ScalarOccurrence) := o.2.1.r + 1
    (∀ k t, t ∈ Metric.ball 0 R → ‖finiteWindowScalarLogOrder w g J a j k t‖ ≤ B k) →
    Summable (fun o => ‖test o‖) →
    (∀ k, HasSum (fun o : {o // arity o = k} => test o.val)
      (gmt20MixedDerivative (finiteWindowScalarLogOrder w g J a j k))) →
    HasSum test (gmt20MixedDerivative (fun t =>
      packet9PilotAmplitudeShell w g J j (fun i e => t i * a i e))) := by
  intro s tr a phase test arity hBnd htest hfibre
  let F (k : ℕ) := {o // arity o = k}
  let e : (Σ k, F k) ≃ SelectedP180ScalarOccurrence := Equiv.sigmaFiberEquiv arity
  have htotal := packet8_finiteWindowScalarLog_mixedDerivative_hasSum_of_regular_and_ballEnvelope
    w g J a j hj hreg R hR B hB hBnd
  have hs : Summable (fun p : Σ k, F k => test (e p)) :=
    e.summable_iff.mpr htest.of_norm
  have hsig := htotal.sigma_of_hasSum
    (fun k => (hfibre k : HasSum (fun o : F k => test (e ⟨k,o⟩)) _)) hs
  exact e.hasSum_iff.mp hsig

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
