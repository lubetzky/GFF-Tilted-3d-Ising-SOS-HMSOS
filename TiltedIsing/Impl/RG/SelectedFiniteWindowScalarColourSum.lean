-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarColourLog
public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarTest
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferFibre
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedScalarEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarAritySum
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarOrderConservation
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # Signed exterior summation from the calibrated colour orders -/

public section

open MeasureTheory Metric
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The full signed colour and occurrence series reads the calibrated
finite exterior fibre. The ordered colour orders use the two opposite
transfers. Conservation allows the finite exterior fibre to use just the
second transfer. Absolute summability includes coincident source pins. -/
theorem packet8_finiteWindowScalarMode_hasSum_exterior_of_colourOrders
    (w : Window) (g : ℝ) (j : ℕ) (hj : j < jointStop w)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (U : SelectedPlaneWords) (q : ℤ × ℤ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (A : Fin 2 → Fin 3 → PilotEntry w → ℂ)
    (hV : ∀ (d : SelectedP180ScalarShape) (col : Fin 2 → Fin 3) i,
      IsFiniteMeasure (selectedPlaneVertexInput d U col i).variation)
    (hColour : ∀ r (col : Fin 2 → Fin 3), HasSum (fun p : SelectedP180ScalarTuple r =>
      finiteWindowScalarModeShapeRead w g j ((selectedP180ScalarTupleEquiv r) p).val U col q)
      (gmt20MixedDerivative (finiteWindowScalarLogOrder w g J (fun i e => A i (col i) e) j (r+1)))) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let s := c/2
    let z := zAt w g j
    let tr (e : PilotEntry w) := e.2.1.val - e.1.val
    let X₀ := substitute (gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))
    let test (o : SelectedP180ScalarOccurrence) := (s : ℂ)^2 * ∫ᵛ x,
      Complex.exp (Complex.I * (dot (packet7C3WardPeriodicMode w.L q)
        (s⁻¹ • (x (.inr 0) - x (.inr 1))) : ℂ))
        ∂[ContinuousLinearMap.mul ℝ ℂ; selectedP180FiniteWindowOccurrenceTerm w g j U o]
    (∀ i e, (∑ k, A i k e) = if tr e = (if i = 0 then q else -q) then 1 else 0) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z) X₀ n)‖) →
    Summable (fun o => ‖test o‖) →
    HasSum test (∑ r ∈ Finset.univ.filter (fun r : Fin 2 → PilotEntry w => tr (r 1) = -q),
      ∑ e, finiteExteriorTerm w g J r j e) := by
  classical
  intro c P s z tr X₀ test hA hVac hAbs
  let b (i : Fin 2) (e : PilotEntry w) : ℂ := if i = 0 ∨ tr e = -q then 1 else 0
  obtain ⟨R,hR,E,hE,_,hBound⟩ :=
    finiteWindowPreparedLogOrder_envelope_of_zeroVacuumSummable_and_vacuumPrefix w g J b j
      (fun k hk => packet9PilotAmplitudeVacuum_ne_zero w g J hreg k (hk.trans hj.le)) hVac
  have hValue (n : ℕ) (t : Fin 2 → ℂ) (ht : t ∈ ball 0 R) :
      ‖finiteWindowScalarLogOrder w g J b j n t‖ ≤ E ∅ n :=
    (hBound t ht).2 n ∅
  have hFibre := packet8_finiteWindowScalarMode_hasSum_of_logOrders w g j hj U q J hreg
    R hR (E ∅) (hE ∅) hValue hAbs
  suffices h : HasSum test (gmt20MixedDerivative
      (fun t => packet9PilotAmplitudeShell w g J j (fun i e => t i * b i e))) by
    rw [← packet8_finiteWindowTwoSource_transferFibre_of_regular w g J j hj (-q) hreg]
    exact h
  apply hFibre
  intro k
  cases k with
  | zero =>
    have hZero : finiteWindowScalarLogOrder w g J b j 0 = fun _ => 0 := by
      funext t
      simp [finiteWindowScalarLogOrder, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
    rw [hZero]
    have hD : gmt20MixedDerivative (fun _ : Fin 2 → ℂ => (0 : ℂ)) = 0 := by
      simp [gmt20MixedDerivative]
    rw [hD]
    have : IsEmpty {o : SelectedP180ScalarOccurrence // o.2.1.r + 1 = 0} :=
      ⟨fun o => Nat.succ_ne_zero _ o.property⟩
    exact hasSum_empty (f := fun o : {o : SelectedP180ScalarOccurrence // o.2.1.r + 1 = 0} => test o.val)
  | succ r =>
    have hh := packet8_finiteWindowScalarModeArity_hasSum_of_colourOrders w g j r hj U q J hreg
      A hV (hColour r) (hAbs.subtype _)
    have hA' : (fun i e => ∑ k, A i k e) =
        (fun i e => if tr e = (if i = 0 then q else -q) then (1 : ℂ) else 0) := by
      funext i e
      exact hA i e
    rw [hA', finiteWindowScalarLogOrder_oppositeTransfers_eq_second w g J j (r+1) hj q hreg hModes] at hh
    let e : {o : SelectedP180ScalarOccurrence // o.2.1.r + 1 = r+1} ≃
        {o : SelectedP180ScalarOccurrence // o.2.1.r = r} :=
      Equiv.subtypeEquivRight (fun _ => ⟨Nat.succ.inj, congrArg Nat.succ⟩)
    exact e.hasSum_iff.mpr hh

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
