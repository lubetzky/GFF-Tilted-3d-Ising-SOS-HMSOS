-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarColourSum
public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarMaskedWords
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarModeVariation
import TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # The signed exterior read from the prepared transfer jets -/

public section

open MeasureTheory
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The actual prepared transfer jets supply each ordered colour sum
and hence the full exterior fibre. Finite total variation supplies
absolute convergence of the test, including the zero-displacement row. -/
theorem packet8_finiteWindowScalarMode_hasSum_exterior_of_preparedTransferJets
    (w : Window) (g : ℝ) (j : ℕ) (hj : j < jointStop w)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (U : SelectedPlaneWords) (q : ℤ × ℤ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (A : Fin 2 → Fin 3 → PilotEntry w → ℂ)
    (hV : ∀ f m β col, Even f → 0 < f → m ≤ 2 → IsFiniteMeasure (U f m β col).variation) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let s := c/2
    let z := zAt w g j
    let tr (e : PilotEntry w) := e.2.1.val - e.1.val
    let X (col : Fin 2 → Fin 3) (t : Fin 2 → ℂ) :=
      gmt20NativeShellInput P c w.L z
        (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e => t i * A i (col i) e) j))
    let X₀ := substitute (gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))
    let b := basis (irDim c w.L)
    let Q := nativeReceivingLowModeProjection c w.L j
    let d (col : Fin 2 → Fin 3) (i : Fin 2) :=
      ∑ u, (fderiv ℂ (fun t => b.coord u (X col t)) 0 (Pi.single i 1)) • b u
    let m (col : Fin 2 → Fin 3) := ∑ u, gmt20MixedDerivative (fun t => b.coord u (X col t)) • b u
    let Y (col : Fin 2 → Fin 3) {k : ℕ} (i l : Fin k) :=
      let base (_ : Fin k) := X col 0
      if l = i then Function.update base i (m col)
      else Function.update (Function.update base i (d col 1)) l (d col 0)
    (∀ i e, (∑ k, A i k e) = if tr e = (if i = 0 then q else -q) then 1 else 0) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z) X₀ n)‖) →
    (∑' o, (selectedP180FiniteWindowOccurrenceTerm w g j U o).variation Set.univ) ≠ ⊤ →
    (∀ (col : Fin 2 → Fin 3) (r : ℕ) (i l h : Fin (r+1)) u,
      HasSum (fun p : SelectedScalarInputWord => b.coord u
        (Q (selectedScalarAllocatedTransferWord w U col q (![l,i] : Fin 2 → Fin (r+1)) h p)))
        (b.coord u (Q (Y col i l h)))) →
    HasSum (fun o => (s : ℂ)^2 * ∫ᵛ x,
      Complex.exp (Complex.I * (dot (packet7C3WardPeriodicMode w.L q)
        (s⁻¹ • (x (.inr 0) - x (.inr 1))) : ℂ))
      ∂[ContinuousLinearMap.mul ℝ ℂ; selectedP180FiniteWindowOccurrenceTerm w g j U o])
      (∑ r ∈ Finset.univ.filter (fun r : Fin 2 → PilotEntry w => tr (r 1) = -q),
        ∑ e, finiteExteriorTerm w g J r j e) := by
  classical
  intro c P s z tr X X₀ b Q d m Y hA hVac hMass hJets
  have hInputs (shape : SelectedP180ScalarShape) (col : Fin 2 → Fin 3) (i : Fin (shape.r+1)) :
      IsFiniteMeasure (selectedPlaneVertexInput shape U col i).variation := by
    apply hV _ _ _ _ (shape.fields_even i) (shape.fields_positive i)
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective _ (shape.sourceSlots_ordered i).injective
  have hColour (r : ℕ) (col : Fin 2 → Fin 3) :
      HasSum (fun p : SelectedP180ScalarTuple r =>
        finiteWindowScalarModeShapeRead w g j ((selectedP180ScalarTupleEquiv r) p).val U col q)
        (gmt20MixedDerivative (finiteWindowScalarLogOrder w g J (fun i e => A i (col i) e) j (r+1))) :=
    packet8_finiteWindowScalarModeTuple_hasSum_of_maskedTransferWords w g j r hj U col q
      J (fun i e => A i (col i) e) hreg (hJets col r) hV
  exact packet8_finiteWindowScalarMode_hasSum_exterior_of_colourOrders w g j hj U q J
    hreg hModes A hInputs hColour hA hVac
    (finiteWindowScalarMode_summable_norm_of_variation w g j U q hMass)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
