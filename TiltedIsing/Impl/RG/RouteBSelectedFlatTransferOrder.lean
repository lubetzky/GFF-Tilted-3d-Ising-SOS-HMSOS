-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarFixedColour
public import TiltedIsing.Impl.RG.RouteBReferenceWindowLogOrders
import all TiltedIsing.Impl.RG.SelectedFiniteWindowScalarFixedColour
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarModeVariation
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarAllocatedNormalization
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # The finite-window scalar read at one transfer and one logarithmic order -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Using every amplitude mode gives the same two-mark logarithmic order as
the physical window history, before any summation in the logarithmic order. -/
theorem routeB_finiteWindowScalarLogOrder_allModes
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j n : ℕ) :
    finiteWindowScalarLogOrder w g J (fun _ _ => 1) j n =
      routeBWindowShellLogOrder w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j n := by
  funext t
  simp only [finiteWindowScalarLogOrder, routeBWindowShellLogOrder, mul_one,
    packet9PilotAmplitudeHistory_allModes_eq_W]

/-- The ordered sector jets give the signed occurrence read at one connected
order and a fixed opposite-transfer pair. Both ordered colour slots and
the two inverse-period amplitude factors are retained. -/
theorem routeB_flatTransferOrder_hasSum_atColour_of_sectorJets
    (w : Window) (g : ℝ) (j r : ℕ) (hj : j < jointStop w)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (U : SelectedPlaneWords) (a : Fin 3 → Bool → ℂ) (col : Fin 2 → Fin 3) (q : ℤ × ℤ)
    (B : 𝓢(ReferenceSamplingPlane, ℂ))
    (h : PlaneContract.P267ConservingSectorJetsAt w g j U a)
    (hB : ∀ i : Fin 2, packet8ProfileFourier B ((packet7C3Parameters w.D).chart
      (packet7C3WardPeriodicMode w.L (if i = 0 then q else -q))) = 1)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (hV : ∀ f m β col, Even f → 0 < f → m ≤ 2 → IsFiniteMeasure (U f m β col).variation) :
    let c := packet7InitialRadius w.D
    let s := c/2
    let K (i : Fin 2) (χ : Bool) := a (col i) χ • ((w.L : ℂ) • B)
    let test (o : SelectedP180ShapeHistory) := (s : ℂ)^2 * ∫ᵛ x,
      Complex.exp (Complex.I * (dot (packet7C3WardPeriodicMode w.L q)
        (s⁻¹ • (x (.inr 0) - x (.inr 1))) : ℂ))
        ∂[ContinuousLinearMap.mul ℝ ℂ; selectedP180FiniteWindowOccurrenceTerm w g j U ⟨col,o⟩]
    ScalarHistoryRegularity w g
      (packet9BareProfileFourier K (packet9InitialDensity w.D g)) (jointStop w) →
    (∑' o, (selectedP180FiniteWindowOccurrenceTerm w g j U o).variation univ) ≠ ⊤ →
    HasSum (fun o : {o : SelectedP180ShapeHistory // o.1.r + 1 = r+1} => test o.val)
      (gmt20MixedDerivative (finiteWindowScalarLogOrder w g K
        (fun i e => if e.2.1.val - e.1.val = (if i = 0 then q else -q) then 1 else 0) j (r+1))) := by
  classical
  intro c s K test hReg hMass
  have hInputs (d : SelectedP180ScalarShape) (i : Fin (d.r+1)) :
      IsFiniteMeasure (selectedPlaneVertexInput d U col i).variation := by
    apply hV _ _ _ _ (d.fields_even i) (d.fields_positive i)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (d.sourceSlots_ordered i).injective
  let embed (o : SelectedP180ShapeHistory) : SelectedP180ScalarOccurrence := ⟨col,o⟩
  have hEmbed : Function.Injective embed := by
    intro o p h
    change (⟨col,o⟩ : SelectedP180ScalarOccurrence) = ⟨col,p⟩ at h
    exact congrArg (fun o : SelectedP180ScalarOccurrence => o.2) h
  have hAbs : Summable (fun o => ‖test o‖) :=
    (finiteWindowScalarMode_summable_norm_of_variation w g j U q hMass).comp_injective hEmbed
  let tr (i : Fin 2) := if i = 0 then q else -q
  let A (i : Fin 2) (e : PilotEntry w) : ℂ := if e.2.1.val - e.1.val = tr i then 1 else 0
  let A' (t : Fin 2 → ℂ) (i : Fin 2) (e : PilotEntry w) :=
    t i * if e.2.1.val - e.1.val = tr i then (w.L : ℂ) else 0
  let prep := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
  let X (t : Fin 2 → ℂ) := prep (logNormalized (packet9PilotAmplitudeHistory w g K (A' t) j))
  have hA' : AnalyticAt ℂ A' 0 := AnalyticAt.pi fun i => AnalyticAt.pi fun e =>
    ((ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt _).mul analyticAt_const
  have hZero : A' 0 = 0 := by ext i e; simp [A']
  have hPrep := packet9PilotAmplitudeShellInput_algCoordsAnalytic w g K j
    (packet9PilotAmplitudeHistory_algCoordsAnalytic w g K hReg j hj.le)
    (packet9PilotAmplitudeVacuum_ne_zero w g K hReg j hj.le)
  have hX (u) : AnalyticAt ℂ (fun t => (basis _).coord u (X t)) 0 :=
    (hPrep u).comp_of_eq hA' hZero
  have hScale : (fun t => X ((w.L : ℂ)⁻¹ • t)) = fun t =>
      prep (logNormalized (packet9PilotAmplitudeHistory w g K (fun i e => t i * A i e) j)) := by
    have hL : (w.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.pos.ne'
    funext t
    have hAmp : A' ((w.L : ℂ)⁻¹ • t) = fun i e => t i * A i e := by
      funext i e
      by_cases he : e.2.1.val - e.1.val = tr i
      · simp only [A',A,he,ite_true,Pi.smul_apply,smul_eq_mul,mul_one]
        rw [mul_right_comm,inv_mul_cancel₀ hL,one_mul]
      · simp [A',A,he]
    change prep (logNormalized (packet9PilotAmplitudeHistory w g K (A' ((w.L : ℂ)⁻¹ • t)) j)) = _
    rw [hAmp]
  have hTuple := packet8_finiteWindowScalarModeTuple_hasSum_of_maskedTransferWords
    w g j r hj U col q K A hReg (by
      intro i l k u
      have hAlg := h.hasSum_allocated hj.le (r+1) hModes hV B col tr hB hReg i l k u
      have hh := finiteWindowScalarAllocated_hasSum_of_unscaledAllocation w j (r+1)
        U col q X hX i l k u hAlg
      rw [hScale] at hh
      exact hh) hV
  refine hasSum_fixedColour_arity_of_restoredShapes r test
    (fun d => finiteWindowScalarModeShapeRead w g j d.val U col q) _ hAbs hTuple ?_
  intro d
  exact packet8_finiteWindowScalarModeShape_read_eq_placed w g j d.val U col q (hInputs d.val)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
