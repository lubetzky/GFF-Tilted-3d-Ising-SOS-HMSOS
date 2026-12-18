-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarTupleSum
public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarAritySum
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsAt
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedScalarEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarOrderConservation
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarModeVariation
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarAllocatedNormalization
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # Signed occurrence read at an ordered colour pair -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem hasSum_fixedColour_arity_of_restoredShapes
    (r : ℕ) (test : SelectedP180ShapeHistory → ℂ)
    (f : {d : SelectedP180ScalarShape // d.r = r} → ℂ) (v : ℂ)
    (hAbs : Summable fun o => ‖test o‖)
    (hTuple : HasSum (fun p => f (selectedP180ScalarTupleEquiv r p)) v)
    (hRead : ∀ d, f d = ∑ h : SelectedP180WickOccurrence d.val, test ⟨d.val,h⟩) :
    HasSum (fun o : {o : SelectedP180ShapeHistory // o.1.r + 1 = r+1} => test o.val) v := by
  let I := {d : SelectedP180ScalarShape // d.r = r}
  let F (d : I) := SelectedP180WickOccurrence d.val
  let e : (Σ d, F d) ≃ {o : SelectedP180ShapeHistory // o.1.r + 1 = r+1} :=
    { toFun := fun ⟨d,h⟩ => ⟨⟨d.val,h⟩,congrArg Nat.succ d.property⟩
      invFun := fun ⟨⟨d,h⟩,hd⟩ => ⟨⟨d,Nat.succ.inj hd⟩,h⟩
      left_inv := by rintro ⟨⟨d,hd⟩,h⟩; rfl
      right_inv := by rintro ⟨⟨d,h⟩,hd⟩; rfl }
  have hOuter : HasSum f v := (selectedP180ScalarTupleEquiv r).hasSum_iff.mp hTuple
  apply e.hasSum_iff.mp
  refine hOuter.sigma_of_hasSum (fun d => ?_) (e.summable_iff.mpr (hAbs.subtype _).of_norm)
  rw [hRead d]
  exact hasSum_fintype _

/-- The scalar occurrence sum at one ordered colour pair reads the
opposite-transfer exterior fibre. The chosen colours fix the two
source slots even when they are assigned to the same vertex. -/
theorem packet8_finiteWindowScalarMode_hasSum_exterior_atColour_of_logOrders
    (w : Window) (g : ℝ) (j : ℕ) (hj : j < jointStop w)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (U : SelectedPlaneWords) (col : Fin 2 → Fin 3) (q : ℤ × ℤ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (hV : ∀ (d : SelectedP180ScalarShape) i,
      IsFiniteMeasure (selectedPlaneVertexInput d U col i).variation) :
    let c := packet7InitialRadius w.D
    let s := c/2
    let z := zAt w g j
    let tr (e : PilotEntry w) := e.2.1.val - e.1.val
    let a (i : Fin 2) (e : PilotEntry w) : ℂ := if tr e = (if i = 0 then q else -q) then 1 else 0
    let X₀ := substitute (gmt20NativeShellInput (packet7C3Parameters w.D) c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))
    let test (o : SelectedP180ShapeHistory) := (s : ℂ)^2 * ∫ᵛ x,
      Complex.exp (Complex.I * (dot (packet7C3WardPeriodicMode w.L q)
        (s⁻¹ • (x (.inr 0) - x (.inr 1))) : ℂ))
        ∂[ContinuousLinearMap.mul ℝ ℂ; selectedP180FiniteWindowOccurrenceTerm w g j U ⟨col,o⟩]
    Summable (fun n => ‖scalarPart
      (stepLogCoefficient ((packet7C3Parameters w.D).shellCovariance c w.L j z) X₀ n)‖) →
    Summable (fun o => ‖test o‖) →
    (∀ r, HasSum (fun p : SelectedP180ScalarTuple r =>
      finiteWindowScalarModeShapeRead w g j ((selectedP180ScalarTupleEquiv r) p).val U col q)
      (gmt20MixedDerivative (finiteWindowScalarLogOrder w g J a j (r+1)))) →
    HasSum test (∑ r ∈ Finset.univ.filter (fun r : Fin 2 → PilotEntry w => tr (r 1) = -q),
      ∑ e, finiteExteriorTerm w g J r j e) := by
  classical
  intro c s z tr a X₀ test hVac hAbs hTuple
  let b (i : Fin 2) (e : PilotEntry w) : ℂ := if i = 0 ∨ tr e = -q then 1 else 0
  obtain ⟨R,hR,E,hE,_,hBound⟩ :=
    finiteWindowPreparedLogOrder_envelope_of_zeroVacuumSummable_and_vacuumPrefix w g J b j
      (fun k hk => packet9PilotAmplitudeVacuum_ne_zero w g J hreg k (hk.trans hj.le)) hVac
  have hValue (n : ℕ) (t : Fin 2 → ℂ) (ht : t ∈ ball 0 R) :
      ‖finiteWindowScalarLogOrder w g J b j n t‖ ≤ E ∅ n := (hBound t ht).2 n ∅
  have hTotal := packet8_finiteWindowScalarLog_mixedDerivative_hasSum_of_regular_and_ballEnvelope
    w g J b j hj hreg R hR (E ∅) (hE ∅) hValue
  let arity (o : SelectedP180ShapeHistory) := o.1.r+1
  let e := Equiv.sigmaFiberEquiv arity
  suffices h : HasSum test (gmt20MixedDerivative (fun t =>
      packet9PilotAmplitudeShell w g J j (fun i e => t i * b i e))) by
    rw [← packet8_finiteWindowTwoSource_transferFibre_of_regular w g J j hj (-q) hreg]
    exact h
  apply e.hasSum_iff.mp
  refine hTotal.sigma_of_hasSum (fun k => ?_) (e.summable_iff.mpr hAbs.of_norm)
  cases k with
  | zero =>
    have hZero : finiteWindowScalarLogOrder w g J b j 0 = fun _ => 0 := by
      funext t
      simp [finiteWindowScalarLogOrder, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
    rw [hZero]
    have hD : gmt20MixedDerivative (fun _ : Fin 2 → ℂ => (0 : ℂ)) = 0 := by
      simp [gmt20MixedDerivative]
    rw [hD]
    have : IsEmpty {o // arity o = 0} := ⟨fun o => Nat.succ_ne_zero _ o.property⟩
    exact hasSum_empty
  | succ r =>
    have hOpp := finiteWindowScalarLogOrder_oppositeTransfers_eq_second w g J j (r+1) hj q hreg hModes
    change gmt20MixedDerivative (finiteWindowScalarLogOrder w g J a j (r+1)) =
      gmt20MixedDerivative (finiteWindowScalarLogOrder w g J b j (r+1)) at hOpp
    refine hasSum_fixedColour_arity_of_restoredShapes r test
      (fun d => finiteWindowScalarModeShapeRead w g j d.val U col q) _ hAbs (hOpp ▸ hTuple r) ?_
    intro d
    exact packet8_finiteWindowScalarModeShape_read_eq_placed w g j d.val U col q (hV d.val)

/-- The ordered flat sector jets give the exterior mode read at their
chosen colour pair, with one inverse-period factor on each source slot. -/
theorem packet8_finiteWindowScalarMode_hasSum_exterior_atColour_of_sectorJets
    (w : Window) (g : ℝ) (j : ℕ) (hj : j < jointStop w)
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
    let X₀ := substitute (gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
      (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))
    let test (o : SelectedP180ShapeHistory) := (s : ℂ)^2 * ∫ᵛ x,
      Complex.exp (Complex.I * (dot (packet7C3WardPeriodicMode w.L q)
        (s⁻¹ • (x (.inr 0) - x (.inr 1))) : ℂ))
        ∂[ContinuousLinearMap.mul ℝ ℂ; selectedP180FiniteWindowOccurrenceTerm w g j U ⟨col,o⟩]
    ScalarHistoryRegularity w g
      (packet9BareProfileFourier K (packet9InitialDensity w.D g)) (jointStop w) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient
      ((packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)) X₀ n)‖) →
    (∑' o, (selectedP180FiniteWindowOccurrenceTerm w g j U o).variation univ) ≠ ⊤ →
    HasSum test (∑ r ∈ Finset.univ.filter (fun r : Fin 2 → PilotEntry w => (r 1).2.1.val - (r 1).1.val = -q),
      ∑ e, finiteExteriorTerm w g K r j e) := by
  classical
  intro c s K X₀ test hReg hVac hMass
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
  refine packet8_finiteWindowScalarMode_hasSum_exterior_atColour_of_logOrders w g j hj U col q K hReg hModes
    hInputs hVac hAbs ?_
  intro r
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
  apply packet8_finiteWindowScalarModeTuple_hasSum_of_maskedTransferWords w g j r hj U col q K A hReg _ hV
  intro i l k u
  have hAlg := h.hasSum_allocated hj.le (r+1) hModes hV B col tr hB hReg i l k u
  have hh := finiteWindowScalarAllocated_hasSum_of_unscaledAllocation w j (r+1) U col q X hX i l k u hAlg
  rw [hScale] at hh
  exact hh

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
