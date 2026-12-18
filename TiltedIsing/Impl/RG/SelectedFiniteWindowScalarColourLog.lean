-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarTupleSum
public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarLogSum
import TiltedIsing.Impl.RG.FiniteWindowModeSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOrderReadout
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedResummation
import all TiltedIsing.Impl.Reference.GMT17PureLocalCumulant

/-! # Reassembling the ordered colour pairs at fixed scalar arity -/

public section

open MeasureTheory
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

section

attribute [local instance] resumFinite resumNormed resumAlgebra resumComplete

private theorem scalar_order_analyticAt_amplitudes
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (j r : ℕ) (hj : j < jointStop w) (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let C := P.shellCovariance c w.L j z
    let X (A : Fin 2 → PilotEntry w → ℂ) := substitute (gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g J A j)))
    AnalyticAt ℂ (fun A => scalarPart (stepLogCoefficient C (X A) r)) 0 := by
  classical
  intro c P z C X
  let b := basis (irDim c w.L)
  let : FiniteDimensional ℂ (Alg (irDim c w.L)) := Module.Finite.of_basis b
  let : IsTopologicalAddGroup (Alg (irDim c w.L)) := SeminormedAddCommGroup.toIsTopologicalAddGroup
  let : IsBoundedSMul ℂ (Alg (irDim c w.L)) := IsBoundedSMul.of_norm_smul_le (resumAlgebra _).norm_smul_le
  let : ContinuousSMul ℂ (Alg (irDim c w.L)) := IsBoundedSMul.continuousSMul
  have hV := packet9PilotAmplitudeHistory_algCoordsAnalytic w g J hreg j hj.le
  have hv := packet9PilotAmplitudeVacuum_ne_zero w g J hreg j hj.le
  have hPrep := packet9PilotAmplitudeShellInput_algCoordsAnalytic w g J j hV hv
  have hX : Packet9FiniteWindowAlgCoordsAnalytic X 0 :=
    packet9PilotCoordsLinearMap substitute.toLinearMap hPrep
  have hXA : AnalyticAt ℂ X 0 := by
    have hb : X = fun A => ∑ u, b.coord u (X A) • b u := by
      funext A
      exact (b.sum_repr (X A)).symm
    conv_lhs => rw [hb]
    refine Finset.analyticAt_fun_sum Finset.univ fun u _ => ?_
    let M : ℂ →L[ℂ] Alg (irDim c w.L) := (ContinuousLinearMap.id ℂ ℂ).smulRight (b u)
    exact (M.analyticAt _).comp (hX u)
  let F := (partialWick C).toContinuousLinearMap
  have hlog := Packet3.vacuumPlanarSpatial_logOrder_analyticAt F hXA r
  let read : Alg (irDim c w.L) →L[ℂ] ℂ := (scalarPart : Alg (irDim c w.L) →ₗ[ℂ] ℂ).toContinuousLinearMap
  unfold stepLogCoefficient
  exact (read.analyticAt _).comp hlog

end

/-- The scalar logarithmic order of a sum of three calibrated amplitude
parts per source is multilinear in the two ordered colour selections. -/
theorem finiteWindowScalarLogOrder_mixedDerivative_sum_colours
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (j r : ℕ) (hj : j < jointStop w) (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (a : Fin 2 → Fin 3 → PilotEntry w → ℂ) :
    gmt20MixedDerivative (finiteWindowScalarLogOrder w g J (fun i e => ∑ k, a i k e) j r) =
      ∑ col : Fin 2 → Fin 3, gmt20MixedDerivative
        (finiteWindowScalarLogOrder w g J (fun i e => a i (col i) e) j r) := by
  classical
  let T (A : Fin 2 → Fin 3 → ℂ) (i : Fin 2) (e : PilotEntry w) := ∑ k, A i k * a i k e
  let X (A : Fin 2 → PilotEntry w → ℂ) :=
    gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D) w.L (zAt w g j)
      (logNormalized (packet9PilotAmplitudeHistory w g J A j))
  let F (A : Fin 2 → PilotEntry w → ℂ) := scalarPart (stepLogCoefficient
    ((packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) w.L j (zAt w g j))
    (substitute (X A)) r)
  have hF : AnalyticAt ℂ F 0 := scalar_order_analyticAt_amplitudes w g J j r hj hreg
  have hT : AnalyticAt ℂ T 0 := by
    refine AnalyticAt.pi fun i => AnalyticAt.pi fun e => ?_
    refine Finset.analyticAt_fun_sum Finset.univ fun k _ => ?_
    let p₀ : (Fin 2 → Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) := ContinuousLinearMap.proj i
    let p₁ : (Fin 3 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj k
    let read := p₁.comp p₀
    exact (read.analyticAt _).mul analyticAt_const
  have hZero : T 0 = 0 := by ext i e; simp [T]
  have hFT : AnalyticAt ℂ (fun A => F (T A)) 0 := (hZero.symm ▸ hF).comp hT
  have h := gmt20MixedDerivative_modeAmplitude_sum (fun A => F (T A)) (fun _ _ => 1) hFT
  have hAll (t : Fin 2 → ℂ) : T (fun i _ => t i * 1) = fun i e => t i * ∑ k, a i k e := by
    funext i e
    simp only [T, mul_one, Finset.mul_sum]
  have hOne (col : Fin 2 → Fin 3) (t : Fin 2 → ℂ) :
      T (fun i k => if k = col i then t i * 1 else 0) = fun i e => t i * a i (col i) e := by
    funext i e
    simp [T, ite_mul]
  simp only [hAll, hOne] at h
  exact h

/-- Colourwise restored tuple identities reassemble the full scalar
logarithmic order of the combined calibrated amplitudes. -/
theorem packet8_finiteWindowScalarModeTuple_hasSum_of_colourOrders
    (w : Window) (g : ℝ) (j r : ℕ) (hj : j < jointStop w)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (U : SelectedPlaneWords) (q : ℤ × ℤ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (a : Fin 2 → Fin 3 → PilotEntry w → ℂ)
    (h : ∀ col : Fin 2 → Fin 3, HasSum (fun p : SelectedP180ScalarTuple r =>
      finiteWindowScalarModeShapeRead w g j ((selectedP180ScalarTupleEquiv r) p).val U col q)
      (gmt20MixedDerivative (finiteWindowScalarLogOrder w g J (fun i e => a i (col i) e) j (r+1)))) :
    HasSum (fun t : (Fin 2 → Fin 3) × SelectedP180ScalarTuple r =>
      finiteWindowScalarModeShapeRead w g j ((selectedP180ScalarTupleEquiv r) t.2).val U t.1 q)
      (gmt20MixedDerivative (finiteWindowScalarLogOrder w g J (fun i e => ∑ k, a i k e) j (r+1))) := by
  classical
  rw [finiteWindowScalarLogOrder_mixedDerivative_sum_colours w g J j (r+1) hj hreg a]
  let F (p : (Fin 2 → Fin 3) × SelectedP180ScalarTuple r) :=
    finiteWindowScalarModeShapeRead w g j ((selectedP180ScalarTupleEquiv r) p.2).val U p.1 q
  let e := Equiv.sigmaEquivProd (Fin 2 → Fin 3) (SelectedP180ScalarTuple r)
  have hAbs : Summable (fun p => ‖F (e p)‖) :=
    (summable_sigma_of_nonneg fun _ => norm_nonneg _).2
      ⟨fun col => (h col).summable.norm, Summable.of_finite⟩
  exact e.hasSum_iff.mp ((hasSum_fintype _).sigma_of_hasSum h hAbs.of_norm)

/-- At this connected arity the tested signed placed histories sum to
the mixed logarithmic order of the combined calibrated amplitudes,
given the individual ordered colour-pair identities. -/
theorem packet8_finiteWindowScalarModeArity_hasSum_of_colourOrders
    (w : Window) (g : ℝ) (j r : ℕ) (hj : j < jointStop w)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (U : SelectedPlaneWords) (q : ℤ × ℤ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (a : Fin 2 → Fin 3 → PilotEntry w → ℂ)
    (hV : ∀ (d : SelectedP180ScalarShape) (col : Fin 2 → Fin 3) i,
      IsFiniteMeasure (selectedPlaneVertexInput d U col i).variation)
    (h : ∀ col : Fin 2 → Fin 3, HasSum (fun p : SelectedP180ScalarTuple r =>
      finiteWindowScalarModeShapeRead w g j ((selectedP180ScalarTupleEquiv r) p).val U col q)
      (gmt20MixedDerivative (finiteWindowScalarLogOrder w g J (fun i e => a i (col i) e) j (r+1)))) :
    let s := packet7InitialRadius w.D / 2
    let p := packet7C3WardPeriodicMode w.L q
    let T (o : SelectedP180ScalarOccurrence) :=
      (s : ℂ)^2 * ∫ᵛ x, Complex.exp (Complex.I * (dot p (s⁻¹ • (x (.inr 0) - x (.inr 1))) : ℂ))
        ∂[ContinuousLinearMap.mul ℝ ℂ; selectedP180FiniteWindowOccurrenceTerm w g j U o]
    let I := {o : SelectedP180ScalarOccurrence // o.2.1.r = r}
    Summable (fun o : I => ‖T o.val‖) →
    HasSum (fun o : I => T o.val)
      (gmt20MixedDerivative (finiteWindowScalarLogOrder w g J (fun i e => ∑ k, a i k e) j (r+1))) := by
  intro s p T I hAbs
  exact packet8_finiteWindowScalarMode_hasSum_of_restoredTuples w g j r U q _ hV hAbs
    (packet8_finiteWindowScalarModeTuple_hasSum_of_colourOrders w g j r hj U q J hreg a h)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
