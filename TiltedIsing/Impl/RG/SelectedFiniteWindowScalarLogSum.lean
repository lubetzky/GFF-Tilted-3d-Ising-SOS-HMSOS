-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAmplitudeSuccessor
public import TiltedIsing.Impl.RG.SignedReferenceShells
public import TiltedIsing.Impl.Reference.ReceivingContractions
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsAnalyticSeries
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOrderReadout
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedResummation
import all TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
import Mathlib.Tactic

/-! # Normal summation of the two-source logarithmic orders -/

public section

open Filter Metric
open scoped Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

private theorem mixedDerivative_hasSum_of_ballEnvelope {f : ℕ → (Fin 2 → ℂ) → ℂ}
    {B : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (hB : Summable B)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) (ball 0 R))
    (hval : ∀ n t, t ∈ ball 0 R → ‖f n t‖ ≤ B n) :
    HasSum (fun n => gmt20MixedDerivative (f n))
      (gmt20MixedDerivative (fun t => ∑' n, f n t)) := by
  let E := Fin 2 → ℂ
  let v (i : Fin 2) : E := Pi.single i 1
  let H (t : E) := ∑' n, f n t
  let d (n : ℕ) (t : E) := fderiv ℂ (f n) t
  have hhalf : R / 2 < R := by linarith
  have hd n t (ht : t ∈ ball (0 : E) (R / 2)) :
      ‖d n t‖ ≤ (2 / (R - R / 2)) * B n := by
    exact (Packet3.norm_fderiv_le_of_ball_bound hhalf ht (hf n).differentiableOn (hval n)).trans_eq (by ring)
  have hfirst := Packet3.NormallyRepresents.of_wide_ball_envelope hhalf hB hf hval
  have heq : (fun t : E => ∑' n, d n t) =ᶠ[𝓝 0] fderiv ℂ H := by
    filter_upwards [ball_mem_nhds (0 : E) (show 0 < R / 2 by positivity)] with t ht
    exact (hfirst.2.2.2.2.2.2 t ht).2.tsum_eq
  have hsecond := Packet3.NormallyRepresents.of_wide_ball_envelope
    (show R / 4 < R / 2 by linarith) (hB.mul_left (2 / (R - R / 2)))
    (fun n => (hf n).fderiv.mono (ball_subset_ball hhalf.le)) hd
  have hs := (hsecond.2.2.2.2.2.2 0 (mem_ball_self (show 0 < R / 4 by positivity))).2
  have hder := heq.fderiv_eq (𝕜 := ℂ)
  rw [hder] at hs
  have heval := hs.map ((ContinuousLinearMap.apply ℂ ℂ (v 1)).comp
    (ContinuousLinearMap.apply ℂ (E →L[ℂ] ℂ) (v 0))) (by fun_prop)
  simpa only [gmt20MixedDerivative, iteratedFDeriv_two_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, Function.comp_def, H, d, v] using heval

private theorem mixedDerivative_eq_of_centeredGerm
    {F H : (Fin 2 → ℂ) → ℂ} (hH : AnalyticAt ℂ H 0)
    (h : F =ᶠ[𝓝 0] H - (fun _ => H 0)) :
    gmt20MixedDerivative F = gmt20MixedDerivative H := by
  have hc : iteratedFDeriv ℂ 2 (fun _ : Fin 2 → ℂ => H 0) 0 = 0 := by
    rw [iteratedFDeriv_succ_const, Pi.zero_apply]
  have hcongr : iteratedFDeriv ℂ 2 F 0 = iteratedFDeriv ℂ 2 (H - fun _ => H 0) 0 :=
    (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℂ) h 2).eq_of_nhds
  rw [iteratedFDeriv_sub_apply hH.contDiffAt contDiffAt_const, hc, sub_zero] at hcongr
  exact DFunLike.congr_fun hcongr _

/-- The scalar of one logarithmic order of the actual prepared
finite-window amplitude history. -/
@[expose] noncomputable def finiteWindowScalarLogOrder (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin 2 → PilotEntry w → ℂ) (j n : ℕ) (t : Fin 2 → ℂ) : ℂ :=
  let c := packet7InitialRadius w.D
  let P := packet7C3Parameters w.D
  let z := zAt w g j
  let V := packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j
  let X := substitute (gmt20NativeShellInput P c w.L z (logNormalized V))
  scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z) X n)

private theorem finiteWindowScalarLog_centeredGerm_of_vacuumLog
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin 2 → PilotEntry w → ℂ) (j : ℕ) (hj : j < jointStop w)
    (hv : ∀ᶠ t : Fin 2 → ℂ in 𝓝 0,
      scalarPart (packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j) ≠ 0 ∧
      Summable (fun n => ‖finiteWindowScalarLogOrder w g J a j n t‖))
    (hH : ContinuousAt (fun t => ∑' n, finiteWindowScalarLogOrder w g J a j n t) 0) :
    (fun t => packet9PilotAmplitudeShell w g J j (fun i e => t i * a i e)) =ᶠ[𝓝 0]
      fun t => (∑' n, finiteWindowScalarLogOrder w g J a j n t) -
        (∑' n, finiteWindowScalarLogOrder w g J a j n 0) := by
  let amp (t : Fin 2 → ℂ) (i : Fin 2) (e : PilotEntry w) : ℂ := t i * a i e
  have hzero : amp 0 = 0 := by ext i e; exact zero_mul _
  exact packet8_finiteWindowAmplitudeShell_eventuallyEq_of_vacuumLog w g J amp hzero j hj hv hH

/-- The two-source derivative of the actual finite-window shell logarithm
is the signed sum of its logarithmic-order derivatives. The value envelope
on one amplitude ball pays both differentiations before the sum is taken. -/
theorem packet8_finiteWindowScalarLog_mixedDerivative_hasSum_of_ballEnvelope
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin 2 → PilotEntry w → ℂ) (j : ℕ) (hj : j < jointStop w)
    (R : ℝ) (hR : 0 < R) (B : ℕ → ℝ) (hB : Summable B)
    (hv : ∀ᶠ t : Fin 2 → ℂ in 𝓝 0,
      scalarPart (packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j) ≠ 0)
    (han : ∀ n, AnalyticOnNhd ℂ (finiteWindowScalarLogOrder w g J a j n) (ball 0 R))
    (hval : ∀ n t, t ∈ ball 0 R → ‖finiteWindowScalarLogOrder w g J a j n t‖ ≤ B n) :
    HasSum (fun n => gmt20MixedDerivative (finiteWindowScalarLogOrder w g J a j n))
      (gmt20MixedDerivative (fun t =>
        packet9PilotAmplitudeShell w g J j (fun i e => t i * a i e))) := by
  let H (t : Fin 2 → ℂ) := ∑' n, finiteWindowScalarLogOrder w g J a j n t
  have hH : AnalyticAt ℂ H 0 := Packet3.analyticAt_tsum_of_ball_envelope hR hB han hval
  have hMass : ∀ᶠ t : Fin 2 → ℂ in 𝓝 0,
      scalarPart (packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j) ≠ 0 ∧
      Summable (fun n => ‖finiteWindowScalarLogOrder w g J a j n t‖) := by
    filter_upwards [hv, ball_mem_nhds (0 : Fin 2 → ℂ) hR] with t ht hball
    exact ⟨ht, Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hval n t hball) hB⟩
  have hm := mixedDerivative_eq_of_centeredGerm hH
    (finiteWindowScalarLog_centeredGerm_of_vacuumLog w g J a j hj hMass hH.continuousAt)
  rw [hm]
  exact mixedDerivative_hasSum_of_ballEnvelope hR hB han hval

section

attribute [local instance] Packet7R1.resumFinite Packet7R1.resumNormed Packet7R1.resumAlgebra

/-- Every scalar logarithmic order is analytic on one disc at a regular
finite window. The disc is taken on the prepared amplitude history before
choosing the logarithmic order. -/
theorem finiteWindowScalarLogOrder_analyticDisc_of_regular
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin 2 → PilotEntry w → ℂ) (j : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    ∃ R > 0,
      (∀ t ∈ ball (0 : Fin 2 → ℂ) R,
        scalarPart (packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j) ≠ 0) ∧
      ∀ n, AnalyticOnNhd ℂ (finiteWindowScalarLogOrder w g J a j n) (ball 0 R) := by
  classical
  let c := packet7InitialRadius w.D
  let : IsTopologicalAddGroup (Alg (irDim c w.L)) := SeminormedAddCommGroup.toIsTopologicalAddGroup
  let : IsBoundedSMul ℂ (Alg (irDim c w.L)) :=
    IsBoundedSMul.of_norm_smul_le (Packet7R1.resumAlgebra (irDim c w.L)).norm_smul_le
  let : ContinuousSMul ℂ (Alg (irDim c w.L)) := IsBoundedSMul.continuousSMul
  let P := packet7C3Parameters w.D
  let z := zAt w g j
  let X (A : Fin 2 → PilotEntry w → ℂ) := substitute (gmt20NativeShellInput P c w.L z
    (logNormalized (packet9PilotAmplitudeHistory w g J A j)))
  let b := basis (irDim c w.L)
  let : FiniteDimensional ℂ (Alg (irDim c w.L)) := Module.Finite.of_basis b
  let A : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → PilotEntry w → ℂ) :=
    ({ toFun := fun t i e => t i * a i e
       map_add' := by intro x y; ext i e; exact add_mul _ _ _
       map_smul' := by intro k x; ext i e; exact mul_assoc _ _ _ } :
      (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → PilotEntry w → ℂ)).toContinuousLinearMap
  have hV := packet9PilotAmplitudeHistory_algCoordsAnalytic w g J hreg j hj.le
  have hv := packet9PilotAmplitudeVacuum_ne_zero w g J hreg j hj.le
  have hZero : A 0 = 0 := map_zero A
  have hcVac : AnalyticAt ℂ (fun Y => scalarPart (packet9PilotAmplitudeHistory w g J Y j)) (A 0) :=
    hZero.symm ▸ hV ∅
  have hv0 : scalarPart (packet9PilotAmplitudeHistory w g J (A 0) j) ≠ 0 := by
    rw [hZero]
    exact hv
  have hVac : ∀ᶠ t : Fin 2 → ℂ in 𝓝 0,
      scalarPart (packet9PilotAmplitudeHistory w g J (A t) j) ≠ 0 :=
    (hcVac.comp (A.analyticAt 0)).continuousAt.eventually_ne hv0
  have hPrep := packet9PilotAmplitudeShellInput_algCoordsAnalytic w g J j hV hv
  have hX : Packet9FiniteWindowAlgCoordsAnalytic X 0 :=
    packet9PilotCoordsLinearMap substitute.toLinearMap hPrep
  have hAt (u : Finset (Fin (4 * irDim c w.L))) :
      AnalyticAt ℂ (fun t => b.coord u (X (A t))) 0 := by
    have hcenter : AnalyticAt ℂ (fun Y => b.coord u (X Y)) (A 0) := hZero.symm ▸ hX u
    exact hcenter.comp (A.analyticAt 0)
  have he : ∀ᶠ t : Fin 2 → ℂ in 𝓝 0, ∀ u : Finset (Fin (4 * irDim c w.L)),
      AnalyticAt ℂ (fun v => b.coord u (X (A v))) t :=
    eventually_all.mpr fun u => (hAt u).eventually_analyticAt
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (he.and hVac)
  refine ⟨R, hR, fun t ht => (hball ht).2, fun n t ht => ?_⟩
  have hXA : AnalyticAt ℂ (fun v => X (A v)) t := by
    have hb : (fun v => X (A v)) = fun v =>
        ∑ u, b.coord u (X (A v)) • b u := by
      funext v
      exact (b.sum_repr (X (A v))).symm
    rw [hb]
    refine Finset.analyticAt_fun_sum Finset.univ fun u _ => ?_
    let C : ℂ →L[ℂ] Alg (irDim c w.L) := (ContinuousLinearMap.id ℂ ℂ).smulRight (b u)
    exact (C.analyticAt _).comp ((hball ht).1 u)
  let F := (partialWick (P.shellCovariance c w.L j z)).toContinuousLinearMap
  have hlog := Packet3.vacuumPlanarSpatial_logOrder_analyticAt F hXA n
  let read₀ : Alg (irDim c w.L) →ₗ[ℂ] ℂ := scalarPart
  let read : Alg (irDim c w.L) →L[ℂ] ℂ := read₀.toContinuousLinearMap
  change AnalyticAt ℂ (fun v => scalarPart (stepLogCoefficient
    (P.shellCovariance c w.L j z) (X (A v)) n)) t
  unfold stepLogCoefficient
  exact (read.analyticAt _).comp hlog

end

/-- At a regular window the value envelope alone pays the analytic passage
from all scalar logarithmic orders to the two-source shell derivative. -/
theorem packet8_finiteWindowScalarLog_mixedDerivative_hasSum_of_regular_and_ballEnvelope
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin 2 → PilotEntry w → ℂ) (j : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (R : ℝ) (hR : 0 < R) (B : ℕ → ℝ) (hB : Summable B)
    (hval : ∀ n t, t ∈ ball 0 R → ‖finiteWindowScalarLogOrder w g J a j n t‖ ≤ B n) :
    HasSum (fun n => gmt20MixedDerivative (finiteWindowScalarLogOrder w g J a j n))
      (gmt20MixedDerivative (fun t =>
        packet9PilotAmplitudeShell w g J j (fun i e => t i * a i e))) := by
  obtain ⟨r, hr, hv, han⟩ := finiteWindowScalarLogOrder_analyticDisc_of_regular w g J a j hj hreg
  have hsub : ball (0 : Fin 2 → ℂ) (min R r) ⊆ ball 0 r := ball_subset_ball (min_le_right _ _)
  have hVac : ∀ᶠ t : Fin 2 → ℂ in 𝓝 0,
      scalarPart (packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j) ≠ 0 := by
    filter_upwards [ball_mem_nhds (0 : Fin 2 → ℂ) hr] with t ht
    exact hv t ht
  exact packet8_finiteWindowScalarLog_mixedDerivative_hasSum_of_ballEnvelope w g J a j hj
    (min R r) (lt_min hR hr) B hB hVac
    (fun n => (han n).mono hsub) (fun n t ht => hval n t (ball_subset_ball (min_le_left _ _) ht))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
