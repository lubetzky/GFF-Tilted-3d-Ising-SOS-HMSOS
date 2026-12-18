-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAmplitudeSuccessor
public import TiltedIsing.Impl.RG.SignedReferenceShells
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsAnalyticSeries
import Mathlib.Tactic

import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedResummation
import all TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOrderReadout
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # Normal summation of scalar logarithmic orders for any source list -/

public section

open Filter Metric
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- A summable value envelope on a complex ball permits taking any fixed ordered derivative
of the sum. Each differentiation uses a smaller ball and the first-derivative Cauchy bound. -/
theorem iteratedFDeriv_apply_hasSum_of_ballEnvelope
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : ℕ → X → ℂ} {B : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (hB : Summable B)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) (ball 0 R))
    (hval : ∀ n t, t ∈ ball 0 R → ‖f n t‖ ≤ B n) {m : ℕ} (v : Fin m → X) :
    HasSum (fun n => iteratedFDeriv ℂ m (f n) 0 v)
      (iteratedFDeriv ℂ m (fun t => ∑' n, f n t) 0 v) := by
  induction m generalizing f B R with
  | zero =>
    simp only [iteratedFDeriv_zero_apply]
    exact ((hB.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n =>
      hval n 0 (mem_ball_self hR))).of_norm).hasSum
  | succ m ih =>
    let H (t : X) := ∑' n, f n t
    let u := v (Fin.last m)
    let eval := ContinuousLinearMap.apply ℂ ℂ u
    let d (n : ℕ) (t : X) := fderiv ℂ (f n) t u
    let C := 2 / (R - R / 2) * ‖u‖
    have hhalf : R / 2 < R := by linarith
    have hhalfPos : 0 < R / 2 := by positivity
    have hNormal := Packet3.NormallyRepresents.of_wide_ball_envelope hhalf hB hf hval
    have hEq : (fun t => ∑' n, d n t) =ᶠ[𝓝 0] fun t => fderiv ℂ H t u := by
      filter_upwards [ball_mem_nhds (0 : X) hhalfPos] with t ht
      exact ((hNormal.2.2.2.2.2.2 t ht).2.map eval eval.continuous).tsum_eq
    have hD (n : ℕ) : AnalyticOnNhd ℂ (d n) (ball 0 (R / 2)) := by
      intro t ht
      exact (eval.analyticAt _).comp ((hf n).fderiv t (ball_subset_ball hhalf.le ht))
    have hDbound (n : ℕ) (t : X) (ht : t ∈ ball 0 (R / 2)) : ‖d n t‖ ≤ C * B n := by
      have hDer := Packet3.norm_fderiv_le_of_ball_bound hhalf ht (hf n).differentiableOn (hval n)
      refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right hDer
        (norm_nonneg u)).trans_eq ?_)
      dsimp only [C]
      ring
    have hIH := ih hhalfPos (hB.mul_left C) hD hDbound (Fin.init v)
    have hAnal : AnalyticAt ℂ H 0 := Packet3.analyticAt_tsum_of_ball_envelope hR hB hf hval
    have hApply (G : X → ℂ) (hG : AnalyticAt ℂ G 0) :
        iteratedFDeriv ℂ (m + 1) G 0 v =
          iteratedFDeriv ℂ m (fun t => fderiv ℂ G t u) 0 (Fin.init v) := by
      rw [iteratedFDeriv_succ_apply_right]
      change _ = iteratedFDeriv ℂ m (eval ∘ fderiv ℂ G) 0 (Fin.init v)
      rw [eval.iteratedFDeriv_comp_left hG.fderiv.contDiffAt le_rfl]
      rfl
    have hSum := (hEq.iteratedFDeriv (𝕜 := ℂ) m).eq_of_nhds
    rw [hSum, ← hApply H hAnal] at hIH
    simpa only [hApply _ (hf _ 0 (mem_ball_self hR)), d, H] using hIH

/-- The scalar of a prepared logarithmic order on the actual window with an ordered list
of source amplitudes. -/
@[expose] noncomputable def packet9MarkedScalarLogOrder (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin m → PilotEntry w → ℂ) (j n : ℕ) (t : Fin m → ℂ) : ℂ :=
  let c := packet7InitialRadius w.D
  let P := packet7C3Parameters w.D
  let z := zAt w g j
  let V := packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j
  let X := substitute (gmt20NativeShellInput P c w.L z (logNormalized V))
  scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z) X n)

/-- At positive source arity, the actual shell's mixed derivative is the signed sum of the
logarithmic-order derivatives under a normal value envelope. The scalar vacuum subtraction
contributes only a constant in the source amplitudes. -/
theorem packet9MarkedScalarLog_mixedDerivative_hasSum_of_ballEnvelope
    (w : Window) (g : ℝ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin m → PilotEntry w → ℂ) (j : ℕ) (hj : j < jointStop w)
    (R : ℝ) (hR : 0 < R) (B : ℕ → ℝ) (hB : Summable B)
    (hv : ∀ᶠ t : Fin m → ℂ in 𝓝 0,
      scalarPart (packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j) ≠ 0)
    (han : ∀ n, AnalyticOnNhd ℂ (packet9MarkedScalarLogOrder w g J a j n) (ball 0 R))
    (hval : ∀ n t, t ∈ ball 0 R → ‖packet9MarkedScalarLogOrder w g J a j n t‖ ≤ B n) :
    HasSum (fun n => gmt20MixedDerivative (packet9MarkedScalarLogOrder w g J a j n))
      (gmt20MixedDerivative (fun t =>
        packet9PilotAmplitudeShell w g J j (fun i e => t i * a i e))) := by
  let H (t : Fin m → ℂ) := ∑' n, packet9MarkedScalarLogOrder w g J a j n t
  let amp (t : Fin m → ℂ) (i : Fin m) (e : PilotEntry w) := t i * a i e
  have hA : AnalyticAt ℂ H 0 := Packet3.analyticAt_tsum_of_ball_envelope hR hB han hval
  have hMass : ∀ᶠ t : Fin m → ℂ in 𝓝 0,
      scalarPart (packet9PilotAmplitudeHistory w g J (amp t) j) ≠ 0 ∧
      Summable (fun n => ‖packet9MarkedScalarLogOrder w g J a j n t‖) := by
    filter_upwards [hv, ball_mem_nhds (0 : Fin m → ℂ) hR] with t ht htR
    exact ⟨ht, hB.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hval n t htR)⟩
  have hzero : amp 0 = 0 := by ext i e; exact zero_mul _
  have hEq : (fun t => packet9PilotAmplitudeShell w g J j (amp t)) =ᶠ[𝓝 0]
      H - (fun _ => H 0) :=
    packet8_finiteWindowAmplitudeShell_eventuallyEq_of_vacuumLog w g J amp hzero j hj
      hMass hA.continuousAt
  have hc : iteratedFDeriv ℂ m (fun _ : Fin m → ℂ => H 0) 0 = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [iteratedFDeriv_succ_const, Pi.zero_apply]
  have hcongr := (hEq.iteratedFDeriv (𝕜 := ℂ) m).eq_of_nhds
  rw [iteratedFDeriv_sub_apply hA.contDiffAt contDiffAt_const, hc, sub_zero] at hcongr
  simpa only [gmt20MixedDerivative, hcongr, H, amp] using
    iteratedFDeriv_apply_hasSum_of_ballEnvelope hR hB han hval (fun i => Pi.single i 1)

section

attribute [local instance] Packet7R1.resumFinite Packet7R1.resumNormed Packet7R1.resumAlgebra

/-- Every scalar logarithmic order at arbitrary source arity is analytic on one disc
at a regular finite window. The disc is taken on the prepared amplitude history before
choosing the logarithmic order. -/
theorem packet9MarkedScalarLogOrder_analyticDisc_of_regular
    (w : Window) (g : ℝ) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin m → PilotEntry w → ℂ) (j : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    ∃ R > 0,
      (∀ t ∈ ball (0 : Fin m → ℂ) R,
        scalarPart (packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j) ≠ 0) ∧
      ∀ n, AnalyticOnNhd ℂ (packet9MarkedScalarLogOrder w g J a j n) (ball 0 R) := by
  classical
  let c := packet7InitialRadius w.D
  let : IsTopologicalAddGroup (Alg (irDim c w.L)) := SeminormedAddCommGroup.toIsTopologicalAddGroup
  let : IsBoundedSMul ℂ (Alg (irDim c w.L)) :=
    IsBoundedSMul.of_norm_smul_le (Packet7R1.resumAlgebra (irDim c w.L)).norm_smul_le
  let : ContinuousSMul ℂ (Alg (irDim c w.L)) := IsBoundedSMul.continuousSMul
  let P := packet7C3Parameters w.D
  let z := zAt w g j
  let X (A : Fin m → PilotEntry w → ℂ) := substitute (gmt20NativeShellInput P c w.L z
    (logNormalized (packet9PilotAmplitudeHistory w g J A j)))
  let b := basis (irDim c w.L)
  let : FiniteDimensional ℂ (Alg (irDim c w.L)) := Module.Finite.of_basis b
  let A : (Fin m → ℂ) →L[ℂ] (Fin m → PilotEntry w → ℂ) :=
    ({ toFun := fun t i e => t i * a i e
       map_add' := by intro x y; ext i e; exact add_mul _ _ _
       map_smul' := by intro k x; ext i e; exact mul_assoc _ _ _ } :
      (Fin m → ℂ) →ₗ[ℂ] (Fin m → PilotEntry w → ℂ)).toContinuousLinearMap
  have hV := packet9PilotAmplitudeHistory_algCoordsAnalytic w g J hreg j hj.le
  have hv := packet9PilotAmplitudeVacuum_ne_zero w g J hreg j hj.le
  have hZero : A 0 = 0 := map_zero A
  have hcVac : AnalyticAt ℂ (fun Y => scalarPart (packet9PilotAmplitudeHistory w g J Y j)) (A 0) :=
    hZero.symm ▸ hV ∅
  have hv0 : scalarPart (packet9PilotAmplitudeHistory w g J (A 0) j) ≠ 0 := by
    rw [hZero]
    exact hv
  have hVac : ∀ᶠ t : Fin m → ℂ in 𝓝 0,
      scalarPart (packet9PilotAmplitudeHistory w g J (A t) j) ≠ 0 :=
    (hcVac.comp (A.analyticAt 0)).continuousAt.eventually_ne hv0
  have hPrep := packet9PilotAmplitudeShellInput_algCoordsAnalytic w g J j hV hv
  have hX : Packet9FiniteWindowAlgCoordsAnalytic X 0 :=
    packet9PilotCoordsLinearMap substitute.toLinearMap hPrep
  have hAt (u : Finset (Fin (4 * irDim c w.L))) :
      AnalyticAt ℂ (fun t => b.coord u (X (A t))) 0 := by
    have hcenter : AnalyticAt ℂ (fun Y => b.coord u (X Y)) (A 0) := hZero.symm ▸ hX u
    exact hcenter.comp (A.analyticAt 0)
  have he : ∀ᶠ t : Fin m → ℂ in 𝓝 0, ∀ u : Finset (Fin (4 * irDim c w.L)),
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

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
