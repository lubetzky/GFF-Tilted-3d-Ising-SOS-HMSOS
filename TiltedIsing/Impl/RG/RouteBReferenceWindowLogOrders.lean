-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowShellReadout
public import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import TiltedIsing.Impl.RG.SelectedFiniteWindowAmplitudeSuccessor
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSeriesSum

/-! # Signed logarithmic orders of the finite reference shell -/

public section

open Filter
open scoped ENNReal SchwartzMap Topology
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.Reference.TwoBlock

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- One logarithmic order of the sourced finite-window shell, at the ratio selected by
the same zero-source history. -/
@[expose] noncomputable def routeBWindowShellLogOrder (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) (j n : ℕ) (t : Fin m → ℂ) : ℂ :=
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let z := zAt w g j
  scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z)
    (substitute (gmt20NativeShellInput P c w.L z (logNormalized (W w g F j t)))) n)

/-- Normal Taylor summation identifies the signed logarithmic orders at every positive
source arity with the finite-window mixed derivative before the joint stop. -/
theorem packet9RouteB_windowShell_hasSum_logOrders_of_taylorMass
    (w : Window) (g : ℝ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (hj : j < jointStop w)
    {R : ℝ} (hR : 0 < R) (p : ℕ → FormalMultilinearSeries ℂ (Fin m → ℂ) ℂ) :
    let F := packet9BareProfileFourier J (packet9InitialDensity w.D g)
    let f := routeBWindowShellLogOrder w g F j
    (∀ᶠ t in 𝓝 0, scalarPart (W w g F j t) ≠ 0) →
    (∀ n, HasFPowerSeriesOnBall (f n) (p n) 0 (ENNReal.ofReal R)) →
    Summable (fun q : ℕ × ℕ => ‖p q.1 q.2‖ * R ^ q.2) →
    Summable (fun n => ‖gmt20MixedDerivative (f n)‖) ∧
      HasSum (fun n => gmt20MixedDerivative (f n))
        (gmt20MixedDerivative (shell w g F j)) := by
  intro F f hVac hOrder hMass
  obtain ⟨_, hAbs, hSeries⟩ :=
    TiltedIsing.Impl.Transfer.hmsosSampledShell_tsum_hasPowerSeriesOnBall f hR p hOrder hMass
  let H (t : Fin m → ℂ) := ∑' n, f n t
  let amp (t : Fin m → ℂ) (i : Fin m) (_ : PilotEntry w) := t i
  have hAmp : amp 0 = 0 := rfl
  have hHistory (k : ℕ) (t : Fin m → ℂ) :
      packet9PilotAmplitudeHistory w g J (amp t) k = W w g F k t :=
    packet9PilotAmplitudeHistory_allModes_eq_W w g J k t
  have hLocal : ∀ᶠ t in 𝓝 0, scalarPart (W w g F j t) ≠ 0 ∧
      Summable (fun n => ‖f n t‖) := by
    filter_upwards [hVac, Metric.ball_mem_nhds (0 : Fin m → ℂ) hR] with t ht hball
    exact ⟨ht, hAbs t hball⟩
  have hGerm := packet8_finiteWindowAmplitudeShell_eventuallyEq_of_vacuumLog
    w g J amp hAmp j hj
  have hShell (t : Fin m → ℂ) :
      packet9PilotAmplitudeShell w g J j (amp t) = shell w g F j t := by
    simpa only [F, amp, ite_eq_left hj] using
      packet9PilotAmplitudeShell_allModes_eq_piecewise w g J j t
  simp only [hHistory, hShell] at hGerm
  have hCenter : shell w g F j =ᶠ[𝓝 0] fun t => H t - H 0 :=
    hGerm hLocal hSeries.analyticAt.continuousAt
  have hDeriv : gmt20MixedDerivative (shell w g F j) = gmt20MixedDerivative H := by
    have h := (hCenter.iteratedFDeriv (𝕜 := ℂ) m).eq_of_nhds
    change iteratedFDeriv ℂ m (shell w g F j) 0 =
      iteratedFDeriv ℂ m (H - fun _ => H 0) 0 at h
    have hc : iteratedFDeriv ℂ m (fun _ : Fin m → ℂ => H 0) 0 = 0 := by
      suffices ∀ n > 0, iteratedFDeriv ℂ n (fun _ : Fin m → ℂ => H 0) 0 = 0 from this m hm
      intro n hn
      cases n with
      | zero => exact (Nat.lt_irrefl 0 hn).elim
      | succ n => rw [iteratedFDeriv_succ_const, Pi.zero_apply]
    rw [iteratedFDeriv_sub_apply hSeries.analyticAt.contDiffAt contDiffAt_const, hc, sub_zero] at h
    exact DFunLike.congr_fun h _
  obtain ⟨hNorm, hSum⟩ :=
    TiltedIsing.Impl.Transfer.hmsosSampledShell_iteratedFDeriv_tsum_of_taylorMass
      f hR p hOrder hMass (fun i => Pi.single i (1 : ℂ))
  refine ⟨hNorm, ?_⟩
  rw [hDeriv, show gmt20MixedDerivative H = ∑' n, gmt20MixedDerivative (f n) from hSum]
  exact hNorm.of_norm.hasSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
