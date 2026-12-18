-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferJet
public import TiltedIsing.Impl.RG.FiniteWindowTelescopeAlgebra
import TiltedIsing.Impl.RG.SelectedFiniteWindowAmplitudeSuccessor
import all TiltedIsing.Impl.RG.FiniteWindowTwoVertexHistoryParity
import all TiltedIsing.Impl.Reference.SelectedCenteredConnected
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import all TiltedIsing.Impl.RG.UVProjectedOrderSupport
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries

/-! # Coordinate support of the actual prepared history -/

public section

open Filter
open scoped Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem iteratedFDeriv_zeroCoordinate {m n : ℕ} (σ : Fin n → Fin m) :
    iteratedFDeriv ℂ n (fun _ : Fin m → ℂ => (0 : ℂ)) 0
      (fun l => Pi.single (σ l) 1) = 0 := by
  cases n with
  | zero => rw [iteratedFDeriv_zero_apply]
  | succ n => simp [iteratedFDeriv_succ_const]

/-- The empty coordinate of every receiving-masked amplitude jet is zero
on a regular shell. This includes the unmarked prepared input and all
ordered marked derivatives. -/
theorem finiteWindow_preparedCoordinateJet_empty
    (w : Window) (g : ℝ) {m n : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (A : Fin m → PilotEntry w → ℂ) (σ : Fin n → Fin m) (j : ℕ) (hj : j ≤ jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L j
    let F (t : Fin m → ℂ) := (basis _).coord ∅
      (Q (gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
        (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e => t i * A i e) j))))
    iteratedFDeriv ℂ n F 0 (fun l => Pi.single (σ l) 1) = 0 := by
  intro c Q F
  let α (t : Fin m → ℂ) (i : Fin m) (e : PilotEntry w) := t i * A i e
  let V (t : Fin m → ℂ) := packet9PilotAmplitudeHistory w g J (α t) j
  have hα : AnalyticAt ℂ α 0 := AnalyticAt.pi fun i => AnalyticAt.pi fun e =>
    ((ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℂ] ℂ).analyticAt _).mul analyticAt_const
  have hα0 : α 0 = 0 := by
    ext i e
    simp [α]
  have hv : AnalyticAt ℂ (fun t => scalarPart (V t)) 0 := by
    have h := packet9PilotAmplitudeHistory_algCoordsAnalytic w g J hreg j hj ∅
    rw [← hα0] at h
    exact h.comp hα
  have hv0 : scalarPart (V 0) ≠ 0 := by
    dsimp only [V]
    rw [hα0]
    exact packet9PilotAmplitudeVacuum_ne_zero w g J hreg j hj
  have hvn : ∀ᶠ t in 𝓝 (0 : Fin m → ℂ), scalarPart (V t) ≠ 0 :=
    hv.continuousAt.eventually_ne hv0
  have hF : F =ᶠ[𝓝 0] (fun _ => 0) := hvn.mono fun t ht => by
    change scalarPart (Q (gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
      (logNormalized (V t)))) = 0
    rw [nativeReceivingLowModeProjection_scalarPart]
    exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero _ _ _ _
      (logNormalized (V t)) (scalarPart_logNormalized ht)
  rw [(hF.iteratedFDeriv (𝕜 := ℂ) n).eq_of_nhds]
  exact iteratedFDeriv_zeroCoordinate σ

/-- Odd field degree vanishes for the actual prepared amplitude jets at
every depth. The receiving mask is diagonal in the same basis. -/
theorem finiteWindow_preparedCoordinateJet_odd
    (w : Window) (g : ℝ) {m n : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (A : Fin m → PilotEntry w → ℂ) (σ : Fin n → Fin m) (j : ℕ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : Odd u.card) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L j
    let F (t : Fin m → ℂ) := (basis _).coord u
      (Q (gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
        (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e => t i * A i e) j))))
    iteratedFDeriv ℂ n F 0 (fun l => Pi.single (σ l) 1) = 0 := by
  intro c Q F
  have hF : F = (fun _ => 0) := by
    funext t
    let V := packet9PilotAmplitudeHistory w g J (fun i e => t i * A i e) j
    let X := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j) (logNormalized V)
    have hX : Packet9ReferenceEven X := packet9ReferenceShellInput_even w.D w.L (zAt w g j)
      (packet9HistoryLogNormalized_even (packet8_finiteWindowAmplitudeHistory_even w g J
        (fun i e => t i * A i e) j))
    have hU : (basis _).coord u X = 0 := coord_eq_zero_of_parity_of_odd hu hX
    change (basis _).repr (torus _ X) u = 0
    rw [repr_torus]
    change _ * (basis _).coord u X = 0
    rw [hU, mul_zero]
  rw [hF]
  exact iteratedFDeriv_zeroCoordinate σ

/-- A fluctuation-block label gives a zero coordinate of the actual
receiving-masked jet, including at the initial UV window. -/
theorem finiteWindow_preparedCoordinateJet_eq_zero_of_not_all_phi
    (w : Window) (g : ℝ) {m n : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (A : Fin m → PilotEntry w → ℂ) (σ : Fin n → Fin m) (j : ℕ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L)))
    (hu : ¬ ∀ l ∈ u, InPhiBlock l) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L j
    let F (t : Fin m → ℂ) := (basis _).coord u
      (Q (gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
        (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e => t i * A i e) j))))
    iteratedFDeriv ℂ n F 0 (fun l => Pi.single (σ l) 1) = 0 := by
  intro c Q F
  have hF : F = (fun _ => 0) := by
    funext t
    let V := packet9PilotAmplitudeHistory w g J (fun i e => t i * A i e) j
    let X := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j) (logNormalized V)
    have hV : phiProjection _ V = V := by
      cases j with
      | zero =>
          simp only [V, packet9PilotAmplitudeHistory, packet9PilotUVModeWeight]
          exact Weak51.phiProjection_restrictModes _ _ _ _
      | succ j =>
          simp only [V, packet9PilotAmplitudeHistory, step, integrate]
          exact phiProjection_partialWick _ _
    have hLog : phiProjection _ (logNormalized V) = logNormalized V := by
      rw [phiProjection_log, hV]
    have hU : (basis _).coord u X = 0 :=
      coord_eq_zero_of_phiProjection_fixed _ (phiProjection_shellInput _ _ _ _ _ hLog) u hu
    change (basis _).repr (torus _ X) u = 0
    rw [repr_torus]
    change _ * (basis _).coord u X = 0
    rw [hU, mul_zero]
  rw [hF]
  exact iteratedFDeriv_zeroCoordinate σ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
