-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowModeSum
public import TiltedIsing.Impl.RG.FiniteWindowJointAnalytic
import Mathlib.Tactic

/-! # Mode labels through the finite-window shell history

The finite UV mode-amplitude expansion can be propagated through the actual shell recursion
before the two fermion legs are closed. This module records the entrywise history and the exact
mixed-derivative mode sum at each shell. The analyticity hypothesis is isolated at the amplitude
history. Identifying the sum over all amplitudes with `W`, proving the uniform vacuum domain, and
matching the rows with the marked two-vertex tree expansion remain separate obligations (§5.7.1 [`sec:sharp-source-flow`]; the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]).
-/

@[expose] public section

open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT20Parameters
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

variable (w : Window) (g : ℝ) {m : ℕ}
  (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))

/-- The amplitude-labelled continuation of the actual finite `(2,1)` mode terms through the 
absorbed shells, with one independent amplitude for each labelled mode and source slot. -/
@[expose] def packet9PilotAmplitudeHistory (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (A : Fin m → PilotEntry w → ℂ) :
    ℕ → Alg (irDim (packet7InitialRadius w.D) w.L)
  | 0 => packet9PilotUVModeWeight w g J (fun e => e) A
  | j + 1 => step w w.L j (zAt w g j)
      (logNormalized (packet9PilotAmplitudeHistory w g J A j))

/-- The scalar shell readout of the amplitude-labelled history, including its terminal
integration at the joint stop. -/
@[expose] def packet9PilotAmplitudeShell (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ)
    (A : Fin m → PilotEntry w → ℂ) : ℂ :=
  let H := jointStop w
  if j < H then
    Complex.log (scalarPart (packet9PilotAmplitudeHistory w g J A (j + 1)) /
      scalarPart (packet9PilotAmplitudeHistory w g J 0 (j + 1))) -
      scalarPart (gmt20NativeShellInput (packet7C3Parameters w.D)
        (packet7InitialRadius w.D) w.L (zAt w g j)
        (logNormalized (packet9PilotAmplitudeHistory w g J A j)))
  else if j = H then
    Complex.log
      ((scalarPart (integrate (low w H)
          (logNormalized (packet9PilotAmplitudeHistory w g J A H)))) /
        (scalarPart (integrate (low w H)
          (logNormalized (packet9PilotAmplitudeHistory w g J 0 H)))))
  else 0

/-- Selecting one actual mode in each source slot commutes with every subsequent shell step.
At the UV step this is the calibrated one-hot identity; the induction is the common deterministic
absorbed-shell recursion. -/
theorem packet9PilotAmplitudeHistory_onehot_eq_entryHistory
    (r : Fin m → PilotEntry w) (t : Fin m → ℂ) (j : ℕ) :
    packet9PilotAmplitudeHistory w g J
        (fun i e => if e = r i then t i else 0) j = entryHistory w g J r t j := by
  induction j with
  | zero =>
      exact packet9PilotUVModeWeight_onehot_eq_entryHistory_zero w g J r t
  | succ j ih =>
      simp [packet9PilotAmplitudeHistory, entryHistory, ih]

/-- The one-hot amplitude shell is exactly the row shell used by the finite-window readout. -/
theorem packet9PilotAmplitudeShell_onehot_eq_entryShell
    (r : Fin m → PilotEntry w) (t : Fin m → ℂ) (j : ℕ) :
    packet9PilotAmplitudeShell w g J j
        (fun i e => if e = r i then t i else 0) = entryShell w g J r j t := by
  classical
  unfold packet9PilotAmplitudeShell entryShell
  have hzero (k : ℕ) :
      packet9PilotAmplitudeHistory w g J (0 : Fin m → PilotEntry w → ℂ) k =
        entryHistory w g J r (0 : Fin m → ℂ) k := by
    have h := packet9PilotAmplitudeHistory_onehot_eq_entryHistory w g J r
      (fun _ => 0) k
    have hz : (fun i e => if e = r i then (0 : ℂ) else 0) =
        (0 : Fin m → PilotEntry w → ℂ) := by
      funext i e
      simp
    rw [hz] at h
    exact h
  simp_rw [packet9PilotAmplitudeHistory_onehot_eq_entryHistory w g J r t, hzero]
  by_cases hj : j < jointStop w
  · simp [hj, logRatio]
  · by_cases hje : j = jointStop w
    · simp [hj, hje, logRatio]
    · simp [hj, hje]

/-- The mixed derivative of an analytic amplitude-history shell is the finite sum of its labelled
one-mode rows. This is the shell-level mode sum before any tree or fermion-leg closure. -/
theorem packet9PilotAmplitudeShell_mixedDerivative_eq_entryShell_sum
    (j : ℕ)
    (hA : AnalyticAt ℂ (packet9PilotAmplitudeShell w g J j) 0) :
    gmt20MixedDerivative (fun t : Fin m → ℂ =>
      packet9PilotAmplitudeShell w g J j (fun i _ => t i)) =
    ∑ r : Fin m → PilotEntry w,
      gmt20MixedDerivative (fun t : Fin m → ℂ => entryShell w g J r j t) := by
  have hsum := gmt20MixedDerivative_modeAmplitude_sum
    (packet9PilotAmplitudeShell w g J j) (fun _ _ => (1 : ℂ)) hA
  simpa [packet9PilotAmplitudeShell_onehot_eq_entryShell] using hsum

/-- Once the marked-row identity is supplied, the rowwise readout is exactly the finite
open-leg pilot, with its zero-transfer subtraction and the same ordered mode and chirality labels.
This is the finite-window bridge; the tree-marking proof of `hrows` is a separate input. -/
theorem packet9ComparisonShell_eq_openLeg_of_markedRows
    (J1 : Fin 1 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (j : ℕ) (l : Packet9ScalarGroups 1 (ℤ × ℤ))
    (p : Packet9ScalarGroups 1 ReferenceSamplingPlane)
    (γ : PilotEntry w → ℂ)
    (hrows : ∀ e : PilotEntry w,
      gmt20MixedDerivative (fun t : Fin 1 → ℂ =>
        entryShell w g J1 (fun _ => e) j t) =
        γ e * (packet9ScalarMarkedGroupsMultiplier l p
          (packet9Actual21ModeTransfer w.D w.L e.1 e.2.1) -
          packet9ScalarMarkedGroupsMultiplier l p 0))
    (hread : comparisonShell w g
      (packet9BareProfileFourier J1 (packet9InitialDensity w.D g)) (jointStop w) j =
      ∑ e : PilotEntry w,
        gmt20MixedDerivative (fun t : Fin 1 → ℂ =>
          entryShell w g J1 (fun _ => e) j t)) :
    comparisonShell w g (packet9BareProfileFourier J1 (packet9InitialDensity w.D g))
        (jointStop w) j =
      packet9FourierPilotOpenLegPairing Finset.univ γ
        (fun e => packet9Actual21ModeTransfer w.D w.L e.1 e.2.1)
        (packet9ScalarMarkedGroupsMultiplier l p) := by
  let row : PilotEntry w → ℂ := fun e =>
    gmt20MixedDerivative (fun t : Fin 1 → ℂ => entryShell w g J1 (fun _ => e) j t)
  rw [hread]
  exact eq_pilot_of_signed_rows w l p row γ (by simpa [row] using hrows)

/-- The finite comparison shell inherits the decay once its actual marked rows satisfy
the open-leg identity and the finite density modes have the required weighted Fourier mass. -/
theorem packet9ComparisonShell_norm_le_openLeg_of_markedRows
    (J1 : Fin 1 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (j : ℕ) (l : Packet9ScalarGroups 1 (ℤ × ℤ))
    (p : Packet9ScalarGroups 1 ReferenceSamplingPlane)
    (γ : PilotEntry w → ℂ) (s A mass : ℝ) (hA : 0 ≤ A)
    (hrows : ∀ e : PilotEntry w,
      gmt20MixedDerivative (fun t : Fin 1 → ℂ =>
        entryShell w g J1 (fun _ => e) j t) =
        γ e * (packet9ScalarMarkedGroupsMultiplier l p
          (packet9Actual21ModeTransfer w.D w.L e.1 e.2.1) -
          packet9ScalarMarkedGroupsMultiplier l p 0))
    (hread : comparisonShell w g
      (packet9BareProfileFourier J1 (packet9InitialDensity w.D g)) (jointStop w) j =
      ∑ e : PilotEntry w,
        gmt20MixedDerivative (fun t : Fin 1 → ℂ =>
          entryShell w g J1 (fun _ => e) j t))
    (hK : ∀ e : PilotEntry w, ‖packet9ScalarMarkedGroupsMultiplier l p
      (packet9Actual21ModeTransfer w.D w.L e.1 e.2.1) -
        packet9ScalarMarkedGroupsMultiplier l p 0‖ ≤
      A * (2 : ℝ) ^ (-(j : ℝ) / 128) *
        min 1 (‖packet9Actual21ModeTransfer w.D w.L e.1 e.2.1‖ / s))
    (hmass : ∑ e : PilotEntry w, ‖γ e‖ *
      min 1 (‖packet9Actual21ModeTransfer w.D w.L e.1 e.2.1‖ / s) ≤ mass) :
    ‖comparisonShell w g
      (packet9BareProfileFourier J1 (packet9InitialDensity w.D g)) (jointStop w) j‖ ≤
      A * mass * (2 : ℝ) ^ (-(j : ℝ) / 128) := by
  rw [packet9ComparisonShell_eq_openLeg_of_markedRows w g J1 j l p γ hrows hread]
  exact packet9ScalarMarkedOpenLegPairing_bound_of_weightedFourierMass
    Finset.univ γ (fun e => packet9Actual21ModeTransfer w.D w.L e.1 e.2.1)
    l p j s A mass hA (fun e _ => hK e) (by simpa using hmass)

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
