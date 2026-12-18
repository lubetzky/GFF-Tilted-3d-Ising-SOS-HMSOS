-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAmplitudeSuccessor
public import TiltedIsing.Impl.RG.FiniteWindowJointAnalytic
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAmplitudeSuccessor
import all TiltedIsing.Impl.Reference.ReceivingParity
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # The scalar guard and local analyticity along the prepared prefix -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann
open scoped SchwartzMap

/-- A summable scalar log at the actual prepared input propagates a
nonzero scalar vacuum through the next finite-window amplitude shell. -/
theorem finiteWindowPreparedVacuum_ne_zero_succ_of_vacuumLog
    (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (A : Fin m → PilotEntry w → ℂ) (j : ℕ) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let V := packet9PilotAmplitudeHistory w g J A j
    let U := gmt20NativeShellInput P c w.L z (logNormalized V)
    let C := P.shellCovariance c w.L j z
    scalarPart V ≠ 0 → Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute U) n)‖) →
      scalarPart (packet9PilotAmplitudeHistory w g J A (j+1)) ≠ 0 := by
  intro c P z V U C hv hs
  have hU : scalarPart U = 0 :=
    gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero P c w.L z _
      (scalarPart_logNormalized hv)
  have hEven : parityMap _ (splitAlg (substitute U)) = splitAlg (substitute U) := by
    dsimp only [U]
    unfold gmt20NativeShellInput
    apply parityMap_split_substitute_rescaleEven
    rw [map_sub, show parityMap _ (logNormalized V) = logNormalized V from
      packet9HistoryLogNormalized_even (packet8_finiteWindowAmplitudeHistory_even w g J A j),
      parityMap_localQuadratic]
  change scalarPart (partialWick C (expTrunc (substitute U))) ≠ 0
  rw [window_scalarStep_eq_exp_of_vacuumLog C (substitute U)
    ((scalarPart_substitute U).trans hU) hEven hs]
  exact Complex.exp_ne_zero _

/-- The actual finite amplitude history is analytic at zero through a
given depth once the scalar vacua strictly before that depth are nonzero. -/
theorem packet9PilotAmplitudeHistory_algCoordsAnalytic_of_vacuumPrefix
    (w : Window) (g : ℝ) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (j : ℕ) (hVac : ∀ k < j, scalarPart (packet9PilotAmplitudeHistory w g J 0 k) ≠ 0) :
    Packet9FiniteWindowAlgCoordsAnalytic
      (fun A : Fin m → PilotEntry w → ℂ => packet9PilotAmplitudeHistory w g J A j) 0 := by
  induction j with
  | zero =>
    exact packet9PilotUVModeWeight_algCoordsAnalytic w g J (fun e => e)
  | succ j ih =>
    have hcoords := ih (fun k hk => hVac k (hk.trans (Nat.lt_succ_self j)))
    have hlog := packet9PilotCoordsLogNormalized hcoords (hVac j (Nat.lt_succ_self j))
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let z := zAt w g j
    let K := localQuadratic c w.L (fun _ => 0) (fun χ =>
      (z * Complex.I * P.sqrtDisc, -z * ((χ : ℤ) : ℂ) * P.sqrtDisc))
    have hsub := packet9PilotCoordsAdd hlog
      (packet9PilotCoordsConst (-K) (0 : Fin m → PilotEntry w → ℂ))
    have hinput := packet9PilotCoordsLinearMap (rescaleEven (1 + z)⁻¹) hsub
    have hshellInput : Packet9FiniteWindowAlgCoordsAnalytic
        (fun A : Fin m → PilotEntry w → ℂ =>
          gmt20NativeShellInput P c w.L z (logNormalized (packet9PilotAmplitudeHistory w g J A j))) 0 := by
      simpa [gmt20NativeShellInput, K, P, c, z, map_sub, sub_eq_add_neg] using hinput
    have hsubstitute := packet9PilotCoordsLinearMap substitute.toLinearMap hshellInput
    have hwick := packet9PilotCoordsLinearMap (partialWick (P.shellCovariance c w.L j z))
      (packet9PilotCoordsExpTrunc hsubstitute)
    simpa [packet9PilotAmplitudeHistory, step, integrate, P, c, z] using hwick

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
