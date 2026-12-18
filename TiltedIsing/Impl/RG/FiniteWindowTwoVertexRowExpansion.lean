-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoVertexJets
import Mathlib.Tactic

/-! # Finite labelled two-vertex rows before spatial closure

This module composes the finite mode-amplitude sum with the same-history jet identity.
It retains both ordered entries, including repeats, and records the one-block and bilinear
terms at each row. It is not the spatial BBF comparison of the two runs (§5.7.1 [`sec:sharp-source-flow`]). -/

@[expose] public section

open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The integrated contribution of one ordered pair of actual retained mode entries. The source
history's mixed jet includes both first derivatives and the complete mixed derivative; no field
degree or repeated-entry multiplicity is removed (§5.7.1 [`sec:sharp-source-flow`]). -/
def packet9TwoVertexIntegratedRowContribution (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (r : Fin 2 → PilotEntry w)
    (j : ℕ) : ℂ :=
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let H := jointStop w
  let z := zAt w g j
  let A := entryHistory w g J r
  let U := fun t => if j < H then gmt20NativeShellInput P c w.L z
      (logNormalized (A t j)) else logNormalized (A t j)
  let C := if j < H then P.shellCovariance c w.L j z else low w H
  let b := basis (irDim c w.L)
  let u := fun s t => b.coord s (U t)
  let D := fun i : Fin 2 =>
    ∑ s, (fderiv ℂ (u s) 0 (Pi.single i 1)) • b s
  let M := ∑ s, gmt20MixedDerivative (u s) • b s
  scalarPart (packet7C3IntegrateMarks C (U 0) (D 0, D 1, M)).mixedLog -
    (if j < H then scalarPart M else 0)

/-- The actual two-entry shell derivative is the sum of the same-history integrated rows, provided
the exact coordinate-jet identity is supplied for each ordered pair. The sole jet input is the
statement `Packet9SameHistoryTwoVertexJetFormula_of_scalarRegularity`; the regularity guard is the
one already required by the finite mode-sum readout. -/
theorem packet9TwoVertexAmplitudeShell_rows_of_sameHistoryJets (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ)
    (hj : j ≤ jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hjet : ∀ r : Fin 2 → PilotEntry w,
      Packet9SameHistoryTwoVertexJetFormula_of_scalarRegularity w g J r j hj) :
    gmt20MixedDerivative (fun t : Fin 2 → ℂ =>
      packet9PilotAmplitudeShell w g J j (fun i _ => t i)) =
      ∑ r : Fin 2 → PilotEntry w, packet9TwoVertexIntegratedRowContribution w g J r j := by
  rw [packet9TwoVertexAmplitudeShell_modeSum_of_regular w g J j hreg]
  apply Finset.sum_congr rfl
  intro r _
  have hrow := hjet r hreg
  rcases hrow with ⟨_, hidentity⟩
  simpa [packet9TwoVertexIntegratedRowContribution,
    Packet9SameHistoryTwoVertexJetFormula_of_scalarRegularity] using hidentity

/-- At one ordered two-entry row, rewrites the integrated mixed log as the normalized
one-block expectation plus the full bilinear expectation minus the product of the two normalized
first expectations. The shell subtraction is kept explicitly. -/
theorem packet9TwoVertexIntegratedRowContribution_eq_p193 (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (r : Fin 2 → PilotEntry w) (j : ℕ) (hj : j ≤ jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let H := jointStop w
    let z := zAt w g j
    let A := entryHistory w g J r
    let U := fun t => if j < H then gmt20NativeShellInput P c w.L z
        (logNormalized (A t j)) else logNormalized (A t j)
    let C := if j < H then P.shellCovariance c w.L j z else low w H
    let b := basis (irDim c w.L)
    let u := fun s t => b.coord s (U t)
    let D := fun i : Fin 2 =>
      ∑ s, (fderiv ℂ (u s) 0 (Pi.single i 1)) • b s
    let M := ∑ s, gmt20MixedDerivative (u s) • b s
    packet9TwoVertexIntegratedRowContribution w g J r j =
      scalarPart (partialWick C
        (expTrunc (substitute (U 0)) * substitute M)) /
          scalarPart (partialWick C (expTrunc (substitute (U 0)))) +
        scalarPart (partialWick C
          (expTrunc (substitute (U 0)) * (substitute (D 0) * substitute (D 1)))) /
          scalarPart (partialWick C (expTrunc (substitute (U 0)))) -
        (scalarPart (partialWick C
          (expTrunc (substitute (U 0)) * substitute (D 0))) /
            scalarPart (partialWick C (expTrunc (substitute (U 0))))) *
          (scalarPart (partialWick C
            (expTrunc (substitute (U 0)) * substitute (D 1))) /
              scalarPart (partialWick C (expTrunc (substitute (U 0))))) -
        (if j < H then scalarPart M else 0) := by
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let H := jointStop w
  let z := zAt w g j
  let A := entryHistory w g J r
  let U := fun t => if j < H then gmt20NativeShellInput P c w.L z
      (logNormalized (A t j)) else logNormalized (A t j)
  let C := if j < H then P.shellCovariance c w.L j z else low w H
  let b := basis (irDim c w.L)
  let u := fun s t => b.coord s (U t)
  let D := fun i : Fin 2 =>
    ∑ s, (fderiv ℂ (u s) 0 (Pi.single i 1)) • b s
  let M := ∑ s, gmt20MixedDerivative (u s) • b s
  have hZ : scalarPart (partialWick C (expTrunc (substitute (U 0)))) ≠ 0 := by
    simpa [P, c, H, z, A, U, C, b, u, D, M, packet7C3IntegrateMarks] using
      packet9TwoVertexIntegratedMarks_ordinary_ne_zero_of_regular w g J r j
        hj hreg
  have hP193 := packet9TwoVertexIntegratedMarks_p193_oneBlock_and_bilinear
    C (U 0) (D 0) (D 1) M hZ
  dsimp only [packet9TwoVertexIntegratedRowContribution]
  simpa [P, c, H, z, A, U, C, b, u, D, M] using congrArg
    (fun x : ℂ => x - (if j < jointStop w then scalarPart M else 0)) hP193

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
