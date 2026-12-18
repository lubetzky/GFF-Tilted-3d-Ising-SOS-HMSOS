-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarksOfCenter

import Mathlib.Tactic

/-! # Reduction of the two-slot history output to one integrated step

At every retained scale the next history value is exactly the Gaussian integration of the shell
input; at the joint stop the same equality is the terminal integration. This is the final
history-specific reduction in `history_marks` (§5.7.1 [`sec:sharp-source-flow`]; chain-rule ). -/

@[expose] public section

open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The sourced history output used by the two-slot jets is the integral of its current input.
For `j < jointStop` this is the recursive shell step; at `j = jointStop` it is the terminal
Gaussian integral. -/
theorem packet9HistoryOutput_eq_integrate (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (r : Fin 2 → PilotEntry w) (j : ℕ) (hj : j ≤ jointStop w) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let H := jointStop w
    let z := zAt w g j
    let A := entryHistory w g J r
    let U := fun t => if j < H then gmt20NativeShellInput P c w.L z
        (logNormalized (A t j)) else logNormalized (A t j)
    let C := if j < H then P.shellCovariance c w.L j z else low w H
    let Y := fun t => if j < H then A t (j + 1) else integrate C (U t)
    Y = fun t => integrate C (U t) := by
  dsimp only
  funext t
  by_cases hlt : j < jointStop w
  · simp [entryHistory, step, integrate, hlt, packet7C3Parameters,
      packet7InitialRadius, zAt]
  · have heq : j = jointStop w := by omega
    subst j
    simp

/-- The `history_marks` reduction: once the integrated center-curve calculation is known, the
actual finite history satisfies the same coordinate-jet formula because its output is exactly that
integration. The unconditional center-curve calculation is supplied by
`packet9FiniteWindowJets_of_center`; this adapter adds no source premise. -/
theorem packet9HistoryMarks_of_integratedJets (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (r : Fin 2 → PilotEntry w) (j : ℕ) (hj : j ≤ jointStop w)
    (hIntegrated :
      let P := packet7C3Parameters w.D
      let c := packet7InitialRadius w.D
      let H := jointStop w
      let z := zAt w g j
      let A := entryHistory w g J r
      let U := fun t => if j < H then gmt20NativeShellInput P c w.L z
          (logNormalized (A t j)) else logNormalized (A t j)
      let C := if j < H then P.shellCovariance c w.L j z else low w H
      packet9FiniteWindowJets C U (fun t => integrate C (U t))) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let H := jointStop w
    let z := zAt w g j
    let A := entryHistory w g J r
    let U := fun t => if j < H then gmt20NativeShellInput P c w.L z
        (logNormalized (A t j)) else logNormalized (A t j)
    let C := if j < H then P.shellCovariance c w.L j z else low w H
    let Y := fun t => if j < H then A t (j + 1) else integrate C (U t)
    packet9FiniteWindowJets C U Y := by
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let H := jointStop w
  let z := zAt w g j
  let A := entryHistory w g J r
  let U := fun t => if j < H then gmt20NativeShellInput P c w.L z
      (logNormalized (A t j)) else logNormalized (A t j)
  let C := if j < H then P.shellCovariance c w.L j z else low w H
  let Y := fun t => if j < H then A t (j + 1) else integrate C (U t)
  have hY : Y = fun t => integrate C (U t) :=
    packet9HistoryOutput_eq_integrate w g J r j hj
  change packet9FiniteWindowJets C U Y
  rw [hY]
  simpa [P, c, H, z, A, U, C] using hIntegrated

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow

end
