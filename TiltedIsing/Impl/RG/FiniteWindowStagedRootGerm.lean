-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSourceBlocks
public import TiltedIsing.Impl.RG.FiniteWindowStagedHigherFactoring
import all TiltedIsing.Impl.RG.FiniteWindowSourceBlocks
import TiltedIsing.Impl.RG.FiniteWindowStagedBaseCumulant
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Projected directions and the connected scalar root -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock TiltedIsing.Impl.Grassmann

/-- Derivatives of the scalar root on tame inputs use the same positive
low-mode projection as the staged seminorm, including at the joint stop. -/
theorem packet9PreparedShellRoot_iteratedFDeriv_project_of_vacuum
    (w : Window) (g : ℝ) (j : ℕ) (X : PreparedCoords w)
    (hv : scalarPart (integrate (packet9PreparedShellCovariance w g j)
      (packet9ShellOfCoordinates X)) ≠ 0)
    {n : ℕ} (y : Fin n → PreparedCoords w) (hy : ∀ i, y i ∈ PreparedTame w) :
    iteratedFDeriv ℂ n (packet9PreparedShellRoot w g j X) X y =
      iteratedFDeriv ℂ n (packet9PreparedShellRoot w g j X) X
        (fun i => stagedLowModeProjection w (y i)) :=
  staged_iteratedFDeriv_factors_of_add_eq w
    (preparedRoot_analytic w g j X hv).contDiffAt
    (fun v hv => staged_root_factors w g j X X v hv) y hy

/-- Along a scalar-free direction, the prepared root is the centered
connected scalar sum as a germ. The covariance is that of the actual
prepared root, so the statement also applies at the terminal stage. -/
theorem packet9PreparedShellRoot_eventuallyEq_of_connectedSeries
    (w : Window) (g : ℝ) (j : ℕ) (X Y : PreparedCoords w)
    (hX : X ∅ = 0) (hY : Y ∅ = 0) :
    let C := packet9PreparedShellCovariance w g j
    let A (z : ℂ) := substitute (packet9ShellOfCoordinates (X + z • Y))
    let Q (z : ℂ) := ∑' n, scalarPart (stepLogCoefficient C (A z) n)
    (hSeries : (∀ᶠ z in 𝓝 (0 : ℂ),
      ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)),
        Summable (fun n => ‖(basis _).coord U (stepLogCoefficient C (A z) n)‖)) ∧
      ContinuousAt Q 0) →
    (fun z => packet9PreparedShellRoot w g j X (X + z • Y)) =ᶠ[𝓝 0]
      fun z => Q z - Q 0 := by
  intro C A Q hSeries
  have hscalar (z : ℂ) : scalarPart (packet9ShellOfCoordinates (X + z • Y)) = 0 := by
    change (basis _).coord ∅ (packet9ShellOfCoordinates (X + z • Y)) = 0
    rw [stagedShell_coord w]
    change X ∅ + z * Y ∅ = 0
    rw [hX, hY, mul_zero, add_zero]
  have hExp (z : ℂ) (hz : ∀ U, Summable (fun n =>
      ‖(basis _).coord U (stepLogCoefficient C (A z) n)‖)) :
      scalarPart (integrate C (packet9ShellOfCoordinates (X + z • Y))) = Complex.exp (Q z) := by
    have hAz : scalarPart (A z) = 0 :=
      (scalarPart_substitute (packet9ShellOfCoordinates (X + z • Y))).trans (hscalar z)
    have hLog := (partialWick_expTrunc_of_summable C hAz hz).1
    change _ = Complex.exp (scalarPart (stepLogSum C (A z))) at hLog
    have hQ : scalarPart (stepLogSum C (A z)) = Q z := coord_stepLogSum C (A z) ∅
    exact hLog.trans (congrArg Complex.exp hQ)
  have hBase : scalarPart (integrate C (packet9ShellOfCoordinates X)) = Complex.exp (Q 0) := by
    simpa only [zero_smul, add_zero] using hExp 0 (mem_of_mem_nhds hSeries.1)
  have hIm : ContinuousAt (fun z => (Q z - Q 0).im) 0 :=
    Complex.continuous_im.continuousAt.comp (hSeries.2.sub continuousAt_const)
  have hNear : ∀ᶠ z in 𝓝 0, (Q z - Q 0).im ∈ Set.Ioo (-Real.pi) Real.pi :=
    hIm.eventually (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
  filter_upwards [hSeries.1, hNear] with z hz hImz
  show Complex.log (scalarPart (integrate C (packet9ShellOfCoordinates (X + z • Y))) /
      scalarPart (integrate C (packet9ShellOfCoordinates X))) -
      (if j < jointStop w then scalarPart (packet9ShellOfCoordinates (X + z • Y)) else 0) = _
  rw [hExp z hz, hBase, ← Complex.exp_sub, Complex.log_exp hImz.1 hImz.2.le, hscalar]
  simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
