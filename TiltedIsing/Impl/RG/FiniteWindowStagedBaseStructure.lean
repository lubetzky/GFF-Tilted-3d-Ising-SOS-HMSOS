-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedUnaryBound
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import Mathlib.Tactic

/-! # The structure of the order-one step at the base point (first step of the base-vertex part)

The prepared step is `Φ_j(a) = Div_j (Ψ_j(a) - κ_j)` where `Ψ_j(a) = log_normalized E_{C_j}
e^{V_a(φ+ξ)}` in coordinates is the undivided Gaussian step (`stagedUndividedStep`), `κ_j` the
coordinates of the local kinetic term (zero at the terminal step) and `Div_j = stagedStepDivision`
(`packet9PreparedStep_eq_division`). Hence the order-one derivative at the base point is
`D¹Φ_j(a₀) y = Div_j (DΨ_j(a₀) y)` (`packet9StepDeriv_eq_division`): the kinetic subtraction is
constant, the field division linear. `Ψ_j` is analytic at the base point as soon as the vacuum
`scalarPart (integrate C_j a₀)` is nonzero (`stagedUndividedStep_analyticAt`). Consequently the
base-vertex part `D¹Φ_j y - Div_j (F_j (P y))` is `Div_j (DΨ_j(a₀) y - F_j (P y))`
(`packet9StepDeriv_sub_free`): the connected remainder `DΨ_j(a₀) y - F_j(P y)` is read at stage `j`
and carried by `201/400` (`stagedSeminorm_fieldDivision_le`). -/

@[expose] public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The coordinates of `rescaleEven` (PROVEN): the degree-`2k` coordinates are multiplied by
`a^k`. -/
theorem coord_rescaleEven {m : ℕ} (a : ℂ) (V : Alg m) (S : Finset (Fin (4 * m))) :
    (basis m).coord S (rescaleEven a V) = a ^ (S.card / 2) * (basis m).coord S V := by
  classical
  conv_lhs => rw [← (basis m).sum_repr V]
  simp only [map_sum, map_smul, rescaleEven, Module.Basis.constr_basis, coord_basis,
    smul_eq_mul]
  rw [Finset.sum_eq_single S]
  · simp [Module.Basis.coord_apply, mul_comm]
  · intro u _ hu
    simp [hu]
  · simp

/-- The undivided Gaussian step in coordinates: the coordinates of the normalised logarithm of the
Gaussian integral of the shell input with the shell covariance of step `j`. -/
def stagedUndividedStep (w : Window) (g : ℝ) (j : ℕ) (a : PreparedCoords w) :
    PreparedCoords w :=
  fun S => (basis _).coord S (logNormalized
    (integrate ((packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) w.L j
      (zAt w g j)) (packet9ShellOfCoordinates a)))

/-- The coordinates of the local kinetic term subtracted at the step `j` (zero at the terminal
step). -/
def stagedStepKinetic (w : Window) (g : ℝ) (j : ℕ) : PreparedCoords w :=
  fun S => if j + 1 < jointStop w then (basis _).coord S
    (localQuadratic (packet7InitialRadius w.D) w.L (fun _ => 0) (fun χ =>
      (zAt w g (j + 1) * Complex.I * (packet7C3Parameters w.D).sqrtDisc,
        -zAt w g (j + 1) * ((χ : ℤ) : ℂ) * (packet7C3Parameters w.D).sqrtDisc))) else 0

/-- **The prepared step is the field division of the undivided step minus the kinetic term**
(PROVEN). -/
theorem packet9PreparedStep_eq_division (w : Window) (g : ℝ) (j : ℕ) (a : PreparedCoords w) :
    packet9PreparedStep w g j a =
      stagedStepDivision w g j (stagedUndividedStep w g j a - stagedStepKinetic w g j) := by
  funext S
  rw [stagedStepDivision, stagedFieldDivision_apply]
  simp only [packet9PreparedStep, stagedUndividedStep, stagedStepKinetic, Pi.sub_apply]
  by_cases h : j + 1 < jointStop w
  · simp only [h, if_true, stagedStepZ, gmt20NativeShellInput, coord_rescaleEven, map_sub]
    ring
  · simp [h, stagedStepZ]

/-- **The order-one derivative at a point where the undivided step is differentiable is the field
division of its derivative** (PROVEN). -/
theorem packet9StepDeriv_eq_division (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (j : ℕ)
    (hΨ : DifferentiableAt ℂ (stagedUndividedStep w g j)
      (packet9PreparedShellCoordinates w g F j 0)) (y : PreparedCoords w) :
    packet9StepDeriv w g F j y =
      stagedStepDivision w g j
        (fderiv ℂ (stagedUndividedStep w g j) (packet9PreparedShellCoordinates w g F j 0) y) := by
  classical
  have hfun : packet9PreparedStep w g j =
      fun a => (LinearMap.toContinuousLinearMap (stagedStepDivision w g j))
        (stagedUndividedStep w g j a - stagedStepKinetic w g j) :=
    funext fun a => packet9PreparedStep_eq_division w g j a
  have hd : HasFDerivAt (packet9PreparedStep w g j)
      ((LinearMap.toContinuousLinearMap (stagedStepDivision w g j)).comp
        (fderiv ℂ (stagedUndividedStep w g j) (packet9PreparedShellCoordinates w g F j 0)))
      (packet9PreparedShellCoordinates w g F j 0) := by
    rw [hfun]
    exact (LinearMap.toContinuousLinearMap (stagedStepDivision w g j)).hasFDerivAt.comp _
      (hΨ.hasFDerivAt.sub_const _)
  unfold packet9StepDeriv
  rw [iteratedFDeriv_one_apply, hd.fderiv]
  rfl

/-- **The undivided step is analytic at a point with nonvanishing vacuum** (PROVEN; the argument
of `packet9PreparedStep_analyticAt_slim`). -/
theorem stagedUndividedStep_analyticAt (w : Window) (g : ℝ) (j : ℕ) (a₀ : PreparedCoords w)
    (hvac : scalarPart (integrate ((packet7C3Parameters w.D).shellCovariance
      (packet7InitialRadius w.D) w.L j (zAt w g j)) (packet9ShellOfCoordinates a₀)) ≠ 0) :
    AnalyticAt ℂ (stagedUndividedStep w g j) a₀ := by
  classical
  have ha : Packet9FiniteWindowAlgCoordsAnalytic
      (packet9ShellOfCoordinates : PreparedCoords w → Alg (irDim (packet7InitialRadius w.D) w.L))
      a₀ := by
    intro S
    have he (a : PreparedCoords w) :
        (basis _).coord S (packet9ShellOfCoordinates a) = a S := by
      classical
      simp [packet9ShellOfCoordinates, Module.Basis.coord_apply]
    simp only [he]
    let proj : PreparedCoords w →L[ℂ] ℂ := ContinuousLinearMap.proj S
    exact proj.analyticAt a₀
  have hi : Packet9FiniteWindowAlgCoordsAnalytic
      (fun a : PreparedCoords w => integrate ((packet7C3Parameters w.D).shellCovariance
        (packet7InitialRadius w.D) w.L j (zAt w g j)) (packet9ShellOfCoordinates a)) a₀ :=
    packet9PilotCoordsLinearMap (partialWick ((packet7C3Parameters w.D).shellCovariance
      (packet7InitialRadius w.D) w.L j (zAt w g j)))
      (packet9PilotCoordsExpTrunc (packet9PilotCoordsLinearMap substitute.toLinearMap ha))
  have hlog := packet9PilotCoordsLogNormalized hi hvac
  exact AnalyticAt.pi fun S => hlog S

/-- **The order-one derivative at a point with nonvanishing vacuum** (PROVEN). -/
theorem packet9StepDeriv_eq_division_of_vacuum (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (j : ℕ)
    (hvac : scalarPart (integrate ((packet7C3Parameters w.D).shellCovariance
      (packet7InitialRadius w.D) w.L j (zAt w g j))
      (packet9ShellOfCoordinates (packet9PreparedShellCoordinates w g F j 0))) ≠ 0)
    (y : PreparedCoords w) :
    packet9StepDeriv w g F j y =
      stagedStepDivision w g j
        (fderiv ℂ (stagedUndividedStep w g j) (packet9PreparedShellCoordinates w g F j 0) y) :=
  packet9StepDeriv_eq_division w g F j
    (stagedUndividedStep_analyticAt w g j _ hvac).differentiableAt y

/-- **The base-vertex part is the field division of the connected remainder** (PROVEN): under the
differentiability of the undivided step at the base point,
`D¹Φ_j y - Div_j (F_j (P y)) = Div_j (DΨ_j(a₀) y - F_j (P y))`. -/
theorem packet9StepDeriv_sub_free (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (j : ℕ)
    (hΨ : DifferentiableAt ℂ (stagedUndividedStep w g j)
      (packet9PreparedShellCoordinates w g F j 0)) (y : PreparedCoords w) :
    packet9StepDeriv w g F j y -
        stagedStepDivision w g j (stagedFreeStep w j (zAt w g j) (stagedLowModeProjection w y)) =
      stagedStepDivision w g j
        (fderiv ℂ (stagedUndividedStep w g j) (packet9PreparedShellCoordinates w g F j 0) y -
          stagedFreeStep w j (zAt w g j) (stagedLowModeProjection w y)) := by
  rw [packet9StepDeriv_eq_division w g F j hΨ, map_sub]

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
