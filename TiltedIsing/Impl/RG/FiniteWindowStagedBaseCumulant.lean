-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseRemainder
public import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
public import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
public import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-! # The undivided step at the base point as a cumulant series; its derivative
(derivative calculus of
`logNormalized ∘ integrate` and the joint-cumulant expansion in the base vertex)

For the Gaussian step `j` (`stagedStepCov`), the `n`-th logarithmic coefficient of the exponent
`substitute (shell a)` has coordinate `U` equal to the multilinear form
`stagedCumulantTest w g j U n` of `(a, …, a)`: `(n!)⁻¹ coord_U (phiEmbed κ_n)` with `κ_n` the
`n`-fold joint cumulant of the split exponents (`stepLogCoefficient_eq_cumulant`).

* `stagedUndividedStep_of_summable` (PROVEN under the summability of every coordinate of the
 logarithmic coefficients): the nonempty coordinates of `Ψ_j(a)` are the sums of the series and
 the vacuum is `exp(...) ≠ 0`;
* `stagedCumulantTest_one` (PROVEN): the order-one term is the free step `F_j`;
* `hasDerivAt_stagedCumulantTest` (PROVEN): the derivative of the order-`n` term along `a₀ + t y`
 at `t = 0` is the sum over the slots `i` of the joint cumulant with `y` in slot `i` and the base
 vertex in the other `n - 1` slots;
* `stagedUndividedStep_fderiv_coord_hasSum` (PROVEN UNDER FURTHER ASSUMPTIONS: the cluster bound
 `hb`, a summable bound of the order-`n` terms on a complex disc around `a₀` in the direction `y`
 for every coordinate, is a hypothesis): `DΨ_j(a₀) y` is the termwise derivative, hence
 `DΨ_j(a₀) y - F_j y = Σ_{n ≥ 2} Σ_i κ_n(y at i; a₀ elsewhere)`. -/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The shell input of coordinates, as a linear map. -/
def stagedShellLin (w : Window) :
    PreparedCoords w →ₗ[ℂ] Alg (irDim (packet7InitialRadius w.D) w.L) :=
  (basis _).repr.symm.toLinearMap.comp (Finsupp.linearEquivFunOnFinite ℂ ℂ _).symm.toLinearMap

theorem stagedShellLin_apply (w : Window) (a : PreparedCoords w) :
    stagedShellLin w a = packet9ShellOfCoordinates a := rfl

theorem stagedShell_coord (w : Window) (a : PreparedCoords w)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    (basis _).coord S (packet9ShellOfCoordinates a) = a S := by
  simp [packet9ShellOfCoordinates, Module.Basis.coord_apply]

/-- The coordinate `S` of the `n`-th logarithmic coefficient of the Gaussian step with covariance `C`, as a
multilinear form on the coordinates of the `n` input vertices:
`(n!)⁻¹ coord_S (phiEmbed κ_n(split ∘ substitute ∘ shell)))`. -/
def stagedCumulantTestWithCovariance (w : Window) (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => PreparedCoords w) ℂ :=
  ((n.factorial : ℂ)⁻¹) •
    ((((basis _).coord S).comp
        (phiEmbed (m := irDim (packet7InitialRadius w.D) w.L)).toLinearMap).compMultilinearMap
      ((firstSourceCumulantMultilinear (V := Fin n)
        (externalCovarianceFunctional (d := irDim (packet7InitialRadius w.D) w.L)
          (Matrix.diagonal C))).compLinearMap
        (fun _ => (splitAlg (m := irDim (packet7InitialRadius w.D) w.L)).toLinearMap.comp
          (substitute.toLinearMap.comp (stagedShellLin w)))))

theorem stagedCumulantTestWithCovariance_apply (w : Window) (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (n : ℕ)
    (Z : Fin n → PreparedCoords w) :
    stagedCumulantTestWithCovariance w C S n Z = ((n.factorial : ℂ)⁻¹) * (basis _).coord S
      (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (packet9ShellOfCoordinates (Z i)))))) := by
  have h := firstSourceCumulantMultilinear_gaussian (V := Fin n)
    (Matrix.diagonal C)
    (fun i => splitAlg (substitute (packet9ShellOfCoordinates (Z i))))
  simp only [stagedCumulantTestWithCovariance, MultilinearMap.smul_apply, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply, smul_eq_mul, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, stagedShellLin_apply]
  rw [h]

/-- The cumulant test with the covariance of the selected finite-window ratio. -/
def stagedCumulantTest (w : Window) (g : ℝ) (j : ℕ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => PreparedCoords w) ℂ :=
  stagedCumulantTestWithCovariance w (stagedStepCov w g j) S n

theorem stagedCumulantTest_apply (w : Window) (g : ℝ) (j : ℕ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (n : ℕ)
    (Z : Fin n → PreparedCoords w) :
    stagedCumulantTest w g j S n Z = ((n.factorial : ℂ)⁻¹) * (basis _).coord S
      (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (stagedStepCov w g j))
        (fun i => splitAlg (substitute (packet9ShellOfCoordinates (Z i)))))) :=
  stagedCumulantTestWithCovariance_apply w (stagedStepCov w g j) S n Z

/-- On the diagonal, the multilinear form is the coordinate of the logarithmic coefficient
(PROVEN). -/
theorem stagedCumulantTestWithCovariance_diag (w : Window) (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (n : ℕ)
    (a : PreparedCoords w) :
    stagedCumulantTestWithCovariance w C S n (fun _ => a) = (basis _).coord S
      (stepLogCoefficient C (substitute (packet9ShellOfCoordinates a)) n) := by
  rw [stagedCumulantTestWithCovariance_apply, stepLogCoefficient_eq_cumulant, map_smul, map_smul, smul_eq_mul]

/-- On the diagonal, the multilinear form is the coordinate of the logarithmic coefficient
(PROVEN). -/
theorem stagedCumulantTest_diag (w : Window) (g : ℝ) (j : ℕ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (n : ℕ)
    (a : PreparedCoords w) :
    stagedCumulantTest w g j S n (fun _ => a) = (basis _).coord S
      (stepLogCoefficient (stagedStepCov w g j) (substitute (packet9ShellOfCoordinates a)) n) :=
  stagedCumulantTestWithCovariance_diag w (stagedStepCov w g j) S n a

theorem stepLogCoefficient_one' {m : ℕ} (C : Fin m → ℂ) (X : Alg m) :
    stepLogCoefficient C X 1 = partialWick C X := by
  have hr : (Finset.range (1 + 1)).erase 0 = {1} := by decide
  simp [stepLogCoefficient, firstSourceOrdinaryLogCoefficient, hr, firstSourceExternalMomentSeries,
    PowerSeries.coeff_one]

/-- **The order-one term is the free step** (PROVEN): the one-vertex cumulant is the Gaussian
average, so `stagedCumulantTest S 1 (y) = (F_j y) S` with `F_j = stagedFreeStep`. -/
theorem stagedCumulantTest_one (w : Window) (g : ℝ) (j : ℕ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (y : PreparedCoords w) :
    stagedCumulantTest w g j S 1 (fun _ => y) = stagedFreeStep w j (zAt w g j) y S := by
  rw [stagedCumulantTest_diag, stepLogCoefficient_one', stagedFreeStep_apply]

/-- A multilinear form on a finite product of coordinate spaces is continuous (PROVEN). -/
theorem multilinear_continuous_pi {ι : Type*} [Fintype ι] {n : ℕ}
    (M : MultilinearMap ℂ (fun _ : Fin n => ι → ℂ) ℂ) : Continuous M := by
  classical
  let e := Pi.basisFun ℂ ι
  have hExpand (Z : Fin n → ι → ℂ) : M Z =
      ∑ p : Fin n → ι, (∏ i, Z i (p i)) • M (fun i => e (p i)) := by
    conv_lhs => rw [← funext (fun i : Fin n => e.sum_repr (Z i))]
    simp only [M.map_sum, M.map_smul_univ]
    rfl
  change Continuous (fun Z : Fin n → ι → ℂ => M Z)
  rw [funext hExpand]
  refine continuous_finsetSum _ fun p _ => ?_
  have hProd : Continuous (fun Z : Fin n → ι → ℂ => ∏ i, Z i (p i)) :=
    continuous_finsetProd Finset.univ fun i _ => (continuous_apply (p i)).comp (continuous_apply i)
  simpa only [smul_eq_mul] using hProd.mul_const (M (fun i => e (p i)))

/-- **The derivative of the order-`n` term** (PROVEN): along `a₀ + t y` at `t = 0` it is the sum over
the slots `i` of the joint cumulant with `y` in slot `i` and `a₀` in the other slots. -/
theorem hasDerivAt_stagedCumulantTest (w : Window) (g : ℝ) (j : ℕ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (n : ℕ)
    (a₀ y : PreparedCoords w) :
    HasDerivAt (fun t : ℂ => stagedCumulantTest w g j S n (fun _ => a₀ + t • y))
      (∑ i : Fin n, stagedCumulantTest w g j S n (Function.update (fun _ => a₀) i y)) 0 := by
  classical
  let M : ContinuousMultilinearMap ℂ (fun _ : Fin n => PreparedCoords w) ℂ :=
    { toMultilinearMap := stagedCumulantTest w g j S n
      cont := multilinear_continuous_pi _ }
  have hpath : HasDerivAt (fun t : ℂ => fun _ : Fin n => a₀ + t • y) (fun _ => y) 0 :=
    hasDerivAt_pi.mpr fun _ => ((hasDerivAt_id (0 : ℂ)).smul_const y).const_add a₀ |>.congr_deriv
      (one_smul ℂ y)
  have h0 : (fun _ : Fin n => a₀ + (0 : ℂ) • y) = fun _ => a₀ := by
    funext _; simp
  have hM := M.hasFDerivAt (fun _ : Fin n => a₀ + (0 : ℂ) • y)
  have hc := hM.comp_hasDerivAt (0 : ℂ) hpath
  rw [h0] at hc
  have e : (M.linearDeriv (fun _ => a₀)) (fun _ => y) =
      ∑ i : Fin n, stagedCumulantTest w g j S n (Function.update (fun _ => a₀) i y) := by
    rw [ContinuousMultilinearMap.linearDeriv_apply]
    rfl
  rw [← e]
  exact hc

/-- The order-`n` term is a differentiable function of `t` along `a₀ + t y` (PROVEN). -/
theorem differentiable_stagedCumulantTest_path (w : Window) (g : ℝ) (j : ℕ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (n : ℕ)
    (a₀ y : PreparedCoords w) :
    Differentiable ℂ (fun t : ℂ => stagedCumulantTest w g j S n (fun _ => a₀ + t • y)) := by
  let M : ContinuousMultilinearMap ℂ (fun _ : Fin n => PreparedCoords w) ℂ :=
    { toMultilinearMap := stagedCumulantTest w g j S n
      cont := multilinear_continuous_pi _ }
  have hpath : Differentiable ℂ (fun t : ℂ => fun _ : Fin n => a₀ + t • y) := fun t =>
    differentiableAt_pi.mpr fun _ => (differentiableAt_id.smul_const y).const_add a₀
  exact fun t => (M.hasFDerivAt _).differentiableAt.comp t (hpath t)

/-- **The undivided step as a cumulant series** (PROVEN, premise: every coordinate of the
logarithmic coefficients of the exponent is summable): for `a` without scalar coordinate, the
nonempty coordinates of `Ψ_j(a)` are the sums of the series of `stagedCumulantTest`, and the
vacuum `scalarPart (integrate C_j (shell a))` is nonzero. -/
theorem stagedUndividedStep_of_summable (w : Window) (g : ℝ) (j : ℕ) (a : PreparedCoords w)
    (ha : a ∅ = 0)
    (hsum : ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)),
      Summable fun n => ‖stagedCumulantTest w g j U n (fun _ => a)‖)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hS : S.Nonempty) :
    stagedUndividedStep w g j a S = ∑' n, stagedCumulantTest w g j S n (fun _ => a) ∧
      scalarPart (integrate (stagedStepCov w g j) (packet9ShellOfCoordinates a)) ≠ 0 := by
  classical
  have hX : scalarPart (substitute (packet9ShellOfCoordinates a)) = 0 := by
    rw [scalarPart_substitute]
    exact (stagedShell_coord w a ∅).trans ha
  have hsum' : ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)),
      Summable fun n => ‖(basis _).coord U (stepLogCoefficient (stagedStepCov w g j)
        (substitute (packet9ShellOfCoordinates a)) n)‖ := fun U => by
    simpa only [stagedCumulantTest_diag] using hsum U
  obtain ⟨hvac, hlog⟩ := partialWick_expTrunc_of_summable (stagedStepCov w g j) hX hsum'
  refine ⟨?_, ?_⟩
  · change (basis _).coord S (logNormalized (partialWick (stagedStepCov w g j)
      (expTrunc (substitute (packet9ShellOfCoordinates a))))) = _
    rw [hlog, map_sub, coord_algebraMap_of_nonempty hS, sub_zero, coord_stepLogSum]
    simp_rw [stagedCumulantTest_diag]
  · change scalarPart (partialWick (stagedStepCov w g j)
      (expTrunc (substitute (packet9ShellOfCoordinates a)))) ≠ 0
    rw [hvac]
    exact Complex.exp_ne_zero _

/-- **The derivative of the undivided step at the base point, termwise** (PROVEN UNDER FURTHER
ASSUMPTIONS: the hypothesis `hb` is the cluster bound on a complex disc of radius `ρ` around `a₀`
in the direction `y`: for every coordinate `U`, the order-`n` terms along `a₀ + t y`,
`‖t‖ < ρ`, are bounded by a summable sequence; `a₀` and `y` have no scalar coordinate): the
coordinate `S ≠ ∅` of `DΨ_j(a₀) y` is `Σ_n Σ_i κ_n(y at i; a₀ elsewhere)`. -/
theorem stagedUndividedStep_fderiv_coord_hasSum (w : Window) (g : ℝ) (j : ℕ)
    (a₀ y : PreparedCoords w) (ha₀ : a₀ ∅ = 0) (hy : y ∅ = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ∃ u : ℕ → ℝ,
      Summable u ∧ ∀ (n : ℕ) (t : ℂ), ‖t‖ < ρ →
        ‖stagedCumulantTest w g j U n (fun _ => a₀ + t • y)‖ ≤ u n)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hS : S.Nonempty) :
    HasSum (fun n => ∑ i : Fin n,
        stagedCumulantTest w g j S n (Function.update (fun _ => a₀) i y))
      (fderiv ℂ (stagedUndividedStep w g j) a₀ y S) := by
  classical
  have hsumAt (t : ℂ) (ht : ‖t‖ < ρ) (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
      Summable fun n => ‖stagedCumulantTest w g j U n (fun _ => a₀ + t • y)‖ := by
    obtain ⟨u, hu, hle⟩ := hb U
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hle n t ht) hu
  have hsc (t : ℂ) : (a₀ + t • y) ∅ = 0 := by simp [ha₀, hy]
  have h0 := stagedUndividedStep_of_summable w g j (a₀ + (0 : ℂ) • y) (hsc 0)
    (hsumAt 0 (by simpa using hρ)) S hS
  have hvac : scalarPart (integrate (stagedStepCov w g j) (packet9ShellOfCoordinates a₀)) ≠ 0 := by
    simpa using h0.2
  have hΨ : DifferentiableAt ℂ (stagedUndividedStep w g j) a₀ :=
    (stagedUndividedStep_analyticAt w g j a₀ hvac).differentiableAt
  have hpath : HasDerivAt (fun t : ℂ => a₀ + t • y) y 0 :=
    (((hasDerivAt_id (0 : ℂ)).smul_const y).const_add a₀).congr_deriv (one_smul ℂ y)
  have hcomp : HasDerivAt (fun t : ℂ => stagedUndividedStep w g j (a₀ + t • y))
      (fderiv ℂ (stagedUndividedStep w g j) a₀ y) 0 := by
    have h1 : HasFDerivAt (stagedUndividedStep w g j) (fderiv ℂ (stagedUndividedStep w g j) a₀)
        (a₀ + (0 : ℂ) • y) := by
      simpa using hΨ.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℂ) hpath
  have hcoord := (hasDerivAt_pi.mp hcomp) S
  obtain ⟨u, hu, hle⟩ := hb S
  have hsumD := Complex.hasSum_deriv_of_summable_norm
    (F := fun (n : ℕ) (t : ℂ) => stagedCumulantTest w g j S n (fun _ => a₀ + t • y))
    (U := Metric.ball (0 : ℂ) ρ) hu
    (fun n => (differentiable_stagedCumulantTest_path w g j S n a₀ y).differentiableOn)
    Metric.isOpen_ball (fun n t ht => hle n t (by simpa using ht)) (Metric.mem_ball_self hρ)
  have hEq : (fun t : ℂ => stagedUndividedStep w g j (a₀ + t • y) S) =ᶠ[nhds 0]
      fun t : ℂ => ∑' n, stagedCumulantTest w g j S n (fun _ => a₀ + t • y) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with t ht
    exact (stagedUndividedStep_of_summable w g j _ (hsc t) (hsumAt t (by simpa using ht)) S hS).1
  rw [← hcoord.deriv, hEq.deriv_eq]
  convert hsumD using 1
  funext n
  exact (hasDerivAt_stagedCumulantTest w g j S n a₀ y).deriv.symm

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
