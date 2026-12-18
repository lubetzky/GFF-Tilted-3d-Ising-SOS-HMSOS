-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SquareChartPlacementLimit
public import TiltedIsing.Impl.Reference.NativeInsertion
import TiltedIsing.Impl.Reference.PlaneCovarianceEntry
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleShell
import all TiltedIsing.Impl.Reference.GMT17PureLocalShellGram
import TiltedIsing.Impl.RG.CoefficientRgShellControlGevrey
import Mathlib.Tactic

/-! # A common prescribed ratio in adjacent differentiated plane shells -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG
open scoped ContDiff

/-- Evaluate the actual plane placement formula at an independently
prescribed incoming ratio. This allows an adjacent-shell comparison
to freeze the ratio before varying it on the guarded disc. -/
@[expose] noncomputable def nativeSquarePlanarPlacementCovarianceAtRatio
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) {q : ℕ}
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ)
    (d e : Fin q → List (Fin 2)) : Matrix (Fin q) (Fin q) ℂ :=
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let s := c/2
  Matrix.of fun i k =>
    if χ i = ψ k then
      ((-(P.sqrtDisc : ℂ) / (s : ℂ)) *
        (((s : ℂ)⁻¹)^((d i).length+(e k).length) * (-1 : ℂ)^(d i).length)) *
      shellMultiPartial (shellInverseFourierInterpolation
        (P.shellMultiplier c j z (if χ i then 1 else -1)))
        ((d i).count 0+(e k).count 0, (d i).count 1+(e k).count 1) (s⁻¹ • (v k-u i))
    else 0

/-- Substituting the generated incoming ratio recovers the signed
covariance in the native receiving rows. -/
theorem nativeSquarePlanarPlacementCovarianceAtRatio_generated
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {q : ℕ}
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2)) :
    nativeSquarePlanarPlacementCovarianceAtRatio D (nativeStepRatio D g j) j χ ψ u v d e =
      nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e := rfl

/-- At an arbitrary guarded common ratio, each position derivative adds
one half to the dyadic line factor as a multiplicative power. -/
theorem absorbedPlanarShell_coordinate_succ
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) (j : ℕ)
    (z : ℂ) (hz : ‖z‖ < 1) (w : ℤˣ) (a b : ℕ) (x : ℝ × ℝ) :
    shellMultiPartial (shellInverseFourierInterpolation (P.shellMultiplier c (j + 1) z w)) (a,b) x =
      (1/2 : ℂ)^(1+(a+b)) *
        shellMultiPartial (shellInverseFourierInterpolation (P.shellMultiplier c j z w))
          (a,b) ((1/2 : ℝ) • x) := by
  have hrescaled : shellRescaledMultiplier (P.shellMultiplier c (j + 1) z w) (1/2) =
      P.shellMultiplier c j z w := by
    funext p
    unfold shellRescaledMultiplier
    have hhalf : (1/2 : ℝ) • p = (p.1/2, p.2/2) := by
      ext <;> simp [div_eq_mul_inv, mul_comm]
    unfold GMT20Parameters.shellMultiplier
    rw [hhalf, shellLine_halve]
    push_cast
    ring
  rw [shellInverseFourierInterpolation_multiPartial_rescaled
      (P.contDiff_shellMultiplier c hc (j + 1) hz w) (P.hasCompactSupport_shellMultiplier c hc (j+1) z w)
      (1/2) (by norm_num), hrescaled, shellInverseFourierInterpolation_multiPartial
      (P.contDiff_shellMultiplier c hc j hz w) (P.hasCompactSupport_shellMultiplier c hc j z w)] <;> norm_num

/-- Placed differentiated entries at adjacent depths align under halving
all positions, with the incoming ratio held fixed. -/
theorem nativeSquarePlanarPlacementCovarianceAtRatio_succ
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (hz : ‖z‖ < 1)
    {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2))
    (i k : Fin q) :
    nativeSquarePlanarPlacementCovarianceAtRatio D z (j + 1) χ ψ u v d e i k =
      (1/2 : ℂ)^(1 + (((d i).count 0 + (e k).count 0) + ((d i).count 1 + (e k).count 1))) *
        nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ
          (fun l => (1/2 : ℝ) • u l) (fun l => (1/2 : ℝ) • v l) d e i k := by
  by_cases h : χ i = ψ k
  · simp only [nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply, ite_eq_left h]
    rw [absorbedPlanarShell_coordinate_succ _ (packet7InitialRadius_pos D) j z hz]
    simp only [← smul_sub]
    rw [smul_comm (1/2 : ℝ) ((packet7InitialRadius D / 2)⁻¹)]
    ring
  · simp only [nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply, ite_eq_right h, mul_zero]

end TiltedIsing.Impl.Reference.Packet7R1
