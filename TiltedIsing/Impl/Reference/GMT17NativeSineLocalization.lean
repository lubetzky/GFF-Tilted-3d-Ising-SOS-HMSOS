-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeKernel
public import TiltedIsing.Impl.Reference.GMT17NativeCutoffs
public import TiltedIsing.Impl.Reference.GMT17NativeShellLine
public import TiltedIsing.External.Defs.GMT17NativePlusChirality
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Sine localization and the half-normalized native line

The finite lattice uses the positive Fourier transform in (6.18) and its
negative-exponential inverse. The symmetric lattice difference has symbol
−i sin p, so its coefficient in the action is i times the sine coefficient.
The shell carries the factor 1/2 in (6.4), (6.43), and (6.81). -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

/-- First diagonal entry of (6.21) at mass zero, used to check the
sign of the source's two extraction formulas. -/
noncomputable def sourceKineticOne (z : ℂ) (p : ℝ × ℝ) : ℂ :=
  -z * GMT17NativeShell.dirac true (GMT17NativeShell.sineMomentum p)

/-- The two actual derivatives of (6.21) return the same z when the
signs are −i on the first derivative and minus on the second.
This tests in the first Majorana component. -/
theorem sourceKineticOne_readout (z : ℂ) :
    -Complex.I * deriv (fun t => sourceKineticOne z (t, 0)) 0 = z ∧
      -deriv (fun t => sourceKineticOne z (0, t)) 0 = z := by
  have hsin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) 1 0 := by
    simpa using (Real.hasDerivAt_sin 0).ofReal_comp
  have hd (p : ℝ × ℝ) :
      GMT17NativeShell.dirac true (GMT17NativeShell.sineMomentum p) =
        -Complex.I * (Real.sin p.1 : ℂ) + (Real.sin p.2 : ℂ) := by
    apply Complex.ext <;>
      simp [-Complex.ofReal_sin, GMT17NativeShell.dirac, GMT17NativeShell.sineMomentum, Complex.mul_re,
        Complex.mul_im]
  have h₁ : (fun t => sourceKineticOne z (t, 0)) =
      fun t : ℝ => (Complex.I * z) * (Real.sin t : ℂ) := by
    funext t
    rw [sourceKineticOne, hd]
    simp only [Real.sin_zero, Complex.ofReal_zero, add_zero]
    ring
  have h₂ : (fun t => sourceKineticOne z (0, t)) =
      fun t : ℝ => (-z) * (Real.sin t : ℂ) := by
    funext t
    rw [sourceKineticOne, hd]
    simp
  have ha := (hsin.const_mul (Complex.I * z)).deriv
  have hb := (hsin.const_mul (-z)).deriv
  rw [h₁, h₂, ha, hb]
  constructor
  · calc
      _ = -((Complex.I * Complex.I) * z) := by ring
      _ = _ := by simp [Complex.I_mul_I]
  · simp

/-- Position-space symmetric difference used in (6.10). -/
noncomputable def symmetricDifference (n : ℕ) (x e : Position) (γ : Fin 4) :
    Gen (pairCount n) :=
  (1 / 2 : ℂ) • (majoranaVector n (x + e) γ - majoranaVector n (x - e) γ)

/-- Mass-zero kinetic part of the potential, with the actual diagonal jets
extracted in (6.17). The factor i reinserts the sine in the Fourier convention
of (6.18). -/
noncomputable def kineticPotential (n : ℕ) (V : Alg (pairCount n)) : Alg (pairCount n) :=
  ∑ x : Site n, ∑ γ : Fin 4,
    ((Complex.I * kineticA n V γ) •
      ((ExteriorAlgebra.ι ℂ) (majoranaVector n (liftSite x) γ) *
        (ExteriorAlgebra.ι ℂ) (symmetricDifference n (liftSite x) e₁ γ)) +
    (Complex.I * kineticB n V γ) •
      ((ExteriorAlgebra.ι ℂ) (majoranaVector n (liftSite x) γ) *
        (ExteriorAlgebra.ι ℂ) (symmetricDifference n (liftSite x) e₂ γ)))

theorem kineticPotential_bare (n : ℕ) (v : ℝ) :
    kineticPotential n (barePotential n v) = 0 := by
  simp [kineticPotential, kineticA, kineticB, quadraticSymbol_bare]

/-- The incoming-ratio dressing of (6.45) on the product top and radial inner shells. -/
noncomputable def dressedShell (j : ℕ) (z : ℂ) (p : ℝ × ℝ) : ℂ :=
  (shell j p : ℂ) * (1 + z) / (1 + z * (cutoff j p : ℂ))

/-- The normalized massless multiplier in (6.4), (6.43), and (6.45).
The covariance half is retained here. -/
noncomputable def covarianceMultiplier (j : ℕ) (z : ℂ) (γ : Fin 4)
    (p : ℝ × ℝ) : ℂ :=
  dressedShell j z p /
    (2 * GMT17NativeShell.dirac (plusChirality γ) (GMT17NativeShell.sineMomentum p))

/-- The half-shifted antiperiodic momenta of §6, in the Brillouin cell. -/
noncomputable def finiteModeMomentum {n : ℕ} (a : Site n) : ℝ × ℝ :=
  (2 * Real.pi / side n * (a.1.val + 1 / 2 : ℝ) - Real.pi,
    2 * Real.pi / side n * (a.2.val + 1 / 2 : ℝ) - Real.pi)

/-- The two identical diagonal Majorana blocks in (6.4), at mass zero,
with the normalized Fourier sum of (2.16), (6.43). -/
noncomputable def finiteCovariance (n j : ℕ) (z : ℂ) (a b : Leg) : ℂ :=
  if a.2 = b.2 then
    ((side n : ℂ) ^ 2)⁻¹ * ∑ k : Site n,
      positionCharacter (-(finiteModeMomentum k)) (a.1 - b.1) *
        covarianceMultiplier j z a.2 (finiteModeMomentum k)
  else 0

end TiltedIsing.Impl.Reference.GMT17Native
