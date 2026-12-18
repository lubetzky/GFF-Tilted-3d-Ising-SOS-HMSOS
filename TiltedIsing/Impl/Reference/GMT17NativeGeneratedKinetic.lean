-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeDiagonalTrajectory
public import TiltedIsing.Impl.Reference.GMT17NativeQuadraticMomentum
import TiltedIsing.Impl.Reference.GMT17NativeMomentumSeparation
import Mathlib.Tactic

/-! # The massless localized kinetic action of the generated flow

The whole matrix in (6.21) carries the leading minus. In position space
the Fourier symbol of the symmetric difference is −i sin, so the x
coefficient in the Grassmann polynomial is −z. The slow restriction
removes all mixed flavors by the generated conservation law.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

/-- Massless (6.21) in the finite antiperiodic Grassmann algebra, with
the positive Fourier character and symmetric differences of (6.17). -/
@[expose] noncomputable def sourceMasslessKineticAction (n : ℕ) (z : ℂ) : Alg (pairCount n) :=
  ∑ x : Site n, ∑ γ : Fin 4,
    ((-z) • kineticWord n γ (liftSite x) e₁ +
      (if plusChirality γ then -Complex.I * z else Complex.I * z) •
        kineticWord n γ (liftSite x) e₂)

/-- The subtracted polynomial in (6.46) equals the massless (6.21)
kinetic action for the generated ratio. This equality holds in the
whole exterior algebra, so it applies to every slow-field restriction. -/
theorem finitePotential_kineticPotential_eq_source (n j : ℕ) (v : ℝ) :
    kineticPotential n (finitePotential n v j) =
      sourceMasslessKineticAction n (ratio n (finitePotential n v j)) := by
  let V := finitePotential n v j
  let z := ratio n V
  unfold kineticPotential sourceMasslessKineticAction
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro γ _
  change (Complex.I * kineticA n V γ) • kineticWord n γ (liftSite x) e₁ +
      (Complex.I * kineticB n V γ) • kineticWord n γ (liftSite x) e₂ =
    (-z) • kineticWord n γ (liftSite x) e₁ +
      (if plusChirality γ then -Complex.I * z else Complex.I * z) • kineticWord n γ (liftSite x) e₂
  obtain ⟨ha, hb⟩ := (finitePotential_kinetic_readout n j v).2 γ
  change kineticA n V γ = Complex.I * z at ha
  change kineticB n V γ = (if plusChirality γ then -z else z) at hb
  have h : Complex.I * (Complex.I * z) = -z := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [ha, hb, h]
  cases plusChirality γ <;> simp [mul_neg, neg_mul]

/-- The diagonal symbol of the subtracted polynomial agrees with
GMT17 (6.21) at any momentum, in particular on the slow support. -/
theorem finitePotential_kineticSymbol_eq_source (n j : ℕ) (v : ℝ) (γ : Fin 4) (p : ℝ × ℝ) :
    kineticSymbol n (finitePotential n v j) γ p =
      -ratio n (finitePotential n v j) *
        GMT17NativeShell.dirac (plusChirality γ) (GMT17NativeShell.sineMomentum p) := by
  obtain ⟨ha, hb⟩ := (finitePotential_kinetic_readout n j v).2 γ
  rw [kineticSymbol, ha, hb]
  have hd (ω : Bool) :
      GMT17NativeShell.dirac ω (GMT17NativeShell.sineMomentum p) =
        -Complex.I * (Real.sin p.1 : ℂ) +
          (if ω then (Real.sin p.2 : ℂ) else -(Real.sin p.2 : ℂ)) := by
    cases ω <;> apply Complex.ext <;>
      simp [-Complex.ofReal_sin, GMT17NativeShell.dirac, GMT17NativeShell.sineMomentum,
        Complex.mul_re, Complex.mul_im]
  rw [hd]
  cases plusChirality γ <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring

/-- The diagonal constant quadratic term of the zero-mass localization
vanishes as a Grassmann polynomial. -/
theorem diagonalConstant_kinetic_eq_zero (n : ℕ) (c : Fin 4 → ℂ) :
    (∑ x : Site n, ∑ γ : Fin 4, c γ •
      (ExteriorAlgebra.ι ℂ (majoranaVector n (liftSite x) γ)) ^ 2) = 0 := by
  simp [pow_two, ExteriorAlgebra.ι_sq_zero]

end TiltedIsing.Impl.Reference.GMT17Native
