-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureDFT

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Four seam determinants on the square torus

The periodic and antiperiodic boundary conditions are represented by the four
choices of seam signs. Their eigenvalue products are the finite Fourier
expressions used for §5.1 [`sec:fat-determinant`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open scoped BigOperators
open TiltedIsing.Impl.RG

/-- The sign of a periodic (`false`) or antiperiodic (`true`) seam. -/
def squareTorusSeamSign (twisted : Bool) : ℂ := if twisted then -1 else 1

/-- A base phase whose `(n + 3)`rd power is the selected seam sign. -/
noncomputable def squareTorusSeamRoot (n : ℕ) (twisted : Bool) : ℂ :=
  if twisted then
    Complex.exp (Real.pi * Complex.I / ((n + 3 : ℕ) : ℂ))
  else 1

/-- The seam root realizes its periodic or antiperiodic monodromy. -/
theorem squareTorusSeamRoot_pow (n : ℕ) (twisted : Bool) :
    squareTorusSeamRoot n twisted ^ (n + 3) = squareTorusSeamSign twisted := by
  cases twisted
  · simp [squareTorusSeamRoot, squareTorusSeamSign]
  · simp only [squareTorusSeamRoot, Bool.true_eq, ↓reduceIte,
      squareTorusSeamSign]
    let m : ℂ := ((n + 3 : ℕ) : ℂ)
    have hm : m ≠ 0 := by
      dsimp [m]
      have hn : n + 3 ≠ 0 := by omega
      exact_mod_cast hn
    change Complex.exp (Real.pi * Complex.I / m) ^ (n + 3) = -1
    calc
      _ = Complex.exp (((n + 3 : ℕ) : ℂ) *
          (Real.pi * Complex.I / m)) := by rw [← Complex.exp_nat_mul]
      _ = Complex.exp (Real.pi * Complex.I) := by
        congr 1
        have hm' : ((n + 3 : ℕ) : ℂ) ≠ 0 := by
          exact_mod_cast (show n + 3 ≠ 0 by omega)
        dsimp [m]
        field_simp [hm']
      _ = -1 := Complex.exp_pi_mul_I

/-- Every seam root is nonzero. -/
theorem squareTorusSeamRoot_ne_zero (n : ℕ) (twisted : Bool) :
    squareTorusSeamRoot n twisted ≠ 0 := by
  cases twisted <;> simp [squareTorusSeamRoot, Complex.exp_ne_zero]

/-- The four twisted Kasteleyn determinants are products of the source symbol
on their corresponding finite shifted Fourier grids. -/
theorem squareTorusTwistedKasteleynMatrix_det_eq_seamProduct
    (n : ℕ) (w : LiquidHoneycombWeights) (τ₁ τ₂ : Bool) :
    Matrix.det (squareTorusTwistedKasteleynMatrix n w
        (squareTorusSeamSign τ₁) (squareTorusSeamSign τ₂)) =
      (Finset.univ : Finset (ZMod (n + 3) × ZMod (n + 3))).prod
        (fun k => (w.a : ℂ) +
          (w.b : ℂ) *
            (squareTorusSeamRoot n τ₁ * squareTorusCyclicRoot n k.1) +
          (w.c : ℂ) *
            (squareTorusSeamRoot n τ₂ * squareTorusCyclicRoot n k.2)) := by
  let z : ZMod (n + 3) → ℂ :=
    fun k => squareTorusSeamRoot n τ₁ * squareTorusCyclicRoot n k
  let u : ZMod (n + 3) → ℂ :=
    fun k => squareTorusSeamRoot n τ₂ * squareTorusCyclicRoot n k
  have hz : ∀ k, z k ^ (n + 3) = squareTorusSeamSign τ₁ := by
    intro k
    dsimp [z]
    rw [mul_pow, squareTorusSeamRoot_pow, squareTorusCyclicRoot_pow, mul_one]
  have hu : ∀ k, u k ^ (n + 3) = squareTorusSeamSign τ₂ := by
    intro k
    dsimp [u]
    rw [mul_pow, squareTorusSeamRoot_pow, squareTorusCyclicRoot_pow, mul_one]
  have hFourier : IsUnit (Matrix.det (squareTorusFourierMatrix n z u)) := by
    apply isUnit_iff_ne_zero.mpr
    exact squareTorusFourierMatrix_det_ne_zero_of_rowGauge n
      (squareTorusSeamRoot n τ₁) (squareTorusSeamRoot n τ₂)
      (squareTorusSeamRoot_ne_zero n τ₁) (squareTorusSeamRoot_ne_zero n τ₂)
  rw [squareTorusTwistedKasteleynMatrix_det_eq_product n w
    (squareTorusSeamSign τ₁) (squareTorusSeamSign τ₂) z u hz hu hFourier]
  apply Finset.prod_congr rfl
  intro k hk
  simp [z, u, squareTorusFourierEigenvalue]

end TiltedIsing.Impl.Dimers

end
