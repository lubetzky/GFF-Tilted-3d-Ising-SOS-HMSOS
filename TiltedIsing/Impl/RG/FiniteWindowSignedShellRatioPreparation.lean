-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceR1Candidate
import TiltedIsing.Impl.Reference.C3SeedPreparedKinetic
import Mathlib.Tactic

/-! # Preparation with two incoming ratios -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- At a fixed exterior word, varying the prepared input separates the change
in the incoming action, the linear kinetic correction, and the change of
field division on the old prepared word. -/
theorem packet9SignedShell_preparation_coord_sub
    (P : GMT20Parameters) (c L : ℝ) (z y : ℂ) (V W : Alg (irDim c L))
    (S : Finset (Fin (4 * irDim c L))) (hy : 1 + y ≠ 0) :
    let coord := (basis _).coord S
    let kinetic := localQuadratic c L (fun _ => 0) (fun w =>
      ((1 : ℂ) * Complex.I * P.sqrtDisc, -(1 : ℂ) * ((w : ℤ) : ℂ) * P.sqrtDisc))
    let d := S.card / 2
    coord (gmt20NativeShellInput P c L z V - gmt20NativeShellInput P c L y W) =
      ((1 + z)⁻¹)^d * (coord (V - W) - (z - y) * coord kinetic) +
        ((((1 + z)⁻¹ * (1 + y))^d) - 1) * coord (gmt20NativeShellInput P c L y W) := by
  classical
  dsimp only
  have prepared (a : ℂ) (U : Alg (irDim c L)) :
      (basis _).coord S (gmt20NativeShellInput P c L a U) =
      ((1 + a)⁻¹) ^ (S.card / 2) *
        ((basis _).coord S U - a * (basis _).coord S
          (localQuadratic c L (fun _ => 0) (fun w =>
            ((1 : ℂ) * Complex.I * P.sqrtDisc, -(1 : ℂ) * ((w : ℤ) : ℂ) * P.sqrtDisc)))) := by
    rw [packet7C3Prepared_coord_eq_sub_kinetic, packet7C3Kinetic_coord_eq_sum P c L 1 S]
    congr 2
    rw [mul_left_comm a]
    congr 1
    simp only [Finset.mul_sum, one_mul, mul_ite, mul_zero]
  simp only [map_sub, prepared, mul_pow]
  have hcancel : (1 + y) ^ (S.card / 2) * ((1 + y)⁻¹) ^ (S.card / 2) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hy, one_pow]
  generalize ((1 + z)⁻¹) ^ (S.card / 2) = a
  generalize (1 + y) ^ (S.card / 2) = b at *
  generalize ((1 + y)⁻¹) ^ (S.card / 2) = e at *
  linear_combination -a * ((basis _).coord S W - y * (basis _).coord S
      (localQuadratic c L (fun _ => 0) (fun w =>
        ((1 : ℂ) * Complex.I * P.sqrtDisc, -(1 : ℂ) * ((w : ℤ) : ℂ) * P.sqrtDisc)))) * hcancel

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
