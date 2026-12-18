-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureDeterminant

/-!
# A basic bound for the four square-torus determinants

For each choice of periodic or antiperiodic seams, every determinant term has
the same absolute value as its positive matching weight. This gives the lower
comparison between the positive partition function and the largest twisted
determinant (§5.1 [`sec:fat-determinant`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG
open scoped BigOperators

/-- The absolute value of every individual matching term in a seam-twisted
determinant is its positive dimer weight. -/
theorem squareTorusTwistedMatchingTerm_norm (n : ℕ)
    (w : LiquidHoneycombWeights) (τ₁ τ₂ : Bool)
    (M : SquareTorusOrientationMatching n) :
    ‖(Equiv.Perm.sign (squareTorusOrientationMatchingPerm M) : ℂ) *
        (squareTorusMatchingWeight w M : ℂ) *
        (∏ q, squareTorusMatchingXSeamFactor n
          (squareTorusSeamSign τ₁) M q) *
        (∏ q, squareTorusMatchingYSeamFactor n
          (squareTorusSeamSign τ₂) M q)‖ =
      squareTorusMatchingWeight w M := by
  rw [norm_mul, norm_mul, norm_mul]
  have hsign : ‖(Equiv.Perm.sign (squareTorusOrientationMatchingPerm M) : ℂ)‖ = 1 := by
    have hsignZ : |(Equiv.Perm.sign
        (squareTorusOrientationMatchingPerm M) : ℤ)| = 1 :=
      Equiv.Perm.sign_abs _
    have hsignR : |((Equiv.Perm.sign
        (squareTorusOrientationMatchingPerm M) : ℤ) : ℝ)| = 1 := by
      exact_mod_cast hsignZ
    simpa using hsignR
  have hweight : ‖(squareTorusMatchingWeight w M : ℂ)‖ =
      squareTorusMatchingWeight w M := by
    rw [Complex.norm_real]
    exact abs_of_pos (squareTorusMatchingWeight_pos w M)
  have hx : ‖∏ q, squareTorusMatchingXSeamFactor n
      (squareTorusSeamSign τ₁) M q‖ = 1 := by
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro q hq
    simp only [squareTorusMatchingXSeamFactor]
    split
    · cases τ₁ <;> norm_num [squareTorusSeamSign]
    · norm_num
  have hy : ‖∏ q, squareTorusMatchingYSeamFactor n
      (squareTorusSeamSign τ₂) M q‖ = 1 := by
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro q hq
    simp only [squareTorusMatchingYSeamFactor]
    split
    · cases τ₂ <;> norm_num [squareTorusSeamSign]
    · norm_num
  rw [hsign, hweight, hx, hy]
  ring

/-- The absolute value of each of the four seam determinants is at most the
positive square-torus partition function. -/
theorem squareTorusTwistedKasteleynMatrix_det_norm_le_partitionFunction
    (n : ℕ) (w : LiquidHoneycombWeights) (τ₁ τ₂ : Bool) :
    ‖Matrix.det (squareTorusTwistedKasteleynMatrix n w
        (squareTorusSeamSign τ₁) (squareTorusSeamSign τ₂))‖ ≤
      squareTorusPartitionFunction n w := by
  rw [squareTorusTwistedKasteleynMatrix_det_eq_matchingSum]
  calc
    ‖∑ M : SquareTorusOrientationMatching n,
        (Equiv.Perm.sign (squareTorusOrientationMatchingPerm M) : ℂ) *
          (squareTorusMatchingWeight w M : ℂ) *
          (∏ q, squareTorusMatchingXSeamFactor n
            (squareTorusSeamSign τ₁) M q) *
          (∏ q, squareTorusMatchingYSeamFactor n
            (squareTorusSeamSign τ₂) M q)‖ ≤
      ∑ M : SquareTorusOrientationMatching n,
        ‖(Equiv.Perm.sign (squareTorusOrientationMatchingPerm M) : ℂ) *
          (squareTorusMatchingWeight w M : ℂ) *
          (∏ q, squareTorusMatchingXSeamFactor n
            (squareTorusSeamSign τ₁) M q) *
          (∏ q, squareTorusMatchingYSeamFactor n
            (squareTorusSeamSign τ₂) M q)‖ := norm_sum_le _ _
    _ = squareTorusPartitionFunction n w := by
      unfold squareTorusPartitionFunction
      apply Finset.sum_congr rfl
      intro M hM
      exact squareTorusTwistedMatchingTerm_norm n w τ₁ τ₂ M

/-- The largest seam determinant is bounded by the positive partition
function. -/
theorem squareTorusMaxSeamDet_norm_le_partitionFunction (n : ℕ)
    (w : LiquidHoneycombWeights) :
    (Finset.univ : Finset (Bool × Bool)).sup' Finset.univ_nonempty
      (fun τ => ‖Matrix.det (squareTorusTwistedKasteleynMatrix n w
        (squareTorusSeamSign τ.1) (squareTorusSeamSign τ.2))‖) ≤
      squareTorusPartitionFunction n w := by
  apply Finset.sup'_le
  intro τ hτ
  exact squareTorusTwistedKasteleynMatrix_det_norm_le_partitionFunction
    n w τ.1 τ.2

/-- When a twisted determinant is nonzero, its logarithmic absolute value is
the finite sum of logarithmic symbol magnitudes on that twist's Fourier grid.
This isolates the singular-grid issue: the identity is used only for nonzero
twists (§5.1 [`sec:fat-determinant`]). -/
theorem squareTorusTwistedDet_logNorm_eq_fourierLogSum (n : ℕ)
    (w : LiquidHoneycombWeights) (τ₁ τ₂ : Bool)
    (hdet : Matrix.det (squareTorusTwistedKasteleynMatrix n w
      (squareTorusSeamSign τ₁) (squareTorusSeamSign τ₂)) ≠ 0) :
    Real.log ‖Matrix.det (squareTorusTwistedKasteleynMatrix n w
      (squareTorusSeamSign τ₁) (squareTorusSeamSign τ₂))‖ =
      ∑ k : ZMod (n + 3) × ZMod (n + 3),
        Real.log ‖(w.a : ℂ) + (w.b : ℂ) *
          (squareTorusSeamRoot n τ₁ * squareTorusCyclicRoot n k.1) +
          (w.c : ℂ) *
          (squareTorusSeamRoot n τ₂ * squareTorusCyclicRoot n k.2)‖ := by
  let f : ZMod (n + 3) × ZMod (n + 3) → ℂ := fun k =>
    (w.a : ℂ) + (w.b : ℂ) *
      (squareTorusSeamRoot n τ₁ * squareTorusCyclicRoot n k.1) +
      (w.c : ℂ) *
      (squareTorusSeamRoot n τ₂ * squareTorusCyclicRoot n k.2)
  have hprod : Matrix.det (squareTorusTwistedKasteleynMatrix n w
      (squareTorusSeamSign τ₁) (squareTorusSeamSign τ₂)) = ∏ k, f k := by
    simpa [f] using
      squareTorusTwistedKasteleynMatrix_det_eq_seamProduct n w τ₁ τ₂
  have hf : ∀ k, f k ≠ 0 := by
    intro k hk
    apply hdet
    rw [hprod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) hk
  calc
    Real.log ‖Matrix.det (squareTorusTwistedKasteleynMatrix n w
        (squareTorusSeamSign τ₁) (squareTorusSeamSign τ₂))‖ =
      Real.log ‖∏ k, f k‖ := by rw [hprod]
    _ = Real.log (∏ k, ‖f k‖) := by rw [norm_prod]
    _ = ∑ k, Real.log ‖f k‖ := by
      apply Real.log_prod
      intro k hk
      exact norm_ne_zero_iff.mpr (hf k)
    _ = ∑ k : ZMod (n + 3) × ZMod (n + 3),
        Real.log ‖(w.a : ℂ) + (w.b : ℂ) *
          (squareTorusSeamRoot n τ₁ * squareTorusCyclicRoot n k.1) +
          (w.c : ℂ) *
          (squareTorusSeamRoot n τ₂ * squareTorusCyclicRoot n k.2)‖ := by
      apply Finset.sum_congr rfl
      intro k hk
      rfl

end TiltedIsing.Impl.Dimers

end

