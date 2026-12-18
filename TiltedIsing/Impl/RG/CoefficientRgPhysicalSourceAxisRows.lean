-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceDisplacedGluing
import Mathlib.Tactic

/-! # Summing selected-line differences without a second spatial exponent -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators ContDiff

/-- The sum of the actual lengths of the two coordinate paths, in lattice
units, is at most twice the product norm of the original displacement. -/
theorem sourceDisplacementAxis_length_le (u : ℤ × ℤ) :
    ((u.1.natAbs + u.2.natAbs : ℕ) : ℝ) ≤ 2 * ‖rgIntegerDisplacement u‖ := by
  rw [Nat.cast_add]
  have h (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [h, h]
  change |(u.1 : ℝ)| + |(u.2 : ℝ)| ≤ 2 * ‖((u.1 : ℝ), (u.2 : ℝ))‖
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [le_max_left |(u.1 : ℝ)| |(u.2 : ℝ)|, le_max_right |(u.1 : ℝ)| |(u.2 : ℝ)|]

/-- A unit lattice displacement in either coordinate has a summable
selected row, bounded by the ordinary row size times one more power of
scale. The weight is evaluated at the translated line itself. Uniformity
includes an arbitrary offset and sign of the integrated parent variable. -/
theorem sourceShellUnitDisplacedRow_of_rescaledJets
    (D : AdaptedInfraredCutoffData) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ) (w : Fin 2),
        ContDiff ℝ ∞ (G w) →
        Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j →
        ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B →
        ∀ (m n : JetMultiIndex) {κ : ℝ}, κ ≤ c / 2 →
        ∀ (u offset : ℤ × ℤ) (reverse : Bool), ‖rgIntegerDisplacement u‖ ≤ 1 →
          let s := infraredScale D.shell j
          let J := jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (G v)) m n w
          let row (t : ℤ × ℤ) :=
            let y := (if reverse then -t else t) + offset
            s ^ 2 * jetKernelOneStepLineWeight κ s y * ‖J (y + u) - J y‖
          Summable row ∧ (∑' t, row t) ≤ C * s ^ (2 + m.order + n.order) := by
  obtain ⟨C, c, hC, hc, hrow⟩ := sourceShellSelectedDisplacedRow_of_rescaledJets D A B hA hB
  let R := Real.sqrt 2
  let a := Real.exp (c * Real.sqrt (D.shell.dStar.val * R))
  refine ⟨C * R * a, c, by dsimp [a, R]; positivity, hc, ?_⟩
  intro j G w hG hsup hj m n κ hκ u offset reverse hu
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have h := hrow j G w hG hsup hj m n hκ u offset reverse
  refine ⟨h.1, h.2.trans ?_⟩
  have hu' : ‖jetShellSite u‖ ≤ R := by
    rw [← jetKernelOneStep_momentumNorm]
    exact (momentumNorm_le_sqrt_two_mul_productNorm (rgIntegerDisplacement u)).trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hu)
  have hexp : Real.exp (c * Real.sqrt (s * ‖jetShellSite u‖)) ≤ a := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul (infraredScale_le_dStar D.shell j) hu'
        (norm_nonneg _) D.shell.dStar.property.le)) hc.le)
  calc
    _ ≤ C * s ^ (2 + m.order + n.order) * R * a := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu' (by positivity)) hexp
        (Real.exp_nonneg _) (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.RG
