-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineComparison
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineSum
import Mathlib.Tactic

/-! # Uniform summation of the signed folded line replacements -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem foldedLine_telescope_le (d : ℕ) (f : ℕ → ℂ) (X : ℝ) (hX : 0 ≤ X)
    (h : ∀ k < d + 1, ‖f (k + 2) - f (k + 1)‖ ≤
      X * (radius (k + 1) ^ 2 * memory (3 / 4) (d + 1) (k + 1))) :
    let b := (2 : ℝ) ^ (-(3 / 4 : ℝ))
    let C := 2 + (1 - (1 / 4 : ℝ) / b)⁻¹ + (1 - (1 / 2 : ℝ) / b)⁻¹
    ‖f (d + 2) - f 1‖ ≤ X * (C * memory (1 / 2) (d + 1) 0) := by
  intro b C
  have he : (∑ k ∈ Finset.range (d + 1), (f (k + 2) - f (k + 1))) = f (d + 2) - f 1 := by
    simpa only [Nat.add_assoc, Nat.zero_add] using
      (Finset.sum_range_sub (fun k => f (k + 1)) (d + 1))
  rw [← he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k hk => h k (Finset.mem_range.mp hk))).trans ?_)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hX
  rw [Finset.sum_range_succ]
  have hlast : radius (d + 1) ^ 2 * memory (3 / 4) (d + 1) (d + 1) ≤ memory (1 / 2) (d + 1) 0 := by
    simpa [memory] using lineRadius_sq_le_halfMemory (d + 1)
  exact (add_le_add (lineMemory_sum_le d) hlast).trans_eq (by dsimp only [C, b]; ring)

/-- Replacing all positive-shell folded sine lines by the folded Taylor
lines at fixed prescribed ratios changes the slope by at most
`A * η * memory (1 / 2) (d + 1) 0` and the raw quartic by at most
`Q * η ^ 2 * memory (1 / 2) (d + 1) 0`. The same radius and constants
work for every auxiliary receiver datum and every eligible resize.
The two schedules have a common prepared seed, fresh cut and projection. -/
theorem printedFixedRatioFoldedLine_rawReadout_comparison_uniform (E : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (D : InfraredShellData) (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ fresh d : ℕ,
        let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
        let S (cut : ℕ) := (printedFixedRatioFoldedLineCut D a w z fresh cut).rawReadout D ζ d
        (∀ ω i, ‖(S (d + 2)).slope ω i - (S 1).slope ω i‖ ≤ A * η * memory (1 / 2) (d + 1) 0) ∧
          ‖(S (d + 2)).quartic - (S 1).quartic‖ ≤ Q * η ^ 2 * memory (1 / 2) (d + 1) 0 := by
  obtain ⟨ε, A, Q, hε, hA, hQ, H⟩ := printedFixedRatioFoldedLineCut_rawReadout_sub_le E
  let b := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  let C := 2 + (1 - (1 / 4 : ℝ) / b)⁻¹ + (1 - (1 / 2 : ℝ) / b)⁻¹
  have hb : (1 / 2 : ℝ) < b := by
    have h : (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one]
      norm_num
    rw [h]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hC : 0 < C := by
    have hh (a : ℝ) (ha : a ≤ 1 / 2) : 0 ≤ (1 - a / b)⁻¹ :=
      (inv_pos.mpr (sub_pos.mpr ((div_lt_one (by positivity : 0 < b)).mpr (ha.trans_lt hb)))).le
    dsimp only [C]
    linarith only [hh (1 / 4) (by norm_num), hh (1 / 2) le_rfl]
  refine ⟨ε, A * C, Q * C, hε, mul_pos hA hC, mul_pos hQ hC, ?_⟩
  intro D η hη hηε a w z ha hw hz fresh d ζ S
  let R (cut : ℕ) := (printedFixedRatioFoldedLineCut E a w z fresh cut).rawReadout E ζ d
  have hAt (j : ℕ) (hj : j < d + 1) :=
    H η hη hηε a w z ha hw hz fresh j d (Nat.le_of_lt_succ hj)
  have hReadout (cut : ℕ) : ((S cut).slope, (S cut).quartic) = ((R cut).slope, (R cut).quartic) :=
    printedFixedRatioFoldedLineCut_rawReadout_eq D E a w z fresh cut d
  constructor
  · intro ω i
    rw [show (S (d + 2)).slope = (R (d + 2)).slope from congrArg Prod.fst (hReadout _),
      show (S 1).slope = (R 1).slope from congrArg Prod.fst (hReadout _)]
    exact (foldedLine_telescope_le d (fun cut => (R cut).slope ω i) (A * η) (by positivity)
      (fun j hj => (hAt j hj).1 ω i)).trans_eq (by dsimp only [C, b]; ring)
  · rw [show (S (d + 2)).quartic = (R (d + 2)).quartic from congrArg Prod.snd (hReadout _),
      show (S 1).quartic = (R 1).quartic from congrArg Prod.snd (hReadout _)]
    exact (foldedLine_telescope_le d (fun cut => (R cut).quartic) (Q * η ^ 2) (by positivity)
      (fun j hj => (hAt j hj).2)).trans_eq (by dsimp only [C, b]; ring)

end TiltedIsing.Impl.Reference.GMT17Printed
