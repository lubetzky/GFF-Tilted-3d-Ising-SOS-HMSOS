-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input3GoodSeams
public import TiltedIsing.Impl.Dimers.Input3Reweight
public import TiltedIsing.Impl.Dimers.Input2Holds

import Mathlib.Tactic

/-!
# Step (3): the reweighted pattern probabilities converge to the determinantal value

This module states step (3) of the proof of the free liquid law existence input and proves its algebraic reduction to a uniform convergence statement
for the pattern terms of the good seams.

`ReweightedPatternLimit w` is step (3): along the full sequence of sides `n + 3`, with the bad seam
`squareTorusBadSeam w n` discarded, the reweighted probability `Q` of every pattern cylinder
(injective base points `b`, orientations `o`, `u i = b i + honeycombOffset (o i)`) converges to
the determinantal value `L = ∏ i, planeEdgeWeight w (b i) (u i) * det [planeInverseKernel w (u j) (b i)]`.
It is proved in `Input3Step3Holds` (`reweightedPatternLimit_holds`).

`UniformGoodSeamPatternTermLimit w` is the analytic input of step (3): the pattern terms
`squareTorusPatternTerm n w τ b o` of stage D (`Input2PatternLimit`) converge to `L`
uniformly over the good seams `τ` of the side `n + 3`. The theorem
`reweightedPatternLimit_of_uniformGoodSeamPatternTermLimit` assumes
`UniformGoodSeamPatternTermLimit w`; it is a conditional helper, not a source result, and its
assumption is discharged in `Input3Step3Holds` (`uniformGoodSeamPatternTermLimit_holds`).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open Filter
open scoped BigOperators Topology

/-- The torus matchings realizing the orientation pattern `o` at the base points `b`, in the
reflected coordinates of the pattern matrices: the matching permutation sends the row
`squareTorusBlackRow n (b i)` to `squareTorusBlackRow n (b i) + squareTorusFourierOffset n (o i)`.
By `freeSquareTorusMeasure_cylinder_toReal_eq_patternSet` this is the torus counterpart of the
plane cylinder `{M | ∀ i, M.val (blackVertex (b i)) = o i}`. -/
noncomputable def squareTorusPatternSet (n : ℕ) {k : ℕ} (b : Fin k → HexCoord) (o : Fin k → Fin 3) :
    Finset (SquareTorusOrientationMatching n) :=
  Finset.univ.filter fun M : SquareTorusOrientationMatching n =>
    ∀ i, squareTorusOrientationMatchingPerm M (squareTorusBlackRow n (b i)) =
      squareTorusBlackRow n (b i) + squareTorusFourierOffset n (o i)

/-- The free torus probability of a plane cylinder is the `P`-mass of its pattern set. -/
theorem freeSquareTorusMeasure_cylinder_toReal_eq_patternSet (n : ℕ) (w : LiquidHoneycombWeights)
    {k : ℕ} (b : Fin k → HexCoord) (o : Fin k → Fin 3) :
    (freeSquareTorusMeasure n w {M | ∀ i, M.val (blackVertex (b i)) = o i}).toReal =
      ∑ M ∈ squareTorusPatternSet n b o, (freeSquareTorusPMF n w M).toReal :=
  freeSquareTorusMeasure_cylinder_toReal n w b o

/-- The determinantal value `L` of a pattern with plane edges `b i ↔ u i`: the product of the plane
edge weights times the determinant of the plane inverse kernel (the right-hand side of the weighted-bulk input,
`WeightedBulkLocalStatisticsInput`). -/
noncomputable def squareTorusPatternDeterminant (w : LiquidHoneycombWeights) {k : ℕ}
    (b u : Fin k → HexCoord) : ℂ :=
  (∏ i, (planeEdgeWeight w (b i) (u i) : ℂ)) *
    Matrix.det (Matrix.of fun i j => planeInverseKernel w (u j) (b i))

/-- **Step (3).** Along the full sequence of sides `n + 3`, the reweighted probability `Q`
(`squareTorusReweightedProb`, with the bad seam `squareTorusBadSeam w n` discarded) of every
pattern cylinder converges to the determinantal value. -/
def ReweightedPatternLimit (w : LiquidHoneycombWeights) : Prop :=
  ∀ (k : ℕ) (b u : Fin k → HexCoord) (o : Fin k → Fin 3), Function.Injective b →
    (∀ i, u i = b i + honeycombOffset (o i)) →
      Tendsto (fun n : ℕ => (((∑ M ∈ squareTorusPatternSet n b o,
          squareTorusReweightedProb n w (squareTorusBadSeam w n) M : ℝ)) : ℂ)) atTop
        (𝓝 (squareTorusPatternDeterminant w b u))

/-- **Uniform convergence of the pattern terms over the good seams.** For every pattern and every
`ε > 0` there is `N₀` such that for all `n ≥ N₀` and every seam `τ` that is good for the side
`n + 3`, the pattern term `squareTorusPatternTerm n w τ b o` is `ε`-close to the determinantal
value. -/
def UniformGoodSeamPatternTermLimit (w : LiquidHoneycombWeights) : Prop :=
  ∀ (k : ℕ) (b u : Fin k → HexCoord) (o : Fin k → Fin 3), Function.Injective b →
    (∀ i, u i = b i + honeycombOffset (o i)) →
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ τ : Bool × Bool,
        SquareTorusSeamGood w n τ →
          ‖squareTorusPatternTerm n w τ b o - squareTorusPatternDeterminant w b u‖ < ε

/-- **Conditional reduction of step (3).** `UniformGoodSeamPatternTermLimit w` implies
`ReweightedPatternLimit w`: the reweighted pattern probability is the combination
`∑_{τ ≠ β} λ_τ T_τ / ∑_{τ ≠ β} λ_τ` of the pattern terms
(`squareTorusReweightedProb_pattern_eq`), with `|λ_τ| ≤ 1/2` and `∑_{τ ≠ β} λ_τ ∈ [1/2, 3/2]`. -/
theorem reweightedPatternLimit_of_uniformGoodSeamPatternTermLimit (w : LiquidHoneycombWeights)
    (h : UniformGoodSeamPatternTermLimit w) : ReweightedPatternLimit w := by
  intro k b u o hb hou
  set L := squareTorusPatternDeterminant w b u with hL
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := h k b u o hb hou (ε / 4) (by positivity)
  have hwin : ∀ᶠ n in atTop, ∀ i, TorusWindow n (b i).1 ∧ TorusWindow n (b i).2 := by
    rw [Filter.eventually_all]
    intro i
    exact (eventually_torusWindow strictMono_id (b i).1).and
      (eventually_torusWindow strictMono_id (b i).2)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hwin
  refine ⟨max N₀ N₁, fun n hn => ?_⟩
  have hn₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn₁ : N₁ ≤ n := le_trans (le_max_right _ _) hn
  set β := squareTorusBadSeam w n with hβ
  have hq := squareTorusBlackRow_injective_of_window n b hb (hN₁ n hn₁)
  have hdet : ∀ τ : Bool × Bool, τ ≠ β →
      IsUnit (Matrix.det (squareTorusSeamKasteleynMatrix n w τ)) := fun τ hτ =>
    isUnit_det_seamKasteleynMatrix_of_good w n τ (squareTorusSeamGood_of_ne_badSeam w n hτ)
  have hQ : (((∑ M ∈ squareTorusPatternSet n b o,
      squareTorusReweightedProb n w β M : ℝ)) : ℂ) =
      (∑ τ ∈ Finset.univ.erase β, squareTorusSeamWeight n w τ *
          squareTorusPatternTerm n w τ b o) /
        ∑ τ ∈ Finset.univ.erase β, squareTorusSeamWeight n w τ :=
    squareTorusReweightedProb_pattern_eq n w β hdet hq
      (fun i => squareTorusBlackRow n (b i) + squareTorusFourierOffset n (o i))
  have hS : ∑ τ ∈ Finset.univ.erase β, squareTorusSeamWeight n w τ =
      ((squareTorusReweightedTotal n w β : ℝ) : ℂ) :=
    (squareTorusReweightedTotal_complex n w β).symm
  have hTot := squareTorusReweightedTotal_mem n w β
  have hpos := squareTorusReweightedTotal_pos n w β
  set Ssum := ∑ τ ∈ Finset.univ.erase β, squareTorusSeamWeight n w τ with hSsum
  have hSne : Ssum ≠ 0 := by
    rw [hS]
    exact_mod_cast hpos.ne'
  have hSnorm : 1 / 2 ≤ ‖Ssum‖ := by
    rw [hS, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact hTot.1
  set A := ∑ τ ∈ Finset.univ.erase β, squareTorusSeamWeight n w τ *
    squareTorusPatternTerm n w τ b o with hA
  rw [hQ, dist_eq_norm]
  have hsplit : ∑ τ ∈ Finset.univ.erase β, squareTorusSeamWeight n w τ *
      (squareTorusPatternTerm n w τ b o - L) = A - Ssum * L := by
    simp only [mul_sub, Finset.sum_sub_distrib, hA, hSsum, Finset.sum_mul]
  have hkey : A / Ssum - L = (∑ τ ∈ Finset.univ.erase β, squareTorusSeamWeight n w τ *
      (squareTorusPatternTerm n w τ b o - L)) / Ssum := by
    rw [hsplit, eq_div_iff hSne, sub_mul, div_mul_cancel₀ _ hSne]
    ring
  rw [hkey, norm_div]
  have hbound : ‖∑ τ ∈ Finset.univ.erase β, squareTorusSeamWeight n w τ *
      (squareTorusPatternTerm n w τ b o - L)‖ ≤ 3 * (1 / 2 * (ε / 4)) := by
    calc _ ≤ ∑ τ ∈ Finset.univ.erase β, ‖squareTorusSeamWeight n w τ *
          (squareTorusPatternTerm n w τ b o - L)‖ := norm_sum_le _ _
      _ ≤ ∑ τ ∈ Finset.univ.erase β, (1 / 2 * (ε / 4)) := by
          refine Finset.sum_le_sum fun τ hτ => ?_
          rw [norm_mul]
          exact mul_le_mul (norm_squareTorusSeamWeight_le n w τ)
            (le_of_lt (hN₀ n hn₀ τ (squareTorusSeamGood_of_ne_badSeam w n
              (Finset.ne_of_mem_erase hτ)))) (norm_nonneg _) (by norm_num)
      _ = 3 * (1 / 2 * (ε / 4)) := by
          rw [Finset.sum_const, card_univ_erase_seam]
          simp
  rw [div_lt_iff₀ (lt_of_lt_of_le (by norm_num) hSnorm)]
  nlinarith

end TiltedIsing.Impl.Dimers

end
