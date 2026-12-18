-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input3Step3

import Mathlib.Tactic

/-!
# Step (3) proved: the reweighted pattern probabilities converge

This module proves `UniformGoodSeamPatternTermLimit w` for every liquid weight, hence
`ReweightedPatternLimit w` (step (3)).

The tagged Green sum on a good seam converges to the free Green kernel uniformly in the good seam:
the proof of `taggedGreenSubsequenceLimit_holds` (`Input2GreenLimit`, after Kenyon–Okounkov–
Sheffield, Dimers and amoebae, 2006, arXiv:math-ph/0311005, §4.3) is rerun along the full sequence
of sides, with the separation hypothesis `SquareTorusSeamGood` (constant `π/2`) in place of the
four-seam separation along a subsequence. The error bound `taggedGreenSum_error_le` depends on the
seam only through the separation constant. The pattern term is then a polynomial in finitely many
tagged Green sums (`squareTorusPatternTerm_eq`), so the uniform convergence of the entries gives
that of the term, by continuity of the determinant at the limit matrix.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open Classical MeasureTheory Filter
open scoped BigOperators Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- **Uniform convergence of the tagged Green sums over the good seams.** For every lattice point
`x` and `ε > 0` there is `N₀` such that for all `n ≥ N₀` and every seam `τ` good for the side
`n + 3`, the tagged Green sum at the seam offsets is `ε`-close to the free Green kernel. -/
theorem exists_taggedGreenSum_close_of_seamGood (w : LiquidHoneycombWeights) (x : ℤ × ℤ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ τ : Bool × Bool, SquareTorusSeamGood w n τ →
      ‖taggedGreenSum w (n + 3) (seamTagOffset n τ.1) (seamTagOffset n τ.2) x -
        freeGreenKernel w x‖ < ε := by
  obtain ⟨cL, cA, hcL, hcA, herr⟩ := taggedGreenSum_error_le w
  have hπ : 0 < Real.pi := Real.pi_pos
  have hc : 0 < Real.pi / 2 := by positivity
  -- choice of the clipping level
  set q : ℝ := (((2 * Real.pi) ^ 2 : ℝ)⁻¹) with hq
  have hq0 : 0 < q := by positivity
  set l := nhdsWithin (0 : ℝ) (Set.Ioi 0) with hl
  have hI : Tendsto (fun δ : ℝ => q * ‖(∫ k in momentumSquare, greenClip w δ x k
        ∂(volume.prod volume)) -
      ∫ k in momentumSquare, freeGreenKernelIntegrand w x k ∂(volume.prod volume)‖) l (𝓝 0) := by
    have h := (((greenClip_integral_tendsto w x).sub_const
      (∫ k in momentumSquare, freeGreenKernelIntegrand w x k ∂(volume.prod volume))).norm.const_mul q)
    simpa using h
  have h2 : ∀ᶠ δ in l, q * ‖(∫ k in momentumSquare, greenClip w δ x k ∂(volume.prod volume)) -
      ∫ k in momentumSquare, freeGreenKernelIntegrand w x k ∂(volume.prod volume)‖ < ε / 4 :=
    hI.eventually (gt_mem_nhds (by positivity))
  set η : ℝ := min cA (ε * cL ^ 2 / 32) with hη
  have hηpos : 0 < η := lt_min hcA (by positivity)
  have h3 : ∀ᶠ δ in l, δ ∈ Set.Ioo 0 η := Ioo_mem_nhdsGT hηpos
  obtain ⟨δ, hδI, hδ⟩ := (h2.and h3).exists
  have hδ0 : 0 < δ := hδ.1
  have hδA : δ ≤ cA := hδ.2.le.trans (min_le_left _ _)
  have hδε : δ ≤ ε * cL ^ 2 / 32 := hδ.2.le.trans (min_le_right _ _)
  -- the quadrature and tail constants
  set K : ℝ := 2 * cL⁻¹ * (2 / (Real.pi / 2) + 12) + 8 * Real.pi * greenClipLip w δ x with hK
  have hmtend : Tendsto (fun n : ℕ => (((n + 3 : ℕ)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => Nat.le_add_right n 3)
      tendsto_id)
  have hKj : ∀ᶠ n : ℕ in atTop, K / (((n + 3 : ℕ)) : ℝ) < ε / 4 :=
    (tendsto_const_nhds.div_atTop hmtend).eventually (gt_mem_nhds (by positivity))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hKj
  refine ⟨N₀, fun n hn τ hτ => ?_⟩
  have hj := hN₀ n hn
  have hmpos : 0 < ((n + 3 : ℕ) : ℝ) := by positivity
  have hb := herr x δ hδ0 hδA (n + 3) (by omega) _ _ (seamTagOffset_mem n τ.1)
    (seamTagOffset_mem n τ.2) (Real.pi / 2) hc
    (fun i _ i' _ => (hτ i i').1) (fun i _ i' _ => (hτ i i').2)
  refine lt_of_le_of_lt hb ?_
  have e : 2 * cL⁻¹ * ((2 / (Real.pi / 2) + 12) / (((n + 3 : ℕ)) : ℝ) + 4 * (δ / cL)) +
      8 * Real.pi * greenClipLip w δ x / (((n + 3 : ℕ)) : ℝ) =
      K / (((n + 3 : ℕ)) : ℝ) + 8 * δ / cL ^ 2 := by
    rw [hK]
    field_simp
    ring
  have hδ' : 8 * δ / cL ^ 2 ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [e]
  linarith

/-- **The pattern terms converge uniformly over the good seams.** For every liquid weight,
`UniformGoodSeamPatternTermLimit w` holds. -/
theorem uniformGoodSeamPatternTermLimit_holds (w : LiquidHoneycombWeights) :
    UniformGoodSeamPatternTermLimit w := by
  intro k b u o hb hou ε hε
  set P : ℂ := ∏ i, (planeEdgeWeight w (b i) (u i) : ℂ) with hP
  set A₀ : Fin k → Fin k → ℂ := fun i j => planeInverseKernel w (u j) (b i) with hA₀
  have hof : Continuous (fun M : Fin k → Fin k → ℂ => Matrix.of M) :=
    continuous_matrix fun i j => by simp only [Matrix.of_apply]; fun_prop
  have hcG : Continuous (fun M : Fin k → Fin k → ℂ => P * Matrix.det (Matrix.of M)) :=
    continuous_const.mul hof.matrix_det
  obtain ⟨η, hη, hηA⟩ := Metric.continuousAt_iff.mp hcG.continuousAt ε hε
  have hG : ∀ i j : Fin k, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ τ : Bool × Bool,
      SquareTorusSeamGood w n τ →
      ‖taggedGreenSum w (n + 3) (seamTagOffset n τ.1) (seamTagOffset n τ.2)
          ((u j).1 - (b i).1, (b i).2 - (u j).2) - A₀ i j‖ < η :=
    fun i j => exists_taggedGreenSum_close_of_seamGood w _ η hη
  choose N hN using hG
  have hwin : ∀ᶠ n in atTop, ∀ i, TorusWindow n (b i).1 ∧ TorusWindow n (b i).2 ∧
      TorusWindow n (u i).1 ∧ TorusWindow n (u i).2 := by
    rw [Filter.eventually_all]
    intro i
    exact (eventually_torusWindow strictMono_id _).and ((eventually_torusWindow strictMono_id _).and
      ((eventually_torusWindow strictMono_id _).and (eventually_torusWindow strictMono_id _)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hwin
  refine ⟨max N₁ (Finset.univ.sup fun p : Fin k × Fin k => N p.1 p.2), fun n hn τ hτ => ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hnij : ∀ i j, N i j ≤ n := fun i j =>
    le_trans (le_trans (Finset.le_sup (f := fun p : Fin k × Fin k => N p.1 p.2)
      (Finset.mem_univ (i, j))) (le_max_right _ _)) hn
  rw [squareTorusPatternTerm_eq n w τ (isUnit_det_seamKasteleynMatrix_of_good w n τ hτ) b u o hou
    (hN₁ n hn₁)]
  set Af : Fin k → Fin k → ℂ := fun i j => taggedGreenSum w (n + 3) (seamTagOffset n τ.1)
    (seamTagOffset n τ.2) ((u j).1 - (b i).1, (b i).2 - (u j).2) with hAf
  have hdist : dist Af A₀ < η :=
    (dist_pi_lt_iff hη).mpr fun i => (dist_pi_lt_iff hη).mpr fun j => by
      rw [dist_eq_norm]
      exact hN i j n (hnij i j) τ hτ
  have h := hηA hdist
  rw [dist_eq_norm] at h
  exact h

/-- **Step (3).** For every liquid weight, the reweighted probability of every pattern cylinder
(bad seam discarded) converges to the determinantal value. -/
theorem reweightedPatternLimit_holds (w : LiquidHoneycombWeights) : ReweightedPatternLimit w :=
  reweightedPatternLimit_of_uniformGoodSeamPatternTermLimit w
    (uniformGoodSeamPatternTermLimit_holds w)

end TiltedIsing.Impl.Dimers

end
