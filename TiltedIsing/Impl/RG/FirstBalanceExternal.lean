-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationExternalNode
public import TiltedIsing.Impl.RG.FirstIntegrationFastContractions
import Mathlib.Tactic

/-! # External costs of the actual patch columns

Infrastructure for Step 2 of the proof of Proposition 5.12 [`st:first-balance`]. Each kernel below
is the actual transpose patch matrix applied to ordinary black external
fields, recentered at its own vertex. Interior columns give precisely
the `μ ζ_d` kernel. Arbitrary boundary columns retain at most three shifts.
-/

@[expose] public section
open Classical
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- The centre of a transformed black occurrence. The identity complement
retains its original black centre; a patch column is centred at its white
index, whose three adjacent black fields form that column. -/
def firstBalanceBlackCentre {n t : ℕ} (S : SelectedPatchSupport n t) (i : Fin n) :
    ℤ × ℤ :=
  if S.patch i = none then selectedPatchFourierCoord (-S.black i)
  else selectedPatchFourierCoord (-S.white i)

/-- The actual external convolution of a transformed black form, in its
centred displacement coordinate. Step 1 of the proof of Proposition 5.12 [`st:first-external`]; Step 2 of the proof of Proposition 5.12 [`st:first-balance`]. -/
noncomputable def firstBalanceBlackKernel {n t : ℕ} (S : SelectedPatchSupport n t)
    (w : LiquidHoneycombWeights) (ζ : ℝ × ℝ → ℂ) (d : ℝ) (i : Fin n)
    (x : ℤ × ℤ) : ℂ :=
  ∑ j, selectedPatchMatrix S w j i * firstIntegrationExternalKernel w ζ d 0
    (selectedPatchFourierCoord (-S.black j)-(firstBalanceBlackCentre S i-x))

theorem firstBalanceBlackKernel_complement {n t : ℕ} (S : SelectedPatchSupport n t)
    (w : LiquidHoneycombWeights) (ζ : ℝ × ℝ → ℂ) (d : ℝ) (i : Fin n)
    (hi : S.patch i = none) (x : ℤ × ℤ) :
    firstBalanceBlackKernel S w ζ d i x = firstIntegrationExternalKernel w ζ d 0 x := by
  rw [firstBalanceBlackKernel, firstIntegrationPatch_column_complement S w i _ hi]
  simp [firstBalanceBlackCentre, hi]

/-- The actual three-neighbour expansion, with the correct reflection
between honeycomb and Fourier coordinates. -/
theorem firstBalanceBlackKernel_patch {n t : ℕ} (S : SelectedPatchSupport n t)
    (w : LiquidHoneycombWeights) (ζ : ℝ × ℝ → ℂ) (d : ℝ) (i : Fin n)
    (hi : S.patch i ≠ none) (x : ℤ × ℤ) :
    firstBalanceBlackKernel S w ζ d i x =
      ∑ r : Fin 3, if r ∈ selectedPatchDirections S.dual i then
        (planeEdgeWeight w (S.dual.black i)
          (honeycombNeighborCoord (S.dual.black i) r) : ℂ) *
            firstIntegrationExternalKernel w ζ d 0 (fatPatternSymbolNeighbor x r.rev)
        else 0 := by
  rw [firstBalanceBlackKernel, firstIntegrationPatch_column_action S w i
    (fun z => firstIntegrationExternalKernel w ζ d 0
      (selectedPatchFourierCoord z-(firstBalanceBlackCentre S i-x))) hi]
  apply Finset.sum_congr rfl
  intro r _
  simp only [selectedPatchDirections, Finset.mem_filter, Finset.mem_univ, true_and]
  congr 2
  congr 1
  fin_cases r <;>
    simp [firstBalanceBlackCentre, hi, selectedPatchFourierCoord,
      honeycombNeighborCoord, fatPatternSymbolNeighbor, Fin.rev, SelectedPatchSupport.dual] <;>
    ext <;> simp <;> omega

/-- Interior black external occurrences are exactly the existing
`μ ζ_d` kernel, rather than a separate small kernel by definition. -/
theorem firstBalanceBlackKernel_interior {n t : ℕ} (S : SelectedPatchSupport n t)
    (w : LiquidHoneycombWeights) {ζ : ℝ × ℝ → ℂ}
    (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (d : ℝ) (hd : 0 < d) (i : Fin n) (hi : S.IsWhiteInterior i) (x : ℤ × ℤ) :
    firstBalanceBlackKernel S w ζ d i x = firstIntegrationExternalKernel w ζ d 1 x := by
  rw [firstBalanceBlackKernel_patch S w ζ d i hi.1]
  have hmem (r : Fin 3) : r ∈ selectedPatchDirections S.dual i := by
    simp only [selectedPatchDirections, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hi.2 r
  simp_rw [ite_eq_left (hmem _), planeEdgeWeight_neighbor]
  have h := firstIntegrationExternalKernel_neighbor w hζ hc d hd x
  norm_num [Fin.sum_univ_three, Fin.rev, fatPatternSymbolWeight] at h ⊢
  linear_combination h

/-- Quantitative preservation of the weighted norm by translation. -/
theorem firstBalance_weightedL1_shift {a : ℝ} (ha : 0 ≤ a)
    {f : ℤ × ℤ → ℂ}
    (hf : Summable (fun x => firstIntegrationSpatialWeight a x*‖f x‖)) (b : ℤ × ℤ) :
    firstIntegrationExternalWeightedL1 a (fun x => f (x+b)) ≤
      firstIntegrationSpatialWeight a (-b)*firstIntegrationExternalWeightedL1 a f := by
  have hs := firstIntegration_weightedSummable_shift ha hf b
  have ht := (hf.comp_injective (show Function.Injective (fun x : ℤ × ℤ => x+b) from
    fun _ _ h => add_right_cancel h)).mul_left (firstIntegrationSpatialWeight a (-b))
  have he := hs.tsum_le_tsum (fun x => ?_) ht
  · change (∑' x, firstIntegrationSpatialWeight a x*‖f (x+b)‖) ≤ _
    apply he.trans_eq
    rw [tsum_mul_left]
    exact congrArg (fun z => firstIntegrationSpatialWeight a (-b)*z)
      ((Equiv.addRight b).tsum_eq (fun x => firstIntegrationSpatialWeight a x*‖f x‖))
  · have hw := firstIntegrationSpatialWeight_add_le a ha (x+b) (-b)
    simp only [add_neg_cancel_right] at hw
    calc
      _ ≤ (firstIntegrationSpatialWeight a (x+b)*firstIntegrationSpatialWeight a (-b))*‖f (x+b)‖ :=
        mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ = _ := by dsimp only [Function.comp_def]; ring

/-- The common absolute neighbour envelope for any actual patch column. -/
theorem firstBalanceBlackKernel_norm_le {n t : ℕ} (S : SelectedPatchSupport n t)
    (w : LiquidHoneycombWeights) (ζ : ℝ × ℝ → ℂ) (d : ℝ) (i : Fin n) (x : ℤ × ℤ) :
    ‖firstBalanceBlackKernel S w ζ d i x‖ ≤
      ∑ r : Fin 3, ‖firstIntegrationExternalKernel w ζ d 0 (fatPatternSymbolNeighbor x r)‖ := by
  by_cases hi : S.patch i = none
  · rw [firstBalanceBlackKernel_complement S w ζ d i hi]
    have h := Finset.single_le_sum (fun (r : Fin 3) _ =>
      norm_nonneg (firstIntegrationExternalKernel w ζ d 0 (fatPatternSymbolNeighbor x r)))
        (Finset.mem_univ (0 : Fin 3))
    simpa [fatPatternSymbolNeighbor] using h
  rw [firstBalanceBlackKernel_patch S w ζ d i hi]
  have hb : ‖∑ r : Fin 3, if r ∈ selectedPatchDirections S.dual i then
      (planeEdgeWeight w (S.dual.black i)
        (honeycombNeighborCoord (S.dual.black i) r) : ℂ) *
          firstIntegrationExternalKernel w ζ d 0 (fatPatternSymbolNeighbor x r.rev) else 0‖ ≤
        ∑ r : Fin 3, ‖firstIntegrationExternalKernel w ζ d 0 (fatPatternSymbolNeighbor x r.rev)‖ := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro r _
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (selectedPatch_edgeWeight_bounds w _ r).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (selectedPatch_edgeWeight_bounds w _ r).2
    · simp
  apply hb.trans_eq
  norm_num [Fin.sum_univ_three, Fin.rev]
  ring

end TiltedIsing.Impl.RG
