-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CorrectGramNode
public import TiltedIsing.Impl.RG.FirstBalanceCosts
public import TiltedIsing.Impl.RG.FirstNodeEnvelope
import Mathlib.Tactic

/-! # Actual patch columns in the node Gram bound

Step 3 of the proof of Proposition 5.12 [`st:first-node`]. The forms below represent the
transpose of the selected patch matrix, not independent model forms.
-/

@[expose] public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- A retained neighbour of a patch column has coefficient at most one.
Directions are reversed by the honeycomb/Fourier coordinate conversion. -/
noncomputable def firstNodePatchCoefficient {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (i : Fin n) (r : Fin 3) : ℂ :=
  if r.rev ∈ selectedPatchDirections S.dual i then
    (planeEdgeWeight w (S.dual.black i)
      (honeycombNeighborCoord (S.dual.black i) r.rev) : ℂ) else 0

theorem firstNodePatchCoefficient_norm_le {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (i : Fin n) (r : Fin 3) : ‖firstNodePatchCoefficient S w i r‖ ≤ 1 := by
  unfold firstNodePatchCoefficient
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (selectedPatch_edgeWeight_bounds w _ r.rev).1]
    exact (selectedPatch_edgeWeight_bounds w _ r.rev).2
  · simp

/-- The actual transformed black occurrence: identity complement,
full interior Kasteleyn row, or retained three-neighbour combination.
Step 3 of the proof of Proposition 5.12 [`st:first-node`]. -/
noncomputable def firstNodePatchForm {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) (i : Fin n) :
    CorrectGramBlackForm :=
  if S.IsWhiteInterior i then .interior (firstBalanceBlackCentre S i)
  else if S.patch i = none then .ordinary (firstBalanceBlackCentre S i)
  else .combination (fun r => fatPatternSymbolNeighbor (firstBalanceBlackCentre S i) r)
    (firstNodePatchCoefficient S w i) (firstNodePatchCoefficient_norm_le S w i)

/-- The patch forms contract with the actual cutoff covariance as the
transpose of the actual selected matrix requires. -/
theorem firstNodePatchForm_covariance {n t : ℕ}
    (S : SelectedPatchSupport n t) (D : FirstIntegrationCutoff)
    (i : Fin n) (y : ℤ × ℤ) :
    correctGramCovariance D (firstNodePatchForm S D.weights i) y =
      ∑ j, selectedPatchMatrix S D.weights j i *
        firstIntegrationFastKernel D (selectedPatchFourierCoord (-S.black j)-y) := by
  by_cases hi : S.IsWhiteInterior i
  · rw [firstNodePatchForm, if_pos hi, correctGramCovariance,
      firstIntegrationPatch_interior_fast_contraction S D i hi y]
    have hi' : S.patch i ≠ none := hi.1
    simp only [firstBalanceBlackCentre, if_neg hi']
    exact correctFastCovariance_kernel D _ y
  by_cases hp : S.patch i = none
  · rw [firstNodePatchForm, if_neg hi, if_pos hp, correctGramCovariance,
      firstIntegrationPatch_column_complement S D.weights i _ hp]
    simp [firstBalanceBlackCentre, hp]
  rw [firstNodePatchForm, if_neg hi, if_neg hp, correctGramCovariance]
  rw [firstIntegrationPatch_column_action S D.weights i
    (fun z => firstIntegrationFastKernel D (selectedPatchFourierCoord z-y)) hp]
  have hn (x : HexCoord) (r : Fin 3) :
      selectedPatchFourierCoord (honeycombNeighborCoord x r) =
        fatPatternSymbolNeighbor (selectedPatchFourierCoord x) r.rev := by
    fin_cases r <;> simp [selectedPatchFourierCoord, honeycombNeighborCoord,
      fatPatternSymbolNeighbor, Fin.rev] <;> try abel
  have hshift (x : ℤ × ℤ) (r : Fin 3) :
      fatPatternSymbolNeighbor x r-y = fatPatternSymbolNeighbor (x-y) r := by
    fin_cases r <;> simp [fatPatternSymbolNeighbor] <;> abel
  simp_rw [hn]
  simp only [firstNodePatchCoefficient, firstBalanceBlackCentre, hp, ↓reduceIte,
    selectedPatchDirections, Finset.mem_filter, Finset.mem_univ, true_and,
    ite_mul, zero_mul]
  norm_num [Fin.sum_univ_three, Fin.rev, SelectedPatchSupport.dual]
  abel

/-- Interior occurrences have the unit black Gram bound; only the
complement of the interior pays the large `C/u` cost. -/
theorem firstNodePatchForm_gram_bound {n t : ℕ}
    (S : SelectedPatchSupport n t) (D : FirstIntegrationCutoff)
    (C u : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (h : CorrectGramRepresentation D C u W B) (i : Fin n) :
    ‖B (firstNodePatchForm S D.weights i)‖ ≤
      if S.IsWhiteInterior i then 1 else C/u := by
  apply (h.2.2 _).trans_eq
  unfold firstNodePatchForm
  split_ifs <;> rfl

/-- An occurrence's actual external cost, including the prescribed field
degree weight `c` and the balancing factor (Step 3 of the proof of Proposition 5.12 [`st:first-node`]). -/
noncomputable def firstNodeWhiteExternalCost
    (w : LiquidHoneycombWeights) (ζ : ℝ × ℝ → ℂ) (d a c : ℝ) : ℝ :=
  c*firstIntegrationExternalWeightedL1 a
    (firstIntegrationExternalKernel w ζ (2*d) 0)*Real.sqrt d

/-- Weighted cost of the actual patch column after colour balancing. -/
noncomputable def firstNodeBlackExternalCost {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d a c : ℝ) (i : Fin n) : ℝ :=
  c*firstIntegrationExternalWeightedL1 a (firstBalanceBlackKernel S w ζ (2*d) i)/Real.sqrt d

theorem firstNodeWhiteExternalCost_nonneg
    (w : LiquidHoneycombWeights) (ζ : ℝ × ℝ → ℂ) (d a c : ℝ) (hc : 0 ≤ c) :
    0 ≤ firstNodeWhiteExternalCost w ζ d a c := by
  unfold firstNodeWhiteExternalCost firstIntegrationExternalWeightedL1
  exact mul_nonneg (mul_nonneg hc (tsum_nonneg fun x => by
    unfold firstIntegrationSpatialWeight; positivity)) (Real.sqrt_nonneg d)

theorem firstNodeBlackExternalCost_nonneg {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d a c : ℝ) (hc : 0 ≤ c) (i : Fin n) :
    0 ≤ firstNodeBlackExternalCost S w ζ d a c i := by
  unfold firstNodeBlackExternalCost firstIntegrationExternalWeightedL1
  exact div_nonneg (mul_nonneg hc (tsum_nonneg fun x => by
    unfold firstIntegrationSpatialWeight; positivity)) (Real.sqrt_nonneg d)

end TiltedIsing.Impl.RG
