-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyData
import Mathlib.Tactic

/-! # Exact covariance contractions for the actual family patch matrix

§5.3 [`sec:first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. These identities connect the
family Gram forms to the finite original Kasteleyn patch matrix.
-/

@[expose] public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

theorem firstStepFamily_character_integrable (f : ℝ × ℝ → ℂ)
    (hf : Integrable f fatPatternMomentumMeasure) (x : ℤ × ℤ) :
    Integrable (fun k => f k * correctGramCharacter x k)
      fatPatternMomentumMeasure := by
  apply hf.mul_bdd
    (show AEStronglyMeasurable (correctGramCharacter x) fatPatternMomentumMeasure from by
      fun_prop [correctGramCharacter])
  exact Filter.Eventually.of_forall (fun k => (correctGramCharacter_norm x k).le)

/-- The actual three-neighbor sum of fast contractions is `K g₀`,
and hence the identity minus the Fourier cutoff kernel. -/
theorem firstStepFamily_neighbor_contraction (w : LiquidHoneycombWeights)
    (f : ℝ × ℝ → ℂ) (hf : Integrable f fatPatternMomentumMeasure)
    (x y : ℤ × ℤ) :
    (∑ r : Fin 3, (fatPatternSymbolWeight w r : ℂ) *
      normalizedFourierInverse f (fatPatternSymbolNeighbor x r - y)) =
      normalizedFourierInverse (fun k => kasteleynSymbol w k * f k) (x-y) := by
  let o : Fin 3 → ℤ × ℤ := ![(0,0),(1,0),(0,1)]
  have hneighbor (r : Fin 3) : fatPatternSymbolNeighbor x r - y = (x - y) + o r := by
    fin_cases r <;> simp [fatPatternSymbolNeighbor, o] <;> abel
  have hphase (r : Fin 3) (k : ℝ × ℝ) :
      correctGramCharacter (fatPatternSymbolNeighbor x r - y) k =
        correctGramCharacter (x - y) k * correctGramCharacter (o r) k := by
    rw [hneighbor, selectedPatchCharacter_add]
  have hlinear (r : Fin 3) :
      (fatPatternSymbolWeight w r : ℂ) *
        normalizedFourierInverse f (fatPatternSymbolNeighbor x r - y) =
      ∫ k, (fatPatternSymbolWeight w r : ℂ) *
        (f k *
          correctGramCharacter (fatPatternSymbolNeighbor x r - y) k)
        ∂fatPatternMomentumMeasure := by
    rw [normalizedFourierInverse_eq_momentumIntegral,
      integral_const_mul]
    rfl
  have hsum : (∑ r : Fin 3, (fatPatternSymbolWeight w r : ℂ) *
      normalizedFourierInverse f (fatPatternSymbolNeighbor x r - y)) =
      normalizedFourierInverse (fun k => kasteleynSymbol w k * f k) (x-y) := by
    simp_rw [hlinear]
    rw [← integral_finsetSum _ (fun r _ =>
      (firstStepFamily_character_integrable f hf _).const_mul _)]
    rw [normalizedFourierInverse_eq_momentumIntegral]
    apply integral_congr_ae
    filter_upwards [] with k
    simp_rw [hphase]
    have hs := selectedPatchCharacter_symbol w k
    change (∑ r : Fin 3, _ * (_ * (_ * _))) = _
    calc
      _ = (∑ r : Fin 3, (fatPatternSymbolWeight w r : ℂ) *
          correctGramCharacter (o r) k) *
          f k * correctGramCharacter (x - y) k := by
        simp_rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = _ := by rw [hs]; rfl
  exact hsum

theorem firstStepFamilyPatch_interior_contraction {n t : ℕ}
    (S : SelectedPatchSupport n t) {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι)
    (i : Fin n) (hi : S.IsWhiteInterior i) (y : ℤ × ℤ) :
    (∑ j, selectedPatchMatrix S D.weights j i *
      D.covariance.kernel member
        (selectedPatchFourierCoord (-S.black j)-y)) =
      D.covariance.interior member (selectedPatchFourierCoord (-S.white i)-y) := by
  rw [firstIntegrationPatch_column_action S D.weights i
    (fun x => D.covariance.kernel member (selectedPatchFourierCoord x-y)) hi.1]
  simp_rw [if_pos (hi.2 _)]
  have hn (x : HexCoord) (r : Fin 3) :
      selectedPatchFourierCoord (honeycombNeighborCoord x r) =
        fatPatternSymbolNeighbor (selectedPatchFourierCoord x) r.rev := by
    fin_cases r <;> simp [selectedPatchFourierCoord,honeycombNeighborCoord,
      fatPatternSymbolNeighbor,Fin.rev] <;> try abel
  have hw (x : HexCoord) (r : Fin 3) :
      planeEdgeWeight D.weights x (honeycombNeighborCoord x r) =
        fatPatternSymbolWeight D.weights r.rev := by
    rw [planeEdgeWeight_neighbor]
    fin_cases r <;> simp [fatPatternSymbolWeight,planeOrientationWeight,Fin.rev]
  simp_rw [hn,hw]
  have h := firstStepFamily_neighbor_contraction D.weights (D.covariance.multiplier member)
    (D.covariance.multiplier_integrable member)
    (selectedPatchFourierCoord (S.dual.black i)) y
  change _ = normalizedFourierInverse
    (fun k => D.covariance.symbol k * D.covariance.multiplier member k) _
  rw [D.symbol_eq]
  change (∑ r : Fin 3, _) = _
  norm_num [Fin.sum_univ_three,Fin.rev,SelectedPatchSupport.dual,
    FirstStepFamilyCovariance.kernel] at h ⊢
  linear_combination h

theorem firstStepFamilyPatchForm_covariance {n t : ℕ}
    (S : SelectedPatchSupport n t) {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι)
    (i : Fin n) (y : ℤ × ℤ) :
    firstStepFamilyCovariance D.covariance D.weights member (firstNodePatchForm S D.weights i) y =
      ∑ j, selectedPatchMatrix S D.weights j i *
        D.covariance.kernel member (selectedPatchFourierCoord (-S.black j)-y) := by
  by_cases hi : S.IsWhiteInterior i
  · rw [firstNodePatchForm, if_pos hi, firstStepFamilyCovariance,
      firstStepFamilyPatch_interior_contraction S D member i hi y]
    have hi' : S.patch i ≠ none := hi.1
    simp only [firstBalanceBlackCentre, if_neg hi']
  by_cases hp : S.patch i = none
  · rw [firstNodePatchForm, if_neg hi, if_pos hp, firstStepFamilyCovariance,
      firstIntegrationPatch_column_complement S D.weights i _ hp]
    simp [firstBalanceBlackCentre, hp]
  rw [firstNodePatchForm, if_neg hi, if_neg hp, firstStepFamilyCovariance]
  rw [firstIntegrationPatch_column_action S D.weights i
    (fun z => D.covariance.kernel member (selectedPatchFourierCoord z-y)) hp]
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

end TiltedIsing.Impl.RG

/-!
## HELPER Statement — `firstStepFamilyPatchForm_covariance`

Verbatim Lean statement:

```lean
theorem firstStepFamilyPatchForm_covariance {n t : ℕ}
    (S : SelectedPatchSupport n t) {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι)
    (i : Fin n) (y : ℤ × ℤ) :
    firstStepFamilyCovariance D.covariance D.weights member (firstNodePatchForm S D.weights i) y =
      ∑ j, selectedPatchMatrix S D.weights j i *
        D.covariance.kernel member (selectedPatchFourierCoord (-S.black j)-y)
```

* This is an internal family helper, not `#moving-cutoff-first-step`.
* the proof of Lemma 5.27 [`lem:moving-first-integration`]: cutoff-dependent covariance, external-leg, and common-envelope data
  are represented by the numerical class records and their actual kernels.
* Family members (`member`) occur after the numerical constants. Gram vectors may
  vary with the member; numerical bounds do not.
* No literature input is introduced by this helper.
-/
