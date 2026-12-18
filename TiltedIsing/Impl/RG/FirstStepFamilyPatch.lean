-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyData
public import TiltedIsing.Impl.RG.FirstBalanceCosts
import Mathlib.Tactic

/-! # Actual external patch columns for a family

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. The patch matrix remains the original Kasteleyn
matrix; only its external kernel is generalized.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- The actual external convolution of a transformed black form, in its
centred displacement coordinate. Step 1 of the proof of Proposition 5.12 [`st:first-external`]; Step 2 of the proof of Proposition 5.12 [`st:first-balance`]. -/
noncomputable def firstStepFamilyBlackKernel {n t : ℕ} (S : SelectedPatchSupport n t)
    (w : LiquidHoneycombWeights) (f : ℤ × ℤ → ℂ) (i : Fin n)
    (x : ℤ × ℤ) : ℂ :=
  ∑ j, selectedPatchMatrix S w j i * f
    (selectedPatchFourierCoord (-S.black j)-(firstBalanceBlackCentre S i-x))

theorem firstStepFamilyBlackKernel_complement {n t : ℕ} (S : SelectedPatchSupport n t)
    (w : LiquidHoneycombWeights) (f : ℤ × ℤ → ℂ) (i : Fin n)
    (hi : S.patch i = none) (x : ℤ × ℤ) :
    firstStepFamilyBlackKernel S w f i x = f x := by
  rw [firstStepFamilyBlackKernel, firstIntegrationPatch_column_complement S w i _ hi]
  simp [firstBalanceBlackCentre, hi]

/-- The actual three-neighbour expansion, with the correct reflection
between honeycomb and Fourier coordinates. -/
theorem firstStepFamilyBlackKernel_patch {n t : ℕ} (S : SelectedPatchSupport n t)
    (w : LiquidHoneycombWeights) (f : ℤ × ℤ → ℂ) (i : Fin n)
    (hi : S.patch i ≠ none) (x : ℤ × ℤ) :
    firstStepFamilyBlackKernel S w f i x =
      ∑ r : Fin 3, if r ∈ selectedPatchDirections S.dual i then
        (planeEdgeWeight w (S.dual.black i)
          (honeycombNeighborCoord (S.dual.black i) r) : ℂ) *
            f (fatPatternSymbolNeighbor x r.rev)
        else 0 := by
  rw [firstStepFamilyBlackKernel, firstIntegrationPatch_column_action S w i
    (fun z => f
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

/-- The common absolute neighbour envelope for any actual patch column. -/
theorem firstStepFamilyBlackKernel_norm_le {n t : ℕ} (S : SelectedPatchSupport n t)
    (w : LiquidHoneycombWeights) (f : ℤ × ℤ → ℂ) (i : Fin n) (x : ℤ × ℤ) :
    ‖firstStepFamilyBlackKernel S w f i x‖ ≤
      ∑ r : Fin 3, ‖f (fatPatternSymbolNeighbor x r)‖ := by
  by_cases hi : S.patch i = none
  · rw [firstStepFamilyBlackKernel_complement S w f i hi]
    have h := Finset.single_le_sum (fun (r : Fin 3) _ =>
      norm_nonneg (f (fatPatternSymbolNeighbor x r)))
        (Finset.mem_univ (0 : Fin 3))
    simpa [fatPatternSymbolNeighbor] using h
  rw [firstStepFamilyBlackKernel_patch S w f i hi]
  have hb : ‖∑ r : Fin 3, if r ∈ selectedPatchDirections S.dual i then
      (planeEdgeWeight w (S.dual.black i)
        (honeycombNeighborCoord (S.dual.black i) r) : ℂ) *
          f (fatPatternSymbolNeighbor x r.rev) else 0‖ ≤
        ∑ r : Fin 3, ‖f (fatPatternSymbolNeighbor x r.rev)‖ := by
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

/-- Weighted cost of a general patch column, before balancing colours. -/
theorem firstStepFamilyBlackKernel_weightedL1_le {n t : ℕ} (S : SelectedPatchSupport n t)
    (w : LiquidHoneycombWeights) (f : ℤ × ℤ → ℂ) (i : Fin n)
    (a : ℝ) (ha : 0 ≤ a)
    (hf : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖f x‖)) :
    Summable (fun x => firstIntegrationSpatialWeight a x*‖firstStepFamilyBlackKernel S w f i x‖) ∧
    firstIntegrationExternalWeightedL1 a (firstStepFamilyBlackKernel S w f i) ≤
      3*Real.exp a*firstIntegrationExternalWeightedL1 a (f) := by
  let o : Fin 3 → ℤ × ℤ := ![(0,0),(1,0),(0,1)]
  have ho (r : Fin 3) (x : ℤ × ℤ) : fatPatternSymbolNeighbor x r = x+o r := by
    fin_cases r <;> simp [fatPatternSymbolNeighbor,o]
  have hs (r : Fin 3) : Summable (fun x => firstIntegrationSpatialWeight a x*‖f (x+o r)‖) :=
    firstIntegration_weightedSummable_shift ha hf (o r)
  have hsum : Summable (fun x => ∑ r : Fin 3, firstIntegrationSpatialWeight a x*‖f (x+o r)‖) :=
    summable_sum (fun r _ => hs r)
  have hdom (x : ℤ × ℤ) : firstIntegrationSpatialWeight a x*‖firstStepFamilyBlackKernel S w f i x‖ ≤
      ∑ r : Fin 3, firstIntegrationSpatialWeight a x*‖f (x+o r)‖ := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by unfold firstIntegrationSpatialWeight; positivity)
    simpa only [ho] using firstStepFamilyBlackKernel_norm_le S w f i x
  have hactual := hsum.of_nonneg_of_le (fun x => by
    unfold firstIntegrationSpatialWeight; positivity) hdom
  refine ⟨hactual,(hactual.tsum_le_tsum hdom hsum).trans ?_⟩
  rw [Summable.tsum_finsetSum (fun r _ => hs r)]
  calc
    _ ≤ ∑ r : Fin 3, Real.exp a*firstIntegrationExternalWeightedL1 a f := by
      apply Finset.sum_le_sum
      intro r _
      apply (firstBalance_weightedL1_shift ha hf (o r)).trans
      apply mul_le_mul_of_nonneg_right _ (tsum_nonneg fun x => by
        unfold firstIntegrationSpatialWeight; positivity)
      fin_cases r <;> simp [o,firstIntegrationSpatialWeight,momentumNorm]
      exact ha
    _ = _ := by simp [mul_assoc]

/-- Interior columns are the full bare-symbol transform, uniformly in the
family member. This is an identity of actual kernels. -/
theorem firstStepFamilyBlackKernel_interior {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) {n t : ℕ}
    (S : SelectedPatchSupport n t) (i : Fin n) (hi : S.IsWhiteInterior i) (x : ℤ × ℤ) :
    firstStepFamilyBlackKernel S D.weights (D.externalKernel member) i x =
      D.externalInterior member x := by
  rw [firstStepFamilyBlackKernel_patch S D.weights (D.externalKernel member) i hi.1]
  have hmem (r : Fin 3) : r ∈ selectedPatchDirections S.dual i := by
    simp only [selectedPatchDirections, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hi.2 r
  simp_rw [ite_eq_left (hmem _), planeEdgeWeight_neighbor]
  have h := D.external_neighbor member x
  norm_num [Fin.sum_univ_three, Fin.rev, fatPatternSymbolWeight] at h ⊢
  linear_combination h

/-- A single explicit class constant bounds every transformed external
column, with the scale gain on interior columns. -/
theorem firstStepFamily_externalPatchCosts {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) :
    firstIntegrationExternalWeightedL1 C.externalExponent (D.externalKernel member) ≤
      3 * Real.exp C.externalExponent * C.externalMass ∧
    ∀ (n t : ℕ) (S : SelectedPatchSupport n t) (i : Fin n),
      firstIntegrationExternalWeightedL1 C.externalExponent
        (firstStepFamilyBlackKernel S D.weights (D.externalKernel member) i) ≤
          3 * Real.exp C.externalExponent * C.externalMass ∧
      (S.IsWhiteInterior i → firstIntegrationExternalWeightedL1 C.externalExponent
        (firstStepFamilyBlackKernel S D.weights (D.externalKernel member) i) ≤
          (3 * Real.exp C.externalExponent * C.externalMass) * C.scale) := by
  have he : 1 ≤ Real.exp C.externalExponent := Real.one_le_exp C.externalExponent_pos.le
  have hC : C.externalMass ≤ 3 * Real.exp C.externalExponent * C.externalMass := by
    nlinarith [C.externalMass_pos]
  refine ⟨(D.external_mass member).trans hC, ?_⟩
  intro n t S i
  refine ⟨?_, ?_⟩
  · exact (firstStepFamilyBlackKernel_weightedL1_le S D.weights (D.externalKernel member) i
      C.externalExponent C.externalExponent_pos.le (D.external_summable member)).2.trans
        (mul_le_mul_of_nonneg_left (D.external_mass member) (by positivity))
  · intro hi
    have heq : firstStepFamilyBlackKernel S D.weights (D.externalKernel member) i =
        D.externalInterior member := funext (firstStepFamilyBlackKernel_interior D member S i hi)
    rw [heq]
    exact (D.external_interior_mass member).trans (mul_le_mul_of_nonneg_right hC C.scale_pos.le)

end TiltedIsing.Impl.RG

/-!
## HELPER Statement — `firstStepFamily_externalPatchCosts`

Verbatim Lean statement:

```lean
theorem firstStepFamily_externalPatchCosts {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) :
    firstIntegrationExternalWeightedL1 C.externalExponent (D.externalKernel member) ≤
      3 * Real.exp C.externalExponent * C.externalMass ∧
    ∀ (n t : ℕ) (S : SelectedPatchSupport n t) (i : Fin n),
      firstIntegrationExternalWeightedL1 C.externalExponent
        (firstStepFamilyBlackKernel S D.weights (D.externalKernel member) i) ≤
          3 * Real.exp C.externalExponent * C.externalMass ∧
      (S.IsWhiteInterior i → firstIntegrationExternalWeightedL1 C.externalExponent
        (firstStepFamilyBlackKernel S D.weights (D.externalKernel member) i) ≤
          (3 * Real.exp C.externalExponent * C.externalMass) * C.scale)
```

* This is an internal family helper, not `#moving-cutoff-first-step`.
* the proof of Lemma 5.27 [`lem:moving-first-integration`]: cutoff-dependent covariance, external-leg, and common-envelope data
  are represented by the numerical class records and their actual kernels.
* Family members (`member`) occur after the numerical constants. Gram vectors may
  vary with the member; numerical bounds do not.
* No literature input is introduced by this helper.
-/
