-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesExternalProfileFamily
public import TiltedIsing.Impl.RG.FirstStepFamilyPatch
public import TiltedIsing.Impl.RG.FirstBalanceCosts
public import TiltedIsing.Impl.RG.FirstTreesSpatialLegs
import Mathlib.Tactic

/-! # One common profile for every actual transformed external kernel

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. A selected column is either an ordinary kernel or
one of the eight subsets of its three honeycomb neighbors. The family
therefore remains fixed when all input patterns and patches are summed.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- The actual finite-range kernel for a chosen subset of directions.
The reflection `r.rev` is the one in the selected-patch column formula. -/
noncomputable def firstStepFamilyExternalKernelFamily (w : LiquidHoneycombWeights)
    (f : ℤ × ℤ → ℂ) : FirstTreeExternalKernelType → (ℤ × ℤ) → ℂ
  | none => f
  | some R => fun x => ∑ r : Fin 3, if r ∈ R then
      ((![w.c,w.b,w.a] r : ℝ) : ℂ)*
        f (fatPatternSymbolNeighbor x r.rev) else 0

/-- Each actual selected column is precisely a member of the fixed
nine-element family, even for exceptional columns or empty subsets. -/
theorem firstStepFamilyBlackKernel_mem_family {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (f : ℤ × ℤ → ℂ) (i : Fin n) :
    ∃ j : FirstTreeExternalKernelType,
      firstStepFamilyBlackKernel S w f i = firstStepFamilyExternalKernelFamily w f j := by
  by_cases hi : S.patch i = none
  · exact ⟨none,funext (firstStepFamilyBlackKernel_complement S w f i hi)⟩
  · refine ⟨some (selectedPatchDirections S.dual i),?_⟩
    funext x
    rw [firstStepFamilyBlackKernel_patch S w f i hi]
    simp only [firstStepFamilyExternalKernelFamily,planeEdgeWeight_neighbor]

/-- Genuine weighted summability of every member follows from the
ordinary kernel and its three fixed translations. -/
theorem firstStepFamilyExternalKernelFamily_summable (w : LiquidHoneycombWeights)
    (f : ℤ × ℤ → ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖f x‖)) :
    ∀ j : FirstTreeExternalKernelType, Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖firstStepFamilyExternalKernelFamily w f j x‖) := by
  intro j
  cases j with
  | none => exact hs
  | some R =>
    let o : Fin 3 → ℤ × ℤ := ![(0,0),(1,0),(0,1)]
    have ho (r : Fin 3) (x : ℤ × ℤ) : fatPatternSymbolNeighbor x r = x+o r := by
      fin_cases r <;> simp [fatPatternSymbolNeighbor,o]
    have hshift (r : Fin 3) : Summable (fun x =>
        ‖((![w.c,w.b,w.a] r : ℝ) : ℂ)‖*
          (firstIntegrationSpatialWeight a x*‖f (fatPatternSymbolNeighbor x r.rev)‖)) := by
      simp_rw [ho]
      exact (firstIntegration_weightedSummable_shift ha hs (o r.rev)).mul_left _
    have hsum := summable_sum (fun r (_ : r ∈ (Finset.univ : Finset (Fin 3))) => hshift r)
    apply hsum.of_nonneg_of_le (fun x => by
      unfold firstIntegrationSpatialWeight
      positivity)
    intro x
    have hb : ‖firstStepFamilyExternalKernelFamily w f (some R) x‖ ≤
        ∑ r : Fin 3, ‖((![w.c,w.b,w.a] r : ℝ) : ℂ)‖*
          ‖f (fatPatternSymbolNeighbor x r.rev)‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro r hr
      split_ifs
      · exact (norm_mul _ _).le
      · simp only [norm_zero]
        positivity
    have hm := mul_le_mul_of_nonneg_left hb
      (Real.exp_pos (a*Real.sqrt (momentumNorm ((x.1 : ℝ),(x.2 : ℝ))))).le
    simpa only [firstIntegrationSpatialWeight,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm] using hm

/-- A common marked-leg profile for all ordinary/restricted/exceptional
external occurrences, normalized by their actual summable budgets. -/
noncomputable def firstStepFamilyExternalCommonProfile (w : LiquidHoneycombWeights)
    (f : ℤ × ℤ → ℂ) (a : ℝ) : (ℤ × ℤ) → ℝ :=
  firstTreeCommonProfile (fun j x => firstIntegrationSpatialWeight a x*
    ‖firstStepFamilyExternalKernelFamily w f j x‖)

/-- The common profile has uniformly bounded total mass, regardless
of cutoff radius or cancellation inside a restricted kernel. -/
theorem firstStepFamilyExternalCommonProfile_bounds (w : LiquidHoneycombWeights)
    (f : ℤ × ℤ → ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖f x‖)) :
    (∀ x, 0 ≤ firstStepFamilyExternalCommonProfile w f a x) ∧
    Summable (firstStepFamilyExternalCommonProfile w f a) ∧
    (∑' x, firstStepFamilyExternalCommonProfile w f a x) ≤ 9 := by
  have hnonneg (j : FirstTreeExternalKernelType) (x : ℤ × ℤ) :
      0 ≤ firstIntegrationSpatialWeight a x*‖firstStepFamilyExternalKernelFamily w f j x‖ := by
    unfold firstIntegrationSpatialWeight
    positivity
  have hsum := firstStepFamilyExternalKernelFamily_summable w f a ha hs
  refine ⟨firstTreeCommonProfile_nonneg _ hnonneg,
    firstTreeCommonProfile_summable _ hsum,?_⟩
  have hb := firstTreeCommonProfile_tsum_le _ hnonneg hsum
  simpa only [firstStepFamilyExternalCommonProfile,Fintype.card_option,Fintype.card_finset,Fintype.card_fin,Nat.reducePow,
    Nat.reduceAdd,Nat.cast_ofNat] using hb

/-- Every actual black column retains its own weighted external norm
while using the same root profile as all other input patterns. -/
theorem firstStepFamilyBlackKernel_common_profile {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (f : ℤ × ℤ → ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖f x‖)) (i : Fin n) (x : ℤ × ℤ) :
    firstIntegrationSpatialWeight a x*‖firstStepFamilyBlackKernel S w f i x‖ ≤
      firstIntegrationExternalWeightedL1 a (firstStepFamilyBlackKernel S w f i)*
        firstStepFamilyExternalCommonProfile w f a x := by
  obtain ⟨j,hj⟩ := firstStepFamilyBlackKernel_mem_family S w f i
  rw [hj]
  exact firstTreeCommonProfile_dominates _ (fun j x => by
    unfold firstIntegrationSpatialWeight; positivity)
    (firstStepFamilyExternalKernelFamily_summable w f a ha hs) j x

end TiltedIsing.Impl.RG
