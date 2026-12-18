-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCommonProfile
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

/-- All possible external kernels at a transformed column, together
with the ordinary external kernel (Step 2 of the proof of Proposition 5.12 [`st:first-balance`]). -/
abbrev FirstTreeExternalKernelType := Option (Finset (Fin 3))

/-- The actual finite-range kernel for a chosen subset of directions.
The reflection `r.rev` is the one in the selected-patch column formula. -/
noncomputable def firstTreeExternalKernelFamily (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d : ℝ) : FirstTreeExternalKernelType → (ℤ × ℤ) → ℂ
  | none => firstIntegrationExternalKernel w ζ d 0
  | some R => fun x => ∑ r : Fin 3, if r ∈ R then
      ((![w.c,w.b,w.a] r : ℝ) : ℂ)*
        firstIntegrationExternalKernel w ζ d 0 (fatPatternSymbolNeighbor x r.rev) else 0

/-- Each actual selected column is precisely a member of the fixed
nine-element family, even for exceptional columns or empty subsets. -/
theorem firstBalanceBlackKernel_mem_family {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d : ℝ) (i : Fin n) :
    ∃ j : FirstTreeExternalKernelType,
      firstBalanceBlackKernel S w ζ d i = firstTreeExternalKernelFamily w ζ d j := by
  by_cases hi : S.patch i = none
  · exact ⟨none,funext (firstBalanceBlackKernel_complement S w ζ d i hi)⟩
  · refine ⟨some (selectedPatchDirections S.dual i),?_⟩
    funext x
    rw [firstBalanceBlackKernel_patch S w ζ d i hi]
    simp only [firstTreeExternalKernelFamily,planeEdgeWeight_neighbor]

/-- Genuine weighted summability of every member follows from the
ordinary kernel and its three fixed translations. -/
theorem firstTreeExternalKernelFamily_summable (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d a : ℝ) (ha : 0 ≤ a)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖firstIntegrationExternalKernel w ζ d 0 x‖)) :
    ∀ j : FirstTreeExternalKernelType, Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖firstTreeExternalKernelFamily w ζ d j x‖) := by
  intro j
  cases j with
  | none => exact hs
  | some R =>
    let f := firstIntegrationExternalKernel w ζ d 0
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
    have hb : ‖firstTreeExternalKernelFamily w ζ d (some R) x‖ ≤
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
noncomputable def firstTreeExternalCommonProfile (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d a : ℝ) : (ℤ × ℤ) → ℝ :=
  firstTreeCommonProfile (fun j x => firstIntegrationSpatialWeight a x*
    ‖firstTreeExternalKernelFamily w ζ d j x‖)

/-- The common profile has uniformly bounded total mass, regardless
of cutoff radius or cancellation inside a restricted kernel. -/
theorem firstTreeExternalCommonProfile_bounds (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d a : ℝ) (ha : 0 ≤ a)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖firstIntegrationExternalKernel w ζ d 0 x‖)) :
    (∀ x, 0 ≤ firstTreeExternalCommonProfile w ζ d a x) ∧
    Summable (firstTreeExternalCommonProfile w ζ d a) ∧
    (∑' x, firstTreeExternalCommonProfile w ζ d a x) ≤ 9 := by
  have hnonneg (j : FirstTreeExternalKernelType) (x : ℤ × ℤ) :
      0 ≤ firstIntegrationSpatialWeight a x*‖firstTreeExternalKernelFamily w ζ d j x‖ := by
    unfold firstIntegrationSpatialWeight
    positivity
  have hsum := firstTreeExternalKernelFamily_summable w ζ d a ha hs
  refine ⟨firstTreeCommonProfile_nonneg _ hnonneg,
    firstTreeCommonProfile_summable _ hsum,?_⟩
  have hb := firstTreeCommonProfile_tsum_le _ hnonneg hsum
  simpa only [firstTreeExternalCommonProfile,Fintype.card_option,Fintype.card_finset,Fintype.card_fin,Nat.reducePow,
    Nat.reduceAdd,Nat.cast_ofNat] using hb

/-- Every actual black column retains its own weighted external norm
while using the same root profile as all other input patterns. -/
theorem firstBalanceBlackKernel_common_profile {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d a : ℝ) (ha : 0 ≤ a)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖firstIntegrationExternalKernel w ζ d 0 x‖)) (i : Fin n) (x : ℤ × ℤ) :
    firstIntegrationSpatialWeight a x*‖firstBalanceBlackKernel S w ζ d i x‖ ≤
      firstIntegrationExternalWeightedL1 a (firstBalanceBlackKernel S w ζ d i)*
        firstTreeExternalCommonProfile w ζ d a x := by
  obtain ⟨j,hj⟩ := firstBalanceBlackKernel_mem_family S w ζ d i
  rw [hj]
  exact firstTreeCommonProfile_dominates _ (fun j x => by
    unfold firstIntegrationSpatialWeight; positivity)
    (firstTreeExternalKernelFamily_summable w ζ d a ha hs) j x

end TiltedIsing.Impl.RG
