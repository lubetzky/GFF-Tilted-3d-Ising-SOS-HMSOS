-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumPositiveMarkedChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelSlices

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchJetWeight
import Mathlib.Tactic

/-! # Complete covariance marks at a rooted vacuum label -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

open Item5BranchPlacementLabel

/-- At a fixed relative child tuple, sum the actual covariance-marked rows over
the free pivots and both kinds of covariance marks. A single array for each
child works for all marks. The incoming jet powers cancel against the
contracted slots, and each displaced child pays a single radius factor. -/
theorem sum_weightedVacuumCovariance_le_of_childBounds {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrescribedExpansion D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (c : Fin (r + 1) → Item5InputComponent)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
    {κ τ b c₁ cΓ M changeCost U activity : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hX : D.item5ShellControl j (X.oldPair j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hXY : X.RelativePairing Y j ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M changeCost)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hd : 0 ≤ changeCost) (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hU : 1 ≤ U)
    (hUX : ‖1 + (X.history j).2‖ ≤ U) (hUY : ‖1 + (Y.history j).2‖ ≤ U)
    (hact : ‖1 + (Y.history j).2‖ * changeCost + ‖(Y.history j).2 - (X.history j).2‖ ≤ activity)
    (A B : Bool → Fin (r + 1) → ENNReal) :
    let old := X.toPrimitive.replaceBefore Y.toPrimitive j
    let new := X.toPrimitive.replaceBefore Y.toPrimitive (j + 1)
    let P := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let pairs := vacuumPairs d
    let K := Fin h.1.val.toList.length ⊕
      (Fin (pairs - h.1.val.toList.length) × Fin (pairs - h.1.val.toList.length))
    let v (x : P) (k : K) : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inr k⟩, z, x⟩
    let out (x : P) (k : K) := (item5VacuumRootedLabelEquiv d u).symm (v x k)
    let s := infraredScale D.shell j
    let L := parentOrientations old j d owner z c
    let g i := b ^ (d.family.words i).length / ((d.family.words i).length).factorial *
      s ^ (-engineeringDimension (d.family.words i).length (item5AllocationSlots owner i).length)
    let radius i := ENNReal.ofReal ((L i).elim 1 (fun _ => M * s))
    let keep (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ p ∈ ts, p ∈ tags
    (∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ flag i x k, let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
      childRequestWeight S b s * childMass old new j d u (v x k) F κ τ i (keep flag) ≤ A flag i) →
    (∀ flag i, radius i * A flag i ≤ B flag i) →
    (∑' x, ∑ k, Item5Observation.weightedVacuumRow old new j F κ τ tag tags
        (item5VacuumPinnedWord (out x k).1) ⟨⟨r, d⟩, (out x k).2⟩) ≤
      (‖parentNormalizer d owner‖ₑ *
        ENNReal.ofReal (activity * ((r : ℝ) + (pairs - r : ℕ) ^ 2) *
          ((U * (c₁ / s)) ^ r * (U * (cΓ * s)) ^ (pairs - r))) *
        ∏ i, (ENNReal.ofReal (g i))⁻¹) *
        (if tag then ∑ p, ∏ i, B (i == p) i else ∏ i, B false i) := by
  intro old new P pairs K v out s L g radius keep hc hchild hcharge
  let E i := childRequestWeight
    (item5RootedBranchChildRequest d.family d.vacuumPivot owner 0 z ⟨0, rfl⟩ i) b s
  let α i := (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) i).1
  let n := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i l => jetKernelOneStepColorRepresentative (d.color i l))) .external
  let black (i : Fin pairs) := Fin.castAdd n (Fin.castAdd pairs i)
  let white (i : Fin pairs) := Fin.castAdd n (Fin.natAdd pairs i)
  let J := jetWordOrder (α ∘ black) + jetWordOrder (α ∘ white)
  let G := activity * ((r : ℝ) + (pairs - r : ℕ) ^ 2) *
    ((U * (c₁ / s)) ^ r * (U * (cΓ * s)) ^ (pairs - r))
  let Prod (C : Bool → Fin (r + 1) → ENNReal) :=
    if tag then ∑ p, ∏ i, C (i == p) i else ∏ i, C false i
  let row (x : P) (k : K) := Item5Observation.weightedVacuumRow old new j F κ τ tag tags
    (item5VacuumPinnedWord (out x k).1) ⟨⟨r, d⟩, (out x k).2⟩
  have hE (x : P) (i : Fin (r + 1)) :
      childRequestWeight (item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i) b s =
        E i := by
    simp only [E, childRequestWeight, item5RootedBranchChildRequest,
      Item5RemainderSlot.translateSources, List.length_map]
  have hchild' flag (i : Fin (r + 1)) (x : P) (k : K) :
      E i * childMass old new j d u (v x k) F κ τ i (keep flag) ≤ A flag i := by
    rw [← hE x i]
    exact hchild flag i x k
  have hrow (x : P) (k : K) :
      (∏ i, E i) * row x k ≤ parentMass old new j d u (v x k) (κ + τ) * Prod A := by
    unfold row
    rw [weightedVacuumRow_eq_parentMass_mul_childMass old new j d u (v x k) F κ τ tag tags]
    dsimp only
    rw [ite_eq_left hc, mul_left_comm]
    apply mul_le_mul_right
    cases tag
    · simp only [Prod, Bool.false_eq_true, ite_false, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod fun i _ => by simpa only [keep, Bool.false_eq_true, false_implies]
        using (hchild' false i x k)
    · simp only [Prod, ite_true, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod fun i _ => by
        simpa only [keep, beq_iff_eq] using hchild' (i == p) i x k
  have hraw : (∏ i, E i) * (∑' x, ∑ k, row x k) ≤
      (∑' x, ∑ k : K, parentMass old new j d u (v x k) (κ + τ)) * Prod A := by
    simp only [← ENNReal.tsum_mul_left, Finset.mul_sum]
    rw [← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro x
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => hrow x k
  have hparent := parentMass_covariance_tsum_le_of_shell X Y j d owner h z c hc
    (add_nonneg hκ hτ) hX hY hXY hζX hζY hd h₁ hΓ hM hU hUX hUY hact u
  have hcost :
      ((∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (black i)) (α (black i))) *
        ∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (white i)) (α (white i))) =
      (∏ i, (L i).elim 1 (fun _ => M * s)) * s ^ J :=
    wickSineAxis_jetFactor_product L (M * s) s (α ∘ black) (α ∘ white)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hg (i) : 0 < g i := by unfold g; positivity
  have hR (i) : 0 ≤ (L i).elim 1 (fun _ => M * s) := by cases L i <;> simp [mul_nonneg hM hs.le]
  have hG : 0 ≤ G := by
    have hactivity := (add_nonneg (mul_nonneg (norm_nonneg _) hd) (norm_nonneg _)).trans hact
    unfold G
    positivity
  have hparent' : (∑' x, ∑ k : K, parentMass old new j d u (v x k) (κ + τ)) ≤
      ‖parentNormalizer d owner‖ₑ * ENNReal.ofReal G * ((∏ i, radius i) * ENNReal.ofReal (s ^ J)) := by
    change _ ≤ ‖parentNormalizer d owner‖ₑ * ENNReal.ofReal (G * _) at hparent
    rw [hcost, ENNReal.ofReal_mul hG, ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hR i),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => hR i), ← mul_assoc ‖parentNormalizer d owner‖ₑ] at hparent
    exact hparent
  have hcharged : (∏ i, radius i) * Prod A ≤ Prod B := by
    cases tag
    · simp only [Prod, Bool.false_eq_true, ite_false, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod fun i _ => hcharge false i
    · simp only [Prod, ite_true, Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod fun i _ => hcharge (i == p) i
  have hexternal : jetWordOrder (α ∘ Fin.natAdd (pairs + pairs)) = 0 := by
    let finiteExternal : IsEmpty (Fin n) := ⟨fun i => (Fin.cast d.vacuum i).elim0⟩
    unfold jetWordOrder
    exact Finset.sum_of_isEmpty _
  have hJ : (∑ i, jetWordOrder (α ∘ (d.family.words i).get)) = J := by
    rw [item5_ordinaryBranch_jetOrder d.family α, hexternal, add_zero]
    rfl
  have hdegree : (∏ i, E i) = (∏ i, ENNReal.ofReal (g i)) * ENNReal.ofReal (s ^ J) := by
    have he (i : Fin (r + 1)) :
        E i = ENNReal.ofReal (g i * s ^ jetWordOrder (α ∘ (d.family.words i).get)) := by
      have hl := relativeOccurrence_childLegs d.family d.vacuumPivot owner z i
      unfold E childRequestWeight
      simp only [item5RootedBranchChildRequest, Item5RemainderSlot.translateSources, List.length_map]
      exact congrArg (fun l => ENNReal.ofReal (g i * s ^ jetWordOrder l)) hl.symm
    simp_rw [he, ENNReal.ofReal_mul (hg _).le, Finset.prod_mul_distrib]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg hs.le _),
      Finset.prod_pow_eq_pow_sum, hJ]
  let inv := ∏ i, (ENNReal.ofReal (g i))⁻¹
  let jet := ENNReal.ofReal (s ^ J)
  have hinv : inv * (∏ i, ENNReal.ofReal (g i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr (hg i)).ne' ENNReal.ofReal_ne_top
  have hjet : jet⁻¹ * jet = 1 := ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (pow_pos hs _)).ne' ENNReal.ofReal_ne_top
  let C := ‖parentNormalizer d owner‖ₑ * ENNReal.ofReal G
  change (∑' x, ∑ k, row x k) ≤ C * inv * Prod B
  calc
    _ = (inv * jet⁻¹) * ((∏ i, E i) * (∑' x, ∑ k, row x k)) := by
      rw [hdegree, show inv * jet⁻¹ * ((∏ i, ENNReal.ofReal (g i)) * jet * _) =
        (inv * ∏ i, ENNReal.ofReal (g i)) * (jet⁻¹ * jet) * (∑' x, ∑ k, row x k) by ac_rfl,
        hinv, hjet, one_mul, one_mul]
    _ ≤ (inv * jet⁻¹) * (C * ((∏ i, radius i) * jet) * Prod A) :=
      mul_le_mul_right (hraw.trans (mul_le_mul_left hparent' _)) _
    _ = C * inv * ((∏ i, radius i) * Prod A) := by
      rw [show inv * jet⁻¹ * (C * ((∏ i, radius i) * jet) * Prod A) =
        (jet⁻¹ * jet) * (C * inv * ((∏ i, radius i) * Prod A)) by ac_rfl, hjet, one_mul]
    _ ≤ _ := mul_le_mul_right hcharged _

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
