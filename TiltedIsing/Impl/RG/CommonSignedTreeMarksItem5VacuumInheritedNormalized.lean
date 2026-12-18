-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumPositiveMarkedChild

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedChannelSum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The inherited vacuum position sum on the original cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- Assemble the spatial sum of an actual inherited vacuum Wick history
at a fixed relative child tuple. The normalized child bounds are
independent of the free pivots. Each tagged summand restricts only
its own provider of the tag, whether or not that child is marked. -/
theorem tsum_weightedVacuumRow_inherited_mul_le_of_childBounds {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (c : Fin (r + 1) → Item5InputComponent) (k : Fin (r + 1))
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
    {κ τ b c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (q : ENNReal) (U T : Fin (r + 1) → ENNReal) :
    let P := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let v (x : P) : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
    let out (x : P) := (item5VacuumRootedLabelEquiv d u).symm (v x)
    let s := infraredScale D.shell j
    let E i := childRequestWeight
      (item5RootedBranchChildRequest d.family d.vacuumPivot owner 0 z ⟨0, rfl⟩ i) b s
    let pairs := vacuumPairs d
    let L := parentOrientations X j d owner z c
    let α i := (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) i).1
    let B (i : Fin pairs) := Fin.castAdd _ (Fin.castAdd pairs i)
    let W (i : Fin pairs) := Fin.castAdd _ (Fin.natAdd pairs i)
    let C := ‖parentNormalizer d owner‖ₑ *
      ENNReal.ofReal ((cΓ * s) ^ (pairs - r) * (c₁ / s) ^ r *
        ((∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (B i)) (α (B i))) *
          ∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (W i)) (α (W i))))
    let holds (ts : List (Option ℕ)) := ∃ t ∈ ts, t ∈ tags
    (∀ x i, let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
      childRequestWeight S b s * childMass X Y j d u (v x) F κ τ i (fun _ => True) ≤ U i) →
    (∀ x i, let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
      childRequestWeight S b s * childMass X Y j d u (v x) F κ τ i holds ≤ q * T i) →
    (∏ i, E i) * (∑' x, Item5Observation.weightedVacuumRow X Y j F κ τ tag tags
        (item5VacuumPinnedWord (out x).1) ⟨⟨r, d⟩, (out x).2⟩) ≤
      C * (if tag then q * ∑ p, ∏ i, if i = p then T i else U i else ∏ i, U i) := by
  intro P v out s E pairs L α B W C holds hplain htagged
  have hE (x : P) (i : Fin (r + 1)) :
      childRequestWeight
        (item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i) b s = E i := by
    simp only [E, childRequestWeight, item5RootedBranchChildRequest,
      Item5RemainderSlot.translateSources, List.length_map]
  have hU (x : P) (i : Fin (r + 1)) :
      E i * childMass X Y j d u (v x) F κ τ i (fun _ => True) ≤ U i :=
    (congrArg (· * childMass X Y j d u (v x) F κ τ i (fun _ => True)) (hE x i).symm).trans_le
      (hplain x i)
  have hT (x : P) (i : Fin (r + 1)) :
      E i * childMass X Y j d u (v x) F κ τ i holds ≤ q * T i :=
    (congrArg (· * childMass X Y j d u (v x) F κ τ i holds) (hE x i).symm).trans_le (htagged x i)
  let chosen (p i : Fin (r + 1)) (ts : List (Option ℕ)) := i = p → holds ts
  let row (x : P) := Item5Observation.weightedVacuumRow X Y j F κ τ tag tags
    (item5VacuumPinnedWord (out x).1) ⟨⟨r, d⟩, (out x).2⟩
  let A := if tag then q * ∑ p, ∏ i, if i = p then T i else U i else ∏ i, U i
  have hrow (x : P) : (∏ i, E i) * row x ≤ parentMass X Y j d u (v x) (κ + τ) * A := by
    unfold row
    rw [weightedVacuumRow_eq_parentMass_mul_childMass X Y j d u (v x) F κ τ tag tags]
    dsimp only
    by_cases hc : ∀ i, c i ∈ Item5CenteredState.selection D j
        ((item5AllocationSlots owner i).map (z i).2)
    · rw [ite_eq_left hc, mul_left_comm]
      apply mul_le_mul_right
      cases tag
      · simp only [A, Bool.false_eq_true, ite_false, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod' fun i _ => hU x i
      · simp only [A, ite_true, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro p _
        rw [← Finset.prod_mul_distrib]
        let V (i : Fin (r + 1)) := if i = p then q * T i else U i
        have hprod : (∏ i, V i) = q * ∏ i, if i = p then T i else U i := by
          classical
          rw [← Finset.mul_prod_erase _ V (Finset.mem_univ p)]
          rw [← Finset.mul_prod_erase _ (fun i => if i = p then T i else U i) (Finset.mem_univ p)]
          simp only [V, ite_true, mul_assoc]
          congr 2
          exact Finset.prod_congr rfl fun i hi => by
            simp only [(Finset.mem_erase.mp hi).1, ite_false]
        refine (Finset.prod_le_prod' fun i _ => ?_).trans_eq hprod
        change E i * childMass X Y j d u (v x) F κ τ i (chosen p i) ≤ V i
        by_cases hi : i = p
        · subst p
          simpa only [V, chosen, ite_true, true_implies] using hT x i
        · simpa only [V, chosen, hi, false_implies, ite_false] using hU x i
    · rw [ite_eq_right hc, mul_zero]
      exact zero_le
  have hsum : (∑' x, parentMass X Y j d u (v x) (κ + τ)) ≤ C ∨
      ∀ x, row x = 0 := by
    by_cases hc : ∀ i, c i ∈ Item5CenteredState.selection D j
        ((item5AllocationSlots owner i).map (z i).2)
    · exact Or.inl (parentMass_inherited_tsum_le_of_shell X Y j d owner h z c k
        (add_nonneg hκ hτ) hΓ hM hg u (parentOrientations_none_of_selected X j d owner z c hc))
    · refine Or.inr fun x => ?_
      unfold row
      rw [weightedVacuumRow_eq_parentMass_mul_childMass X Y j d u (v x) F κ τ tag tags]
      exact ite_eq_right hc
  change (∏ i, E i) * (∑' x, row x) ≤ C * A
  rcases hsum with hsum | hzero
  · rw [← ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' x, parentMass X Y j d u (v x) (κ + τ) * A := ENNReal.tsum_le_tsum hrow
      _ = (∑' x, parentMass X Y j d u (v x) (κ + τ)) * A := ENNReal.tsum_mul_right
      _ ≤ C * A := mul_le_mul' hsum le_rfl
  · simp only [hzero, tsum_zero, mul_zero, zero_le]

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
