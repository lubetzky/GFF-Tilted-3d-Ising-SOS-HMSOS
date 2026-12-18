-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickTreeCount
import Mathlib.Tactic

/-! # The complete tree and occurrence-assignment reserve
 Trees are the actual `wickSpanningTrees`;
incident fields are injected into distinct contracted occurrences.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Factorial cancellation in one excess-degree fiber of actual Wick trees. -/
theorem jetKernelOneStep_wickTree_assignment_degree_bound {s : ℕ}
    (c k : Fin s → ℕ) (hs : 2 ≤ s) :
    Nat.card (JetKernelOneStepWickTreeFiber (fun i => k i + 1)) *
        (∏ i, (c i).descFactorial (k i + 1)) ≤
      (s - 2).factorial * ∏ i, c i * (c i - 1).choose (k i) := by
  have hc := jetKernelOneStep_wickTree_degree_card_bound (fun i => k i + 1)
    (by simpa using hs)
  have hm : Nat.card (JetKernelOneStepWickTreeFiber (fun i => k i + 1)) *
      (∏ i, (k i).factorial) ≤ (s - 2).factorial := by
    have h := (Nat.le_div_iff_mul_le
      (Finset.prod_pos (fun i (_ : i ∈ Finset.univ) => Nat.factorial_pos (k i)))).mp
      (by simpa only [Fintype.card_fin, Nat.add_sub_cancel] using hc)
    exact h
  rw [jetKernelOneStep_assignment_product_cancel]
  calc
    _ = (Nat.card (JetKernelOneStepWickTreeFiber (fun i => k i + 1)) *
        (∏ i, (k i).factorial)) * ∏ i, c i * (c i - 1).choose (k i) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hm

/-- Summing the actual degree fibers gives the local degree reserves.
No sum-of-degrees constraint needs to be dropped as an assumption:
impossible degree fibers automatically contribute zero. -/
theorem jetKernelOneStep_wickTree_assignment_degree_sum {s : ℕ}
    (c : Fin s → ℕ) (hs : 2 ≤ s) :
    (∑ k ∈ Fintype.piFinset (fun i => Finset.range (c i)),
      Nat.card (JetKernelOneStepWickTreeFiber (fun i => k i + 1)) *
        ∏ i, (c i).descFactorial (k i + 1)) ≤
      (s - 2).factorial * ∏ i, c i * 2 ^ (c i - 1) := by
  calc
    _ ≤ ∑ k ∈ Fintype.piFinset (fun i => Finset.range (c i)),
        (s - 2).factorial * ∏ i, c i * (c i - 1).choose (k i) :=
      Finset.sum_le_sum (fun k _ => jetKernelOneStep_wickTree_assignment_degree_bound c k hs)
    _ = _ := by rw [← Finset.mul_sum, jetKernelOneStep_assignment_degree_product_sum]

/-- Actual labelled Wick trees together with distinct assignments of
all incident tree lines to contracted fields at each vertex. -/
abbrev JetKernelOneStepAssignedWickTrees {s : ℕ} (c : Fin s → ℕ) :=
  (T : {S : Finset (ForestPair (Fin s)) // S ∈ wickSpanningTrees}) ×
    JetKernelOneStepAssignments c (jetKernelOneStepWickDegree T.val)

/-- The selected degree box retains every tree which admits assignments.
The injective encoding records the tree and every occurrence assignment;
its degree coordinate is redundant information, never a quotient. -/
theorem jetKernelOneStep_assignedWickTrees_card_le_degree_sum {s : ℕ}
    (c : Fin s → ℕ) (hs : 2 ≤ s) :
    Nat.card (JetKernelOneStepAssignedWickTrees c) ≤
      ∑ k ∈ Fintype.piFinset (fun i => Finset.range (c i)),
        Nat.card (JetKernelOneStepWickTreeFiber (fun i => k i + 1)) *
          ∏ i, (c i).descFactorial (k i + 1) := by
  let D := Fintype.piFinset (fun i => Finset.range (c i))
  letI : Nontrivial (Fin s) := Fintype.one_lt_card_iff_nontrivial.mp (by simp only [Fintype.card_fin]; omega)
  let Target := (k : D) × JetKernelOneStepWickTreeFiber (fun i => k.val i + 1) ×
    JetKernelOneStepAssignments c (fun i => k.val i + 1)
  have hpos (T : {S : Finset (ForestPair (Fin s)) // S ∈ wickSpanningTrees})
      (i : Fin s) : 0 < jetKernelOneStepWickDegree T.val i :=
    (wickSpanningTrees_isTree T.property).preconnected.degree_pos_of_nontrivial i
  let f : JetKernelOneStepAssignedWickTrees c → Target := fun z => by
    let k := fun i => jetKernelOneStepWickDegree z.1.val i - 1
    have hk (i : Fin s) : k i + 1 = jetKernelOneStepWickDegree z.1.val i :=
      Nat.sub_add_cancel (hpos z.1 i)
    have hmem : k ∈ D := by
      simp only [D, Fintype.mem_piFinset, Finset.mem_range]
      intro i
      have hi := Fintype.card_le_of_injective _ (z.2 i).injective
      simp only [Fintype.card_fin] at hi
      have hp := hpos z.1 i
      dsimp only [k]
      omega
    refine ⟨⟨k, hmem⟩, ⟨z.1.val, z.1.property, fun i => (hk i).symm⟩, ?_⟩
    intro i
    exact (Fin.castOrderIso (hk i)).toEquiv.toEmbedding.trans (z.2 i)
  have hf : Function.Injective f := by
    intro z z' h
    have ht : z.1 = z'.1 := Subtype.ext (congrArg (fun w : Target => w.2.1.val) h)
    cases z with
    | mk T a =>
      cases z' with
      | mk T' a' =>
        dsimp only at ht
        subst T'
        have ha := congrArg Prod.snd (eq_of_heq (Sigma.mk.inj h).2)
        congr 1
        funext i
        apply Function.Embedding.ext
        intro j
        have hk : (jetKernelOneStepWickDegree T.val i - 1) + 1 =
            jetKernelOneStepWickDegree T.val i := Nat.sub_add_cancel (hpos T i)
        have hh := congrArg (fun b => (b i) ((Fin.castOrderIso hk).symm j)) ha
        simpa [f, Function.Embedding.trans_apply] using hh
  have hb := Nat.card_le_card_of_injective f hf
  calc
    _ ≤ ∑ k : D, Nat.card (JetKernelOneStepWickTreeFiber (fun i => k.val i + 1)) *
        ∏ i, (c i).descFactorial (k.val i + 1) := by
      simpa only [Target, Nat.card_eq_fintype_card, Fintype.card_sigma,
        Fintype.card_prod, jetKernelOneStepAssignments_card] using hb
    _ = _ := Finset.sum_coe_sort D (fun k : Fin s → ℕ =>
      Nat.card (JetKernelOneStepWickTreeFiber (fun i => k i + 1)) *
        ∏ i, (c i).descFactorial (k i + 1))

/-- The full tree-and-assignment reserve: one factor two is retained
for every input vertex, and every contracted occurrence costs at most four.

`s ≥ 2` and the capacities `c` are the only data. The
left side counts all actual Wick trees and all injective incident-line
assignments. No tree count or norm estimate is a hypothesis. -/
theorem jetKernelOneStep_wickTree_assignments_four_reserve {s : ℕ}
    (c : Fin s → ℕ) (hs : 2 ≤ s) :
    2 ^ s * Nat.card (JetKernelOneStepAssignedWickTrees c) ≤
      (s - 2).factorial * ∏ i, 4 ^ (c i) := by
  calc
    _ ≤ 2 ^ s * ((s - 2).factorial * ∏ i, c i * 2 ^ (c i - 1)) :=
      Nat.mul_le_mul_left _
        ((jetKernelOneStep_assignedWickTrees_card_le_degree_sum c hs).trans
          (jetKernelOneStep_wickTree_assignment_degree_sum c hs))
    _ = (s - 2).factorial * (2 ^ s * ∏ i, c i * 2 ^ (c i - 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (jetKernelOneStep_assignment_product_four_reserve c)

end TiltedIsing.Impl.RG
