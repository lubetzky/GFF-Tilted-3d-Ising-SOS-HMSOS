-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepHistoryAssignmentCount
public import TiltedIsing.Impl.RG.JetKernelOneStepTreeAssignments
import Mathlib.Tactic

/-!
# Actual Wick histories and the counted tree-assignment carrier
 The incidence multiplicities of the sorted
Wick edge list are the degrees in the original Wick graph. This identifies
the local history count with the capacities used by the tree reserve.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- List incidences of the actual edge set biject with graph incidences.
The two sides retain the unordered edge and the vertex at that edge. -/
theorem jetKernelOneStep_wick_incidence_card
    {V : Type*} [Fintype V] [LinearOrder V]
    (S : Finset (ForestPair V)) (v : V) :
    Nat.card {x : Fin S.toList.length × Bool // jetKernelOneStepIncidenceVertex S.toList.get x = v} =
      jetKernelOneStepWickDegree S v := by
  let G := forestEdgeSetGraph (fun e : ForestPair V => e.val.1) (fun e => e.val.2) S
  let f : {x : Fin S.toList.length × Bool // jetKernelOneStepIncidenceVertex S.toList.get x = v} →
      G.incidenceSet v := fun x => by
    let e := S.toList.get x.val.1
    refine ⟨s(e.val.1, e.val.2), ?_, ?_⟩
    · apply SimpleGraph.mem_edgeFinset.mp
      rw [forestEdgeSetGraph_edgeFinset]
      exact Finset.mem_image.mpr ⟨e, Finset.mem_toList.mp (List.get_mem _ _), rfl⟩
    · apply Sym2.mem_iff.mpr
      have hx := x.property
      cases h : x.val.2 <;> simp only [jetKernelOneStepIncidenceVertex, h, Bool.false_eq_true,
        ite_true, ite_false] at hx
      · exact Or.inl hx.symm
      · exact Or.inr hx.symm
  have hf : Function.Injective f := by
    intro x y he
    have he' : S.toList.get x.val.1 = S.toList.get y.val.1 :=
      forestPair_endpoints_injective (congrArg Subtype.val he)
    have hk := S.nodup_toList.injective_get he'
    apply Subtype.ext
    apply Prod.ext hk
    have hx := x.property
    have hy := y.property
    simp only [jetKernelOneStepIncidenceVertex] at hx hy
    rw [← hk] at hy
    have hne := ne_of_lt (S.toList.get x.val.1).property
    cases hc : x.val.2 <;> cases hd : y.val.2 <;>
      simp_all [jetKernelOneStepIncidenceVertex]
  have hs : Function.Surjective f := by
    intro e
    have he : e.val ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr e.property.1
    rw [forestEdgeSetGraph_edgeFinset] at he
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp he
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr ha)
    have hv : v = a.val.1 ∨ v = a.val.2 := by
      apply Sym2.mem_iff.mp
      rw [hae]
      exact e.property.2
    rcases hv with hv | hv
    · refine ⟨⟨(k, false), ?_⟩, ?_⟩
      · simpa only [jetKernelOneStepIncidenceVertex, Bool.false_eq_true, ite_false, hk] using hv.symm
      · apply Subtype.ext
        simpa only [f, hk] using hae
    · refine ⟨⟨(k, true), ?_⟩, ?_⟩
      · simpa only [jetKernelOneStepIncidenceVertex, ite_true, hk] using hv.symm
      · apply Subtype.ext
        simpa only [f, hk] using hae
  calc
    _ = Nat.card (G.incidenceSet v) := Nat.card_congr (Equiv.ofBijective f ⟨hf, hs⟩)
    _ = G.degree v := by rw [Nat.card_eq_fintype_card, SimpleGraph.card_incidenceSet_eq_degree]
    _ = _ := rfl

/-- The original Wick tree edge list and contracted-slot
owners are the only data. The conclusion counts the actual compatible
histories by the product of vertex falling factorials with the degrees of
the original Wick graph. No history-to-assignment bridge is a premise. -/
theorem jetKernelOneStep_wick_histories_card_bound
    {V : Type*} [Fintype V] [LinearOrder V]
    (S : Finset (ForestPair V)) {q : ℕ} (b w : Fin q → V) :
    (compatibleContractionHistories S.toList b w).card ≤
      ∏ v, (Nat.card {j : Fin q ⊕ Fin q // Sum.elim b w j = v}).descFactorial
        (jetKernelOneStepWickDegree S v) := by
  simpa only [jetKernelOneStep_wick_incidence_card] using
    jetKernelOneStep_compatible_histories_card_bound S.toList b w

/-- The number of compatible histories, summed over the actual Wick
trees, is at most the already counted tree-and-assignment carrier. -/
theorem jetKernelOneStep_wick_histories_sum_le_assigned {s q : ℕ}
    (b w : Fin q → Fin s) :
    (∑ S ∈ wickSpanningTrees (V := Fin s),
      (compatibleContractionHistories S.toList b w).card) ≤
      Nat.card (JetKernelOneStepAssignedWickTrees
        (fun v => Nat.card {j : Fin q ⊕ Fin q // Sum.elim b w j = v})) := by
  calc
    _ ≤ ∑ S ∈ wickSpanningTrees (V := Fin s),
        ∏ v, (Nat.card {j : Fin q ⊕ Fin q // Sum.elim b w j = v}).descFactorial
          (jetKernelOneStepWickDegree S v) :=
      Finset.sum_le_sum (fun S _ => jetKernelOneStep_wick_histories_card_bound S b w)
    _ = _ := by
      simp only [JetKernelOneStepAssignedWickTrees, Nat.card_eq_fintype_card,
        Fintype.card_sigma, jetKernelOneStepAssignments_card]
      exact (Finset.sum_coe_sort _ _).symm

end TiltedIsing.Impl.RG
