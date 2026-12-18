-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepTreeMass
public import TiltedIsing.Impl.RG.JetKernelOneStepAssignments
import Mathlib.Tactic

/-! # The degree-refined bound on the actual Wick spanning-tree carrier
 The graph map is injective on the original
unordered `ForestPair` edge sets. The bound therefore counts precisely
the labelled trees used by the signed forest formula.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Degree in the graph of an actual Wick edge set. -/
@[expose] noncomputable def jetKernelOneStepWickDegree {V : Type*}
    [Fintype V] [LinearOrder V] (S : Finset (ForestPair V)) (v : V) : ℕ :=
  (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S).degree v

/-- The degree fiber of the source's Wick spanning trees. -/
abbrev JetKernelOneStepWickTreeFiber {V : Type*} [Fintype V] [LinearOrder V]
    (d : V → ℕ) :=
  {S : Finset (ForestPair V) // S ∈ wickSpanningTrees ∧
    ∀ v, jetKernelOneStepWickDegree S v = d v}

/-- Distinct unordered occurrence edges produce distinct simple graphs. -/
theorem jetKernelOneStepWickGraph_injective {V : Type*} [Fintype V] [LinearOrder V] :
    Function.Injective (fun S : Finset (ForestPair V) =>
      forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S) := by
  intro S T h
  have he := congrArg (fun G : SimpleGraph V => G.edgeFinset) h
  rw [forestEdgeSetGraph_edgeFinset, forestEdgeSetGraph_edgeFinset] at he
  exact Finset.image_injective forestPair_endpoints_injective he

/-- The exact degree-refined tree inequality suffices in place of a full
Prüfer bijection. It holds even for degree sequences that cannot occur.

`V` is the labelled vertex set, `hV` is `s ≥ 2`, and `d`
is arbitrary. The left side is the number of actual Wick spanning trees
having degrees `d`. The right side is `(s-2)! / Π(d_i-1)!`; no enumeration
or correspondence is a hypothesis. -/
theorem jetKernelOneStep_wickTree_degree_card_bound {V : Type*}
    [Fintype V] [LinearOrder V] (d : V → ℕ) (hV : 2 ≤ Fintype.card V) :
    Nat.card (JetKernelOneStepWickTreeFiber d) ≤
      (Fintype.card V - 2).factorial / (∏ v, (d v - 1).factorial) := by
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let f : JetKernelOneStepWickTreeFiber d → JetKernelOneStepTreeFiber V d := fun S =>
    ⟨_, wickSpanningTrees_isTree S.property.1, S.property.2⟩
  have hf : Function.Injective f := by
    intro S T h
    apply Subtype.ext
    exact jetKernelOneStepWickGraph_injective (congrArg Subtype.val h)
  apply (Nat.le_div_iff_mul_le (Finset.prod_pos (fun v _ => Nat.factorial_pos _))).mpr
  exact (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective f hf)).trans
    (jetKernelOneStep_tree_factorial_mass d hV)

end TiltedIsing.Impl.RG
