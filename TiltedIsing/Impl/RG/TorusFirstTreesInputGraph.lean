-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesQuotientGeometry
public import TiltedIsing.Impl.Lozenge.TorusGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! # Actual quotient support graph for a connected input tuple

The internal geometry is counted on the labelled occurrence carrier.
The degree bound survives arbitrary finite quotients, including short
ones where neighbours of several orientations coincide (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section
open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG
open Lozenge

variable {Γ : AddSubgroup HexCoord}

private theorem torusFirstTrees_adjacentCost_le {x y : QuotientHexVertex Γ}
    (h : (quotientHoneycomb Γ).Adj x y) :
    torusFirstTreesQuotientEdgeCost Γ x.1 y.1 ≤ 2 := by
  obtain ⟨p, q, rfl, rfl, hpq⟩ := (quotientHoneycomb_adj_iff Γ x y).mp h
  have forward (a b : HexVertex) (hab : honeycombForward a b) :
      torusFirstTreesQuotientEdgeCost Γ (quotientHex Γ a).1 (quotientHex Γ b).1 ≤ 2 := by
    obtain ⟨_, _, j, hj⟩ := hab
    have hdist := infraredTorusDistance_le_lift Γ (a.1 - b.1)
    change infraredTorusDistance Γ ((a.1 - b.1 : HexCoord) : HexCoord ⧸ Γ) ≤ _ at hdist
    rw [QuotientAddGroup.mk_sub] at hdist
    refine (Real.sqrt_le_sqrt (add_le_add_right hdist 1)).trans ?_
    change Real.sqrt (1 + momentumNorm (((a.1 - b.1).1 : ℝ), ((a.1 - b.1).2 : ℝ))) ≤ _
    change b.1 = honeycombNeighborCoord a.1 j at hj
    rw [hj]
    fin_cases j <;> norm_num [honeycombNeighborCoord, momentumNorm, Real.sqrt_le_iff]
  rcases hpq with h | h
  · exact forward _ _ h
  · rw [torusFirstTrees_quotientEdgeCost_comm]
    exact forward _ _ h

/-- Actual labelled vertices of a tuple of quotient supports. -/
abbrev TorusFirstTreesSupportSlot {V : Type*} (support : V → Finset (QuotientHexVertex Γ)) :=
  Σ i, {x : QuotientHexVertex Γ // x ∈ support i}

/-- Nearest-neighbor edges connect each input internally, without
identifying occurrences owned by different inputs. -/
noncomputable def torusFirstTreesInputGraph {V : Type*}
    (support : V → Finset (QuotientHexVertex Γ)) : SimpleGraph (TorusFirstTreesSupportSlot support) where
  Adj x y := x.1 = y.1 ∧ (quotientHoneycomb Γ).Adj x.2.val y.2.val
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

/-- Connectivity of each actual support lifts to the original labelled
carrier independently of overlaps with other supports. -/
theorem torusFirstTreesInputGraph_within {V : Type*}
    (support : V → Finset (QuotientHexVertex Γ))
    (hconnected : ∀ i, ((quotientHoneycomb Γ).induce (↑(support i) : Set (QuotientHexVertex Γ))).Connected)
    (x y : TorusFirstTreesSupportSlot support) (hxy : x.1 = y.1) :
    (torusFirstTreesInputGraph support).Reachable x y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  dsimp only at hxy
  subst j
  let hom : (quotientHoneycomb Γ).induce (↑(support i) : Set (QuotientHexVertex Γ)) →g torusFirstTreesInputGraph support :=
    { toFun := fun z => ⟨i,z⟩
      map_rel' := fun h => ⟨rfl,h⟩ }
  exact ⟨((hconnected i x y).some.map hom)⟩

theorem torusFirstTreesInputGraph_degree_le {V : Type*} [Fintype V]
    (support : V → Finset (QuotientHexVertex Γ)) (x : TorusFirstTreesSupportSlot support) :
    (torusFirstTreesInputGraph support).degree x ≤ 3 := by
  let f : (torusFirstTreesInputGraph support).neighborSet x → (quotientHoneycomb Γ).neighborSet x.2.val :=
    fun y => ⟨y.val.2.val,y.property.2⟩
  have hf : Function.Injective f := by
    intro y z hyz
    have hval : y.val.2.val = z.val.2.val :=
      congrArg (fun z : (quotientHoneycomb Γ).neighborSet x.2.val => z.val) hyz
    apply Subtype.ext
    have howner : y.val.1 = z.val.1 := y.property.1.symm.trans z.property.1
    obtain ⟨⟨i,y⟩,hy⟩ := y
    obtain ⟨⟨j,z⟩,hz⟩ := z
    change i = j at howner
    cases howner
    have hyz' : y = z := Subtype.ext hval
    cases hyz'
    rfl
  have hh := Fintype.card_le_of_injective f hf
  rw [SimpleGraph.card_neighborSet_eq_degree,SimpleGraph.card_neighborSet_eq_degree] at hh
  exact hh.trans (quotientHoneycomb_degree_le Γ x.2.val)

/-- Uniform linear cost for the actual quotient honeycomb graph.
This is the internal nearest-neighbor reserve of Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. -/
theorem torusFirstTreesInputGraph_cost_le {V : Type*} [Fintype V]
    (support : V → Finset (QuotientHexVertex Γ)) :
    let edgeCost (x y : TorusFirstTreesSupportSlot support) :=
      torusFirstTreesQuotientEdgeCost Γ x.2.val.1 y.2.val.1
    let hsym : ∀ x y, edgeCost x y = edgeCost y x :=
      fun x y => torusFirstTrees_quotientEdgeCost_comm Γ x.2.val.1 y.2.val.1
    (∑ e ∈ (torusFirstTreesInputGraph support).edgeFinset,
      Sym2.lift ⟨edgeCost, hsym⟩ e) ≤
        3*∑ i : V, ((support i).card : ℝ) := by
  intro edgeCost hsym
  let G := torusFirstTreesInputGraph support
  have hdegree : (∑ x : TorusFirstTreesSupportSlot support, G.degree x) ≤
      3*Fintype.card (TorusFirstTreesSupportSlot support) := by
    calc
      _ ≤ ∑ _x : TorusFirstTreesSupportSlot support, 3 :=
        Finset.sum_le_sum (fun x _ => torusFirstTreesInputGraph_degree_le support x)
      _ = _ := by simp [Nat.mul_comm]
  rw [G.sum_degrees_eq_twice_card_edges] at hdegree
  have hcost : (∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨edgeCost, hsym⟩ e) ≤
        2*(G.edgeFinset.card : ℝ) := by
    calc
      _ ≤ ∑ _e ∈ G.edgeFinset, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro e he
        induction e using Sym2.inductionOn with
        | _ x y =>
          have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
          exact torusFirstTrees_adjacentCost_le hxy.2
      _ = _ := by simp [mul_comm]
  apply hcost.trans
  have hreal : 2*(G.edgeFinset.card : ℝ) ≤
      3*(Fintype.card (TorusFirstTreesSupportSlot support) : ℝ) := by exact_mod_cast hdegree
  apply hreal.trans_eq
  rw [Fintype.card_sigma,Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fintype.card_coe]

end TiltedIsing.Impl.RG
