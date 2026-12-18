-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPlanarTraversal
public import TiltedIsing.Impl.RG.FirstTreesHistoryCoverage
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! # The internal covering graph for all actual planar input supports

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Input labels are retained in a dependent sum, even
when the same physical site belongs to many inputs. Honeycomb degree
three gives a uniform linear internal edge budget for the whole tuple.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Actual labelled vertices of a tuple of planar supports. -/
abbrev FirstTreePlanarSupportSlot {V : Type*} (support : V → Finset HexVertex) :=
  Σ i, {x : HexVertex // x ∈ support i}

/-- Nearest-neighbor edges connect each input internally, without
identifying occurrences owned by different inputs. -/
noncomputable def firstTreePlanarInputGraph {V : Type*}
    (support : V → Finset HexVertex) : SimpleGraph (FirstTreePlanarSupportSlot support) where
  Adj x y := x.1 = y.1 ∧ honeycomb.Adj x.2.val y.2.val
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

/-- Connectivity of each actual support lifts to the original labelled
carrier independently of overlaps with other supports. -/
theorem firstTreePlanarInputGraph_within {V : Type*}
    (support : V → Finset HexVertex)
    (hconnected : ∀ i, (honeycomb.induce (↑(support i) : Set HexVertex)).Connected)
    (x y : FirstTreePlanarSupportSlot support) (hxy : x.1 = y.1) :
    (firstTreePlanarInputGraph support).Reachable x y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  dsimp only at hxy
  subst j
  let hom : honeycomb.induce (↑(support i) : Set HexVertex) →g firstTreePlanarInputGraph support :=
    { toFun := fun z => ⟨i,z⟩
      map_rel' := fun h => ⟨rfl,h⟩ }
  exact ⟨((hconnected i x y).some.map hom)⟩

private theorem honeycomb_degree_bound (x : HexVertex) : honeycomb.degree x ≤ 3 := by
  have hrange {B : Type} (f : Fin 3 → B) : (Set.range f).ncard ≤ 3 := by
    calc
      _ = (f '' (Set.univ : Set (Fin 3))).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set (Fin 3)).ncard := Set.ncard_image_le
      _ = 3 := by simp
  rcases x with ⟨p,c⟩
  cases c
  · change honeycomb.degree (whiteVertex p) ≤ 3
    rw [← SimpleGraph.ncard_neighborSet,honeycomb_neighborSet_white]
    exact hrange _
  · change honeycomb.degree (blackVertex p) ≤ 3
    rw [← SimpleGraph.ncard_neighborSet,honeycomb_neighborSet_black]
    exact hrange _

theorem firstTreePlanarInputGraph_degree_le {V : Type*} [Fintype V]
    (support : V → Finset HexVertex) (x : FirstTreePlanarSupportSlot support) :
    (firstTreePlanarInputGraph support).degree x ≤ 3 := by
  let f : (firstTreePlanarInputGraph support).neighborSet x → honeycomb.neighborSet x.2.val :=
    fun y => ⟨y.val.2.val,y.property.2⟩
  have hf : Function.Injective f := by
    intro y z hyz
    have hval : y.val.2.val = z.val.2.val :=
      congrArg (fun z : honeycomb.neighborSet x.2.val => z.val) hyz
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
  exact hh.trans (honeycomb_degree_bound x.2.val)

/-- Uniform linear cost for the actual reflected honeycomb graph.
This is the internal nearest-neighbor reserve of Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. -/
theorem firstTreePlanarInputGraph_cost_le {V : Type*} [Fintype V]
    (support : V → Finset HexVertex) :
    (∑ e ∈ (firstTreePlanarInputGraph support).edgeFinset,
      firstTreeMappedEdgeCost (fun x => firstTreePlanarOccurrence x.2.val) e) ≤
        3*∑ i : V, ((support i).card : ℝ) := by
  let G := firstTreePlanarInputGraph support
  have hdegree : (∑ x : FirstTreePlanarSupportSlot support, G.degree x) ≤
      3*Fintype.card (FirstTreePlanarSupportSlot support) := by
    calc
      _ ≤ ∑ _x : FirstTreePlanarSupportSlot support, 3 :=
        Finset.sum_le_sum (fun x _ => firstTreePlanarInputGraph_degree_le support x)
      _ = _ := by simp [Nat.mul_comm]
  rw [G.sum_degrees_eq_twice_card_edges] at hdegree
  have hcost : (∑ e ∈ G.edgeFinset,
      firstTreeMappedEdgeCost (fun x => firstTreePlanarOccurrence x.2.val) e) ≤
        2*(G.edgeFinset.card : ℝ) := by
    calc
      _ ≤ ∑ _e ∈ G.edgeFinset, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro e he
        induction e using Sym2.inductionOn with
        | _ x y =>
          have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
          exact firstTreePlanarOccurrence_edge_bound hxy.2
      _ = _ := by simp [mul_comm]
  apply hcost.trans
  have hreal : 2*(G.edgeFinset.card : ℝ) ≤
      3*(Fintype.card (FirstTreePlanarSupportSlot support) : ℝ) := by exact_mod_cast hdegree
  apply hreal.trans_eq
  rw [Fintype.card_sigma,Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fintype.card_coe]

end TiltedIsing.Impl.RG
