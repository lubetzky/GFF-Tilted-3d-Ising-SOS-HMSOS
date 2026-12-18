-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5EndpointTree
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SpatialWord

import Mathlib.Tactic

/-! # Paying for selected initial endpoint links

A subset of the actual links costs at most the initial spanning tree.
For an ordinary child the joined spatial norm pays for that tree with
the same fixed comparison used on the joint output word.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The stored links connect every pair of endpoint slots. Repeated
sites have distinct slots in the spanning tree. -/
theorem Item5RemainderSlot.endpointLinks_connect (u : Item5RemainderSlot) (s : ℝ)
    (i j : Fin (u.degree + u.word.length)) :
    Relation.ReflTransGen (fun a b : Pt =>
      (a, b) ∈ u.endpointLinks s ∨ (b, a) ∈ u.endpointLinks s)
      (u.endpointPositions i) (u.endpointPositions j) := by
  classical
  let T := item5EndpointTree s u.endpointPositions
  have hT : T.IsTree := item5EndpointTree_isTree (Nat.zero_lt_of_lt i.isLt) s _
  obtain ⟨w⟩ := hT.connected.preconnected i j
  induction w with
  | nil => exact .refl
  | @cons v w z hv _ ih =>
    refine (Relation.ReflTransGen.single ?_).trans ih
    have hmem (a b : Fin (u.degree + u.word.length)) (hab : a < b) (h : T.Adj a b) :
        (u.endpointPositions a, u.endpointPositions b) ∈ u.endpointLinks s := by
      change (item5EndpointTree s u.endpointPositions).Adj a b at h
      apply List.mem_map.mpr
      exact ⟨(a, b), by simp [item5EndpointTreeEdges, hab, h], rfl⟩
    rcases lt_or_gt_of_ne hv.ne with h | h
    · exact Or.inl (hmem v w h hv)
    · exact Or.inr (hmem w v h hv.symm)

theorem Item5RemainderSlot.endpointLinks_selected_sum_le (u : Item5RemainderSlot) (s : ℝ)
    (P : Finset (Fin (u.endpointLinks s).length)) :
    (∑ i ∈ P, conditionalRGScaledEdgeLength s ((u.endpointLinks s).get i).1
      ((u.endpointLinks s).get i).2) ≤
      conditionalRGPositionTreeLength s u.endpointPositions := by
  rw [← u.endpointLinks_sum s]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P)
    (fun _ _ _ => Real.sqrt_nonneg _)

/-- At the initial shell the selected internal path can be retained
before summing any position. The `12 * τ` allowance applies once at
the endpoint where the traversal enters the minimum tree. -/
theorem Item5RemainderSlot.endpointPathWeight_le_cover (u : Item5RemainderSlot)
    (hn : 0 < u.degree + u.word.length) {s κ τ κWide : ℝ}
    (hs : 0 < s) (hτ : 0 ≤ τ) (hκ : κ + 12 * τ ≤ κWide)
    (P : Finset (Fin (u.endpointLinks s).length)) :
    let L := wickSpatialLength (wickSpatialSites s u.endpointPositions)
    Real.exp (κ * L) * Real.exp (τ *
      ∑ i ∈ P, conditionalRGScaledEdgeLength s ((u.endpointLinks s).get i).1
        ((u.endpointLinks s).get i).2) ≤ Real.exp (κWide * L) := by
  intro L
  have hL : 0 ≤ L := (Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ κ * L + τ * (12 * L) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((u.endpointLinks_selected_sum_le s P).trans
          (item5_jointPositionTreeLength_le_cover hn s hs u.endpointPositions)) hτ)
    _ = (κ + 12 * τ) * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hκ hL

end TiltedIsing.Impl.RG.Packet3
