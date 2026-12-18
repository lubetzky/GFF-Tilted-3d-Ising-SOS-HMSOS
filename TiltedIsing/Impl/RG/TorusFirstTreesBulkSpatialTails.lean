-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesQuotientTraversal
import Mathlib.Tactic

/-! # Spatial reserve for the complete connected-expansion footprint -/

public section
namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal

/-- A covering route in a spanning tree also visits every nonempty
subset. Removing the other visits costs at most twice the full tree
length, with the source's stretched quotient cost (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_quotientTreeLength_subset_le_twice {X : Type*}
    (Γ : AddSubgroup HexCoord) (position : X → HexCoord ⧸ Γ)
    (S U : Finset X) (hS : S.Nonempty) (hSU : S ⊆ U) :
    torusFirstTreesQuotientTreeLength Γ position S ≤
      2 * torusFirstTreesQuotientTreeLength Γ position U := by
  classical
  have hU := hS.mono hSU
  letI : Nonempty {x // x ∈ U} := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  let cost (x y : X) := torusFirstTreesQuotientEdgeCost Γ (position x) (position y)
  let costs : Set ℝ := {r | ∃ G : SimpleGraph {x // x ∈ U},
    G.IsTree ∧ r = torusFirstTreesQuotientTreeCost Γ position U G}
  have hne : costs.Nonempty := by
    have htop : (⊤ : SimpleGraph {x // x ∈ U}).Connected := SimpleGraph.connected_top
    obtain ⟨G, _, hG⟩ := htop.exists_isTree_le
    exact ⟨_, G, hG, rfl⟩
  have h : torusFirstTreesQuotientTreeLength Γ position S / 2 ≤ sInf costs := by
    apply le_csInf hne
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨l, hcover, hl⟩ := torusFirstTrees_coveringRoute_le_twiceGraph G hG.connected
      (fun x y => cost x.val y.val)
      (fun _ _ => torusFirstTrees_quotientEdgeCost_comm _ _ _)
      (fun _ _ => Real.sqrt_nonneg _)
    have hmap (route : List {x // x ∈ U}) : torusFirstTreesRouteCost cost (route.map Subtype.val) =
        torusFirstTreesRouteCost (fun x y => cost x.val y.val) route := by
      induction route using torusFirstTreesRouteCost.induct with
      | case1 => rfl
      | case2 x => rfl
      | case3 x y l ih =>
        change cost x.val y.val + torusFirstTreesRouteCost cost ((y :: l).map Subtype.val) =
          cost x.val y.val + torusFirstTreesRouteCost (fun x y => cost x.val y.val) (y :: l)
        rw [ih]
    have hvisit (x : X) (hx : x ∈ S) : x ∈ l.map Subtype.val :=
      List.mem_map.mpr ⟨⟨x, hSU hx⟩, hcover ⟨x, hSU hx⟩, rfl⟩
    have hle := torusFirstTrees_quotientTreeLength_le_route Γ position S hS (l.map Subtype.val) hvisit
    change torusFirstTreesQuotientTreeLength Γ position S ≤ torusFirstTreesRouteCost cost (l.map Subtype.val) at hle
    rw [hmap l] at hle
    change _ ≤ 2 * torusFirstTreesQuotientTreeCost Γ position U G at hl
    linarith [hle.trans hl]
  change torusFirstTreesQuotientTreeLength Γ position S ≤ 2 * sInf costs
  linarith

private theorem pair_sublist_or {X : Type*} {x y : X} (hxy : x ≠ y)
    {l : List X} (hx : x ∈ l) (hy : y ∈ l) :
    ([x,y] : List X).Sublist l ∨ ([y,x] : List X).Sublist l := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hy' : y ∈ l := (List.mem_cons.mp hy).resolve_left (Ne.symm hxy)
      exact Or.inl ((List.singleton_sublist.mpr hy').cons_cons x)
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr ((List.singleton_sublist.mpr hx').cons_cons y)
      · rcases ih hx' hy' with h | h
        · exact Or.inl (h.cons z)
        · exact Or.inr (h.cons z)

/-- Every site of a bounded full footprint lies in a bounded quotient
ball about its root. The covering route bound applies also when several
colour labels share one position. -/
theorem torusFirstTrees_quotientDiameter_le_of_treeLength {X : Type*}
    (Γ : AddSubgroup HexCoord) (position : X → HexCoord ⧸ Γ)
    (U : Finset X) {x y : X} (hx : x ∈ U) (hy : y ∈ U)
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : torusFirstTreesQuotientTreeLength Γ position U ≤ M) :
    infraredTorusDistance Γ (position x - position y) ≤ 4 * M^2 := by
  classical
  by_cases he : x = y
  · subst y
    rw [sub_self]
    have hz : infraredTorusDistance Γ (0 : HexCoord ⧸ Γ) ≤ 0 := by
      simpa [momentumNorm] using infraredTorusDistance_le_lift Γ (0 : HexCoord)
    exact hz.trans (by positivity)
  letI : Nonempty {z // z ∈ U} := ⟨⟨x,hx⟩⟩
  let cost (i j : {z // z ∈ U}) := torusFirstTreesQuotientEdgeCost Γ (position i.val) (position j.val)
  let costs : Set ℝ := {r | ∃ G : SimpleGraph {x // x ∈ U}, G.IsTree ∧
    r = torusFirstTreesQuotientTreeCost Γ position U G}
  have hne : costs.Nonempty := by
    obtain ⟨G, _, hG⟩ := (SimpleGraph.connected_top (V := {z // z ∈ U})).exists_isTree_le
    exact ⟨_,G,hG,rfl⟩
  let i : {z // z ∈ U} := ⟨x,hx⟩
  let j : {z // z ∈ U} := ⟨y,hy⟩
  have hij : i ≠ j := fun h => he (congrArg Subtype.val h)
  have hsym (u v : {z // z ∈ U}) : cost u v = cost v u :=
    torusFirstTrees_quotientEdgeCost_comm _ _ _
  have hn (u v : {z // z ∈ U}) : 0 ≤ cost u v := Real.sqrt_nonneg _
  have htriangle (u v w : {z // z ∈ U}) : cost u w ≤ cost u v + cost v w :=
    torusFirstTrees_quotientEdgeCost_triangle _ _ _ _
  have hlower : cost i j / 2 ≤ sInf costs := by
    apply le_csInf hne
    rintro _ ⟨G,hG,rfl⟩
    obtain ⟨l, hcover, hl⟩ := torusFirstTrees_coveringRoute_le_twiceGraph G hG.connected cost hsym hn
    have hpair : cost i j ≤ torusFirstTreesRouteCost cost l := by
      rcases pair_sublist_or hij (hcover i) (hcover j) with h | h
      · simpa [torusFirstTreesRouteCost] using torusFirstTrees_routeCost_sublist cost hn htriangle h
      · simpa [torusFirstTreesRouteCost, hsym j i] using torusFirstTrees_routeCost_sublist cost hn htriangle h
    change _ ≤ 2 * torusFirstTreesQuotientTreeCost Γ position U G at hl
    linarith [hpair.trans hl]
  have hd : cost i j ≤ 2 * M := by
    change sInf costs ≤ M at hbound
    linarith [hlower.trans hbound]
  change √(1 + infraredTorusDistance Γ (position x - position y)) ≤ 2 * M at hd
  rw [Real.sqrt_le_left (by positivity : 0 ≤ 2*M)] at hd
  nlinarith

/-- The bounded full footprint lies in the projected planar chart
centred at any prescribed lift of its root. -/
theorem torusFirstTrees_fullFootprint_in_projected_ball
    (Γ : AddSubgroup HexCoord) (U : Finset (QuotientHexVertex Γ))
    (root : HexVertex) (hroot : quotientHex Γ root ∈ U)
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : torusFirstTreesQuotientTreeLength Γ Prod.fst U ≤ M)
    (x : QuotientHexVertex Γ) (hx : x ∈ U) :
    ∃ z : HexVertex, quotientHex Γ z = x ∧
      momentumNorm ((z.1 - root.1).1, (z.1 - root.1).2) ≤ 4 * M^2 := by
  let q : HexCoord ⧸ Γ := x.1 - (root.1 : HexCoord ⧸ Γ)
  have h := torusFirstTrees_quotientDiameter_le_of_treeLength Γ Prod.fst U hx hroot M hM hbound
  change infraredTorusDistance Γ q ≤ 4*M^2 at h
  obtain ⟨v, hv, hdist⟩ := infraredTorusDistance_attained Γ q
  refine ⟨(v + root.1, x.2), ?_, ?_⟩
  · change ((↑(v + root.1), x.2) : QuotientHexVertex Γ) = (x.1, x.2)
    refine Prod.ext ?_ rfl
    let π := QuotientAddGroup.mk' Γ
    change π (v + root.1) = x.1
    rw [map_add]
    change (v : HexCoord ⧸ Γ) + _ = _
    rw [hv]
    exact sub_add_cancel _ _
  · change momentumNorm (((v + root.1) - root.1).1, ((v + root.1) - root.1).2) ≤ _
    rw [add_sub_cancel_right, ← hdist]
    exact h

/-- A full-footprint estimate at positive reserve pays for the tail
where the input sites, the external fields or the source locations
reach beyond the bounded chart. The cutoff measure is the full
quotient spanning-tree length. -/
theorem torusFirstTrees_fullFootprint_tail_le
    {I X : Type*} (Γ : AddSubgroup HexCoord) (position : X → HexCoord ⧸ Γ)
    (observed full : I → Finset X) (hobs : ∀ i, (observed i).Nonempty)
    (hsub : ∀ i, observed i ⊆ full i)
    (mass : I → ℝ≥0∞) (a b M : ℝ) (ha : 0 ≤ a) (hres : 0 ≤ b - 2*a) :
    (∑' i, if M ≤ torusFirstTreesQuotientTreeLength Γ position (full i) then
      mass i * ENNReal.ofReal (Real.exp (a * torusFirstTreesQuotientTreeLength Γ position (observed i)))
      else 0) ≤
      ENNReal.ofReal (Real.exp (-(b - 2*a) * M)) *
        ∑' i, mass i * ENNReal.ofReal (Real.exp (b * torusFirstTreesQuotientTreeLength Γ position (full i))) := by
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  split_ifs with hi
  · rw [mul_left_comm (ENNReal.ofReal (Real.exp (-(b - 2*a) * M))) (mass i),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left
      (torusFirstTrees_quotientTreeLength_subset_le_twice Γ position (observed i) (full i) (hobs i) (hsub i)) ha
    have hM := mul_le_mul_of_nonneg_left hi hres
    linarith
  · exact bot_le

end TiltedIsing.Impl.RG
