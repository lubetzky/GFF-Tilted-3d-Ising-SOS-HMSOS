-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPlanAttach
import Mathlib.Tactic

/-! # Linear-cost coverage of a finite connected input support

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The construction uses only nearest-neighbor
connectivity, with a uniform bound on the cost of such an edge. The
number of support edges is linear in the number of input occurrences.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

private theorem walk_stays_in {A : Type*} (G : SimpleGraph A) (U : Finset A)
    (hU : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ U) {x y : A}
    (p : G.Walk x y) (hx : x ∈ U) : y ∈ U := by
  induction p with
  | nil => exact hx
  | cons h p ih => exact ih (hU _ hx _ h)

/-- A proper nonempty part of a connected graph has an edge leaving it. -/
theorem firstTreeSupport_cross_edge {A : Type*} [Fintype A]
    (G : SimpleGraph A) (hG : G.Connected) (U : Finset A)
    (hne : U.Nonempty) (hproper : U ≠ Finset.univ) :
    ∃ x ∈ U, ∃ y, y ∉ U ∧ G.Adj x y := by
  by_contra! h
  have hclosed : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ U := by
    intro x hx y hxy
    by_contra hy
    exact h x hx y hy hxy
  obtain ⟨x,hx⟩ := hne
  apply hproper
  apply Finset.eq_univ_of_forall
  intro y
  exact walk_stays_in G U hclosed (hG x y).some hx

/-- Any finite connected support has a rooted covering tree with linear
total cost. The vertex map need not be injective, so all color and flavor
occurrences can be retained at coincident sites. -/
theorem firstTreeSupport_exists_plan {A : Type*} [Fintype A]
    (G : SimpleGraph A) (hG : G.Connected) (f : A → FieldOccurrence)
    (C : ℝ) (hC : 0 ≤ C)
    (hedge : ∀ x y, G.Adj x y → occurrenceEdgeCost (f x) (f y) ≤ C) (root : A) :
    ∃ t : FirstTreeTraversalPlan,
      t.root = f root ∧ t.support = Finset.univ.image f ∧ t.cost ≤ C*Fintype.card A := by
  let good (U : Finset A) : Prop := root ∈ U ∧ ∃ t : FirstTreeTraversalPlan,
    t.root = f root ∧ t.support = U.image f ∧ t.cost ≤ C*(U.card : ℝ)
  let choices := (Finset.univ : Finset (Finset A)).filter good
  have hbase : {root} ∈ choices := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    refine ⟨by simp, .point (f root), rfl, ?_, ?_⟩
    · simp [FirstTreeTraversalPlan.support]
    · simpa [FirstTreeTraversalPlan.cost] using hC
  obtain ⟨U,hU,hmax⟩ := Finset.exists_max_image choices Finset.card ⟨{root},hbase⟩
  obtain ⟨hroot,t,htroot,htsupp,htcost⟩ := (Finset.mem_filter.mp hU).2
  have hfull : U = Finset.univ := by
    by_contra hproper
    obtain ⟨x,hx,y,hy,hxy⟩ := firstTreeSupport_cross_edge G hG U ⟨root,hroot⟩ hproper
    let t' := t.attach (f x) (.point (f y))
    have hx' : f x ∈ t.support := by rw [htsupp]; exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
    have ht'root : t'.root = f root := (t.attach_root _ _).trans htroot
    have ht'supp : t'.support = (insert y U).image f := by
      rw [FirstTreeTraversalPlan.attach_support,htsupp]
      simp [FirstTreeTraversalPlan.support,Finset.union_singleton]
    have ht'cost : t'.cost ≤ C*((insert y U).card : ℝ) := by
      rw [FirstTreeTraversalPlan.attach_cost t (f x) (.point (f y)) hx']
      simp only [FirstTreeTraversalPlan.cost,FirstTreeTraversalPlan.root,add_zero]
      rw [Finset.card_insert_of_notMem hy, Nat.cast_add, Nat.cast_one]
      nlinarith [hedge x y hxy]
    have hnew : insert y U ∈ choices := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Finset.mem_insert_of_mem hroot,t',ht'root,ht'supp,ht'cost⟩
    have hm := hmax _ hnew
    rw [Finset.card_insert_of_notMem hy] at hm
    omega
  refine ⟨t,htroot,?_,?_⟩
  · simpa [hfull] using htsupp
  · simpa [hfull] using htcost

/-- Uniform nearest-neighbor control gives the required positive
spanning-tree estimate for every subset of external occurrences. -/
theorem firstTreeAnchoredLength_le_connected_support {A : Type*} [Fintype A]
    (G : SimpleGraph A) (hG : G.Connected) (f : A → FieldOccurrence)
    (C : ℝ) (hC : 0 ≤ C)
    (hedge : ∀ x y, G.Adj x y → occurrenceEdgeCost (f x) (f y) ≤ C)
    (S : Finset FieldOccurrence) (hS : S.Nonempty)
    (hcover : S ⊆ Finset.univ.image f) :
    anchoredTreeLength S ≤ 2*C*Fintype.card A := by
  let root : A := Classical.choice hG.nonempty
  obtain ⟨t,_,htsupp,htcost⟩ := firstTreeSupport_exists_plan G hG f C hC hedge root
  have hc : S ⊆ t.support := by simpa [htsupp] using hcover
  exact (firstTreeAnchoredLength_le_twice_tree t S hS hc).trans (by linarith)

end TiltedIsing.Impl.RG
