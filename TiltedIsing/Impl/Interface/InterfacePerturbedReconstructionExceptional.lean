-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionSwitching
public import TiltedIsing.Impl.Interface.ComponentConnectivity

/-! # Exceptional components of the marked switching graph -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open scoped Classical
noncomputable section

variable {α : Type*} [DecidableEq α]
  {C₀ : ℕ} (F : InterfaceContactFamily C₀) (world : Option F.Sector)
  (compatible : α → α → Prop) (change : α → Finset (F.Plaquette world))
  (left right : Finset α) (Ml Mr : Finset (F.Label world)) (observed : α → Prop)

/-- Two lists of complete group states and their finite mark occurrences. A mark
in both copies appears separately in the two lists. -/
abbrev InterfacePerturbedMarkedPair (Group Label : Type*) :=
  (Finset Group × Finset Label) × (Finset Group × Finset Label)

/-- Exchange all components meeting the observation set. In the full/restricted
comparison this operation is used only off the cutoff exception. -/
def interfacePerturbedPairSwitch
    (p : InterfacePerturbedMarkedPair α (F.Label world)) :
    InterfacePerturbedMarkedPair α (F.Label world) :=
  let move := interfacePerturbedSwitchSelection F world compatible change
    (p.1.1 ∪ p.2.1) (p.1.2 ∪ p.2.2) observed
  let g := fun x => move (.inl x)
  let m := fun x => move (.inr x)
  ((interfacePerturbedSwitch g p.1.1 p.2.1, interfacePerturbedSwitch m p.1.2 p.2.2),
    (interfacePerturbedSwitch g p.2.1 p.1.1, interfacePerturbedSwitch m p.2.2 p.1.2))

/-- Switching preserves the uncolored graph and hence squares to the identity
on the complete pair of marked histories. -/
theorem interfacePerturbedPairSwitch_involutive :
    Function.Involutive (interfacePerturbedPairSwitch F world compatible change observed) := by
  intro p
  let move := interfacePerturbedSwitchSelection F world compatible change
    (p.1.1 ∪ p.2.1) (p.1.2 ∪ p.2.2) observed
  let q := interfacePerturbedPairSwitch F world compatible change observed p
  have hg : q.1.1 ∪ q.2.1 = p.1.1 ∪ p.2.1 :=
    interfacePerturbedSwitch_union (fun x => move (.inl x)) _ _
  have hm : q.1.2 ∪ q.2.2 = p.1.2 ∪ p.2.2 :=
    interfacePerturbedSwitch_union (fun x => move (.inr x)) _ _
  change interfacePerturbedPairSwitch F world compatible change observed q = p
  unfold interfacePerturbedPairSwitch
  rw [hg, hm]
  apply Prod.ext <;> apply Prod.ext <;> exact interfacePerturbedSwitch_involution _ _ _

/-- The graph switch preserves the full positive pair weight. Its mark predicates
are evaluated on the interfaces after applying all groups in the corresponding copy. -/
theorem interfacePerturbedPairSwitch_weight
    (β : ℝ) (ref : Finset (F.Plaquette world)) (energy : α → ℝ)
    (p : InterfacePerturbedMarkedPair α (F.Label world)) :
    let weight (s : Finset α × Finset (F.Label world)) :=
      interfacePerturbedPositiveMarkedHistoryWeight F β world
        (interfacePerturbedToggleFaces F world ref change s.1) (∑ g ∈ s.1, energy g) s.2
    let q := interfacePerturbedPairSwitch F world compatible change observed p
    weight q.1 * weight q.2 = weight p.1 * weight p.2 := by
  intro weight q
  let moves := interfacePerturbedSwitchSelection F world compatible change
    (p.1.1 ∪ p.2.1) (p.1.2 ∪ p.2.2) observed
  exact interfacePerturbedSwitch_pairWeight F β world ref change energy
    p.1.1 p.2.1 p.1.2 p.2.2 (fun x => moves (.inl x)) (fun x => moves (.inr x))
    (interfacePerturbedSwitchSelection_edge_conditions F world compatible change
      p.1.1 p.2.1 p.1.2 p.2.2 observed).2

/-- A switch selected from an observed group would move a forbidden object into the
restricted copy. The object list cutoffs are kept separate for groups and contact marks. -/
def interfacePerturbedSwitchExceptional (allowedGroups : Finset α)
    (allowedMarks : Finset (F.Label world)) : Prop :=
  let moves := interfacePerturbedSwitchSelection F world compatible change
    (left ∪ right) (Ml ∪ Mr) observed
  (∃ g ∈ left, moves (.inl g) = true ∧ g ∉ allowedGroups) ∨
    (∃ x ∈ Ml, moves (.inr x) = true ∧ x ∉ allowedMarks)

/-- The selected objects can be imported into the restricted copy precisely when the
exceptional event fails. The full copy retains its common finite state cutoff. -/
theorem interfacePerturbedSwitch_restricted_of_not_exceptional
    (allowedGroups : Finset α) (allowedMarks : Finset (F.Label world))
    (hr : right ⊆ allowedGroups) (hmr : Mr ⊆ allowedMarks)
    (hgood : ¬ interfacePerturbedSwitchExceptional F world compatible change
      left right Ml Mr observed allowedGroups allowedMarks) :
    let moves := interfacePerturbedSwitchSelection F world compatible change
      (left ∪ right) (Ml ∪ Mr) observed
    interfacePerturbedSwitch (fun g => moves (.inl g)) right left ⊆ allowedGroups ∧
      interfacePerturbedSwitch (fun x => moves (.inr x)) Mr Ml ⊆ allowedMarks := by
  intro moves
  constructor
  · apply interfacePerturbedSwitch_subset _ _ _ _ hr
    intro g hg hm
    exact Classical.byContradiction fun hbad => hgood (Or.inl ⟨g, hg, hm, hbad⟩)
  · apply interfacePerturbedSwitch_subset _ _ _ _ hmr
    intro x hx hm
    exact Classical.byContradiction fun hbad => hgood (Or.inr ⟨x, hx, hm, hbad⟩)

/-- The exceptional event supplies an actual present observed group and a path to a
present forbidden object. This extraction also gives the observed-group witness for
a one-defect bound at small radii. -/
theorem interfacePerturbedExceptional_connected_of_event
    (allowedGroups : Finset α) (allowedMarks : Finset (F.Label world))
    (hbad : interfacePerturbedSwitchExceptional F world compatible change
      left right Ml Mr observed allowedGroups allowedMarks) :
    ∃ g ∈ left ∪ right, observed g ∧
      ∃ a : α ⊕ F.Label world,
        Relation.EqvGen (interfacePerturbedSwitchEdge F world compatible change
          (left ∪ right) (Ml ∪ Mr)) (.inl g) a ∧
        (match a with
         | .inl h => h ∈ left ∧ h ∉ allowedGroups
         | .inr x => x ∈ Ml ∧ x ∉ allowedMarks) := by
  have selected (a : α ⊕ F.Label world)
      (ha : interfacePerturbedSwitchSelection F world compatible change
        (left ∪ right) (Ml ∪ Mr) observed a = true) :
      ∃ g ∈ left ∪ right, observed g ∧
        Relation.EqvGen (interfacePerturbedSwitchEdge F world compatible change
          (left ∪ right) (Ml ∪ Mr)) (.inl g) a := by
    simpa only [interfacePerturbedSwitchSelection, decide_eq_true_iff] using ha
  rcases hbad with ⟨h, hh, hm, hhbad⟩ | ⟨x, hx, hm, hxbad⟩
  · obtain ⟨g, hg, hobs, hpath⟩ := selected (.inl h) hm
    exact ⟨g, hg, hobs, .inl h, hpath, hh, hhbad⟩
  · obtain ⟨g, hg, hobs, hpath⟩ := selected (.inr x) hm
    exact ⟨g, hg, hobs, .inr x, hpath, hx, hxbad⟩

/-- The complete observed group lists are exchanged by the same switch as the marked
weights. Contact marks do not appear in the observed history list. -/
theorem interfacePerturbedSwitch_observation :
    let moves := interfacePerturbedSwitchSelection F world compatible change
      (left ∪ right) (Ml ∪ Mr) observed
    (interfacePerturbedSwitch (fun g => moves (.inl g)) left right).filter observed =
      right.filter observed := by
  intro moves
  ext g
  simp only [Finset.mem_filter, mem_interfacePerturbedSwitch]
  by_cases hobs : observed g
  · simp only [hobs, and_true]
    by_cases hg : g ∈ left ∪ right
    · have hm : moves (.inl g) = true := by
        exact decide_eq_true ⟨g, hg, hobs, Relation.EqvGen.refl _⟩
      simp [hm]
    · have hl : g ∉ left := fun h => hg (Finset.mem_union_left _ h)
      have hr : g ∉ right := fun h => hg (Finset.mem_union_right _ h)
      simp [hl, hr]
  · simp [hobs]

/-- A marked connection meets both observation windows. The same group may meet both
windows, corresponding to a component of one group. -/
def interfacePerturbedCovarianceConnection (observed₂ : α → Prop) : Prop :=
  let moves := interfacePerturbedSwitchSelection F world compatible change
    (left ∪ right) (Ml ∪ Mr) observed
  ∃ g ∈ left ∪ right, observed₂ g ∧ moves (.inl g) = true

/-- Off the covariance connection, the switch exchanges the first observation
and leaves the second observation fixed in each copy. -/
theorem interfacePerturbedSwitch_secondObservation_of_no_connection
    (observed₂ : α → Prop)
    (hgood : ¬ interfacePerturbedCovarianceConnection F world compatible change
      left right Ml Mr observed observed₂) :
    let moves := interfacePerturbedSwitchSelection F world compatible change
      (left ∪ right) (Ml ∪ Mr) observed
    (interfacePerturbedSwitch (fun g => moves (.inl g)) left right).filter observed₂ =
      left.filter observed₂ ∧
    (interfacePerturbedSwitch (fun g => moves (.inl g)) right left).filter observed₂ =
      right.filter observed₂ := by
  intro moves
  have hfalse (g : α) (hg : g ∈ left ∪ right) (hobs : observed₂ g) :
      moves (.inl g) = false :=
    Bool.eq_false_iff.mpr (fun hm => hgood ⟨g, hg, hobs, hm⟩)
  constructor <;> ext g <;> simp only [Finset.mem_filter, mem_interfacePerturbedSwitch]
  all_goals
    by_cases hobs : observed₂ g
    · simp only [hobs, and_true]
      by_cases hg : g ∈ left ∪ right
      · simp [hfalse g hg hobs]
      · have hl : g ∉ left := fun h => hg (Finset.mem_union_left _ h)
        have hr : g ∉ right := fun h => hg (Finset.mem_union_right _ h)
        simp [hl, hr]
    · simp [hobs]

/-- The finite marked component supplies a connected footprint union containing the
whole footprints of the observed root and the forbidden object. The footprint overlap
conditions are the geometric duties of the group and contact projections. -/
theorem interfacePerturbedExceptional_footprintUnion_of_edgeOverlap
    {Tile : Type*} (H : SimpleGraph Tile) (footprint : α ⊕ F.Label world → Finset Tile)
    (allowedGroups : Finset α) (allowedMarks : Finset (F.Label world))
    (hfoot : ∀ a, (H.induce (footprint a : Set Tile)).Connected)
    (hoverlap : ∀ a b, interfacePerturbedSwitchEdge F world compatible change
      (left ∪ right) (Ml ∪ Mr) a b →
      ((footprint a : Set Tile) ∩ (footprint b : Set Tile)).Nonempty)
    (hbad : interfacePerturbedSwitchExceptional F world compatible change
      left right Ml Mr observed allowedGroups allowedMarks) :
    ∃ g ∈ left ∪ right, observed g ∧
      ∃ a : α ⊕ F.Label world, ∃ S ⊆ (left ∪ right).disjSum (Ml ∪ Mr),
        (H.induce ((S.biUnion footprint : Finset Tile) : Set Tile)).Connected ∧
        Sum.inl g ∈ S ∧ a ∈ S ∧
        (match a with
         | .inl h => h ∈ left ∧ h ∉ allowedGroups
         | .inr x => x ∈ Ml ∧ x ∉ allowedMarks) := by
  obtain ⟨g, hg, hobs, a, hpath, hforbid⟩ :=
    interfacePerturbedExceptional_connected_of_event F world compatible change
      left right Ml Mr observed allowedGroups allowedMarks hbad
  let edge := interfacePerturbedSwitchEdge F world compatible change (left ∪ right) (Ml ∪ Mr)
  let G : SimpleGraph (α ⊕ F.Label world) :=
    { Adj := fun u v => u ≠ v ∧ (edge u v ∨ edge v u)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let present := (left ∪ right).disjSum (Ml ∪ Mr)
  have hedge {u v} (h : edge u v) : u ∈ present ∧ v ∈ present := by
    cases u <;> cases v <;> simp_all [edge, present, interfacePerturbedSwitchEdge]
  have hreach {u v} (h : Relation.EqvGen edge u v) : G.Reachable u v := by
    induction h with
    | rel u v h =>
      by_cases e : u = v
      · subst v
        exact .rfl
      · exact (show G.Adj u v from ⟨e, Or.inl h⟩).reachable
    | refl => exact .rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  let C := G.connectedComponentMk (.inl g)
  let S := present.filter fun v => v ∈ C.supp
  have hroot : Sum.inl g ∈ present := Finset.inl_mem_disjSum.mpr hg
  have hwalk {u v} (walk : G.Walk u v) (hu : u ∈ present) : v ∈ present := by
    induction walk with
    | nil => exact hu
    | cons e _ ih =>
      exact ih (e.2.elim (fun h => (hedge h).2) (fun h => (hedge h).1))
  have hpres {v} (hv : v ∈ C.supp) : v ∈ present := by
    obtain ⟨walk⟩ := C.reachable_of_mem_supp
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem hv
    exact hwalk walk hroot
  have hS : ∀ v, v ∈ S ↔ v ∈ C.supp := fun v =>
    Finset.mem_filter.trans ⟨And.right, fun h => ⟨hpres h, h⟩⟩
  have heq : ((S.biUnion footprint : Finset Tile) : Set Tile) = ⋃ v ∈ C.supp, (footprint v : Set Tile) := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_biUnion, Set.mem_iUnion, hS]
    tauto
  have hconn := componentFootprint_connected_of_assigned G
    (fun v => (footprint v : Set Tile)) H hfoot
    (fun {u v} h => h.2.elim (hoverlap u v) (fun h => by
      rw [Set.inter_comm]
      exact hoverlap v u h)) C
  refine ⟨g, hg, hobs, a, S, Finset.filter_subset _ _, heq ▸ hconn,
    (hS _).mpr SimpleGraph.ConnectedComponent.connectedComponentMk_mem,
    (hS _).mpr ?_, hforbid⟩
  exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
    (SimpleGraph.ConnectedComponent.sound (hreach hpath).symm)

end
end TiltedIsing.Impl.Interface
