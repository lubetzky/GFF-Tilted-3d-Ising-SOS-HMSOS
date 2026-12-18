-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionFiniteMarks

import Mathlib.Data.Finset.SymmDiff

/-! # Switching groups and contact marks across two histories -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open scoped symmDiff

noncomputable section

variable {α : Type*} [DecidableEq α]

/-- Swap the selected objects from the second copy into the first copy. The selection acts on
both copies by the same predicate, so a label present in both copies retains its multiplicity. -/
def interfacePerturbedSwitch (moves : α → Bool) (left right : Finset α) : Finset α :=
  (left.filter fun x => moves x = false) ∪ (right.filter fun x => moves x = true)

@[simp] theorem mem_interfacePerturbedSwitch (moves : α → Bool) (left right : Finset α) (x : α) :
    x ∈ interfacePerturbedSwitch moves left right ↔
      if moves x then x ∈ right else x ∈ left := by
  cases hx : moves x <;> simp [interfacePerturbedSwitch, hx]

/-- Swapping the same selection again is the inverse. -/
theorem interfacePerturbedSwitch_involution (moves : α → Bool) (left right : Finset α) :
    interfacePerturbedSwitch moves (interfacePerturbedSwitch moves left right)
      (interfacePerturbedSwitch moves right left) = left := by
  ext x
  cases hx : moves x <;> simp [hx]

/-- A swap can only violate an object cutoff if it imports an object forbidden in that copy. -/
theorem interfacePerturbedSwitch_subset (moves : α → Bool) (left right allowed : Finset α)
    (hleft : left ⊆ allowed) (hright : ∀ x ∈ right, moves x = true → x ∈ allowed) :
    interfacePerturbedSwitch moves left right ⊆ allowed := by
  intro x hx
  rw [mem_interfacePerturbedSwitch] at hx
  cases h : moves x
  · exact hleft (by simpa [h] using hx)
  · exact hright x (by simpa [h] using hx) h

/-- Group compatibility survives a swap when incompatible group occurrences in the two
copies are on the same side of the selected graph cut (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfacePerturbedSwitch_compatible (moves : α → Bool) (left right : Finset α)
    (compatible : α → α → Prop) (hSym : Std.Symm compatible)
    (hl : (left : Set α).Pairwise compatible) (hr : (right : Set α).Pairwise compatible)
    (hcut : ∀ g ∈ left, ∀ h ∈ right, ¬ compatible g h → moves g = moves h) :
    (interfacePerturbedSwitch moves left right : Set α).Pairwise compatible := by
  classical
  intro g hg h hh hne
  simp only [Finset.mem_coe, mem_interfacePerturbedSwitch] at hg hh
  cases hg' : moves g <;> cases hh' : moves h <;> simp [hg', hh'] at hg hh
  · exact hl hg hh hne
  · by_contra hbad
    simpa [hg', hh'] using hcut g hg h hh hbad
  · by_contra hbad
    simpa [hg', hh'] using hcut h hh g hg (fun hc => hbad (hSym.symm h g hc))
  · exact hr hg hh hne

variable {C₀ : ℕ} (F : InterfaceContactFamily C₀) (β : ℝ)
  (world : Option F.Sector)

/-- Reconstruct the interface by toggling the faces changed by the selected groups. For
compatible physical groups, the individual change sets are disjoint. -/
def interfacePerturbedToggleFaces (ref : Finset (F.Plaquette world))
    (change : α → Finset (F.Plaquette world)) (groups : Finset α) :
    Finset (F.Plaquette world) := by
  classical
  exact ref ∆ groups.biUnion change

/-- The contact indicator depends only on groups whose changes meet the carrier. When a mark
crosses the cut, it takes each such group with it. When it stays, those groups stay with it
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfacePerturbedSwitch_markIndicator (ref : Finset (F.Plaquette world))
    (change : α → Finset (F.Plaquette world)) (left right : Finset α)
    (moves : α → Bool) (x : F.Label world) (markMoves : Bool)
    (hcut : ∀ g ∈ left ∪ right,
      (∃ p ∈ change g, p ∈ F.carrier world x) → moves g = markMoves) :
    interfacePerturbedMarkIndicator F β world
        (interfacePerturbedToggleFaces F world ref change
          (interfacePerturbedSwitch moves left right)) x =
      interfacePerturbedMarkIndicator F β world
        (interfacePerturbedToggleFaces F world ref change (if markMoves then right else left)) x := by
  classical
  have hchanges (p : F.Plaquette world) (hp : p ∈ F.carrier world x) :
      p ∈ (interfacePerturbedSwitch moves left right).biUnion change ↔
        p ∈ (if markMoves then right else left).biUnion change := by
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨g, hg, hpg⟩
      have hu : g ∈ left ∪ right := by
        rw [mem_interfacePerturbedSwitch] at hg
        cases hm : moves g
        · exact Finset.mem_union_left _ (by simpa [hm] using hg)
        · exact Finset.mem_union_right _ (by simpa [hm] using hg)
      rw [mem_interfacePerturbedSwitch, hcut g hu ⟨p, hpg, hp⟩] at hg
      exact ⟨g, by cases markMoves <;> simpa using hg, hpg⟩
    · rintro ⟨g, hg, hpg⟩
      have hu : g ∈ left ∪ right := by
        cases hm : markMoves
        · exact Finset.mem_union_left _ (by simpa [hm] using hg)
        · exact Finset.mem_union_right _ (by simpa [hm] using hg)
      refine ⟨g, ?_, hpg⟩
      rw [mem_interfacePerturbedSwitch, hcut g hu ⟨p, hpg, hp⟩]
      cases markMoves <;> simpa using hg
  have hcontact :
      (∃ p, p ∈ interfacePerturbedToggleFaces F world ref change
          (interfacePerturbedSwitch moves left right) ∧ p ∈ F.carrier world x) ↔
        (∃ p, p ∈ interfacePerturbedToggleFaces F world ref change
          (if markMoves then right else left) ∧ p ∈ F.carrier world x) := by
    apply exists_congr
    intro p
    by_cases hp : p ∈ F.carrier world x
    · simp only [interfacePerturbedToggleFaces, Finset.mem_symmDiff,
        hchanges p hp, hp, and_true]
    · simp [hp]
  simp only [interfacePerturbedMarkIndicator, contactIndicator, hcontact]

/-- A cut satisfying the mark–group adjacency condition preserves the factor of every mark
occurrence in the resulting first copy. -/
theorem interfacePerturbedSwitch_markFactor (ref : Finset (F.Plaquette world))
    (change : α → Finset (F.Plaquette world)) (left right : Finset α)
    (moves : α → Bool) (x : F.Label world) (markMoves : Bool)
    (hcut : ∀ g ∈ left ∪ right,
      (∃ p ∈ change g, p ∈ F.carrier world x) → moves g = markMoves) :
    interfacePositiveMarkWeight F β world x * interfacePerturbedMarkIndicator F β world
        (interfacePerturbedToggleFaces F world ref change
          (interfacePerturbedSwitch moves left right)) x =
      interfacePositiveMarkWeight F β world x * interfacePerturbedMarkIndicator F β world
        (interfacePerturbedToggleFaces F world ref change (if markMoves then right else left)) x :=
  congrArg (interfacePositiveMarkWeight F β world x * ·)
    (interfacePerturbedSwitch_markIndicator F β world ref change left right moves x markMoves hcut)

private theorem prod_interfacePerturbedSwitch {R : Type*} [CommMonoid R]
    (moves : α → Bool) (left right : Finset α) (f : α → R) :
    (∏ x ∈ interfacePerturbedSwitch moves left right, f x) =
      (∏ x ∈ left with moves x = false, f x) * ∏ x ∈ right with moves x = true, f x := by
  apply Finset.prod_union
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_filter] at hx hy
  simp [hx.2] at hy

private theorem prod_interfacePerturbedSwitch_pair {R : Type*} [CommMonoid R]
    (moves : α → Bool) (left right : Finset α) (f g : α → R) :
    (∏ x ∈ interfacePerturbedSwitch moves left right, if moves x then g x else f x) *
        (∏ x ∈ interfacePerturbedSwitch moves right left, if moves x then f x else g x) =
      (∏ x ∈ left, f x) * ∏ x ∈ right, g x := by
  have hfalse (a : Finset α) (u v : α → R) :
      (∏ x ∈ a with moves x = false, if moves x then v x else u x) =
        ∏ x ∈ a with moves x = false, u x := by
    apply Finset.prod_congr rfl
    intro x hx
    simp [(Finset.mem_filter.mp hx).2]
  have htrue (a : Finset α) (u v : α → R) :
      (∏ x ∈ a with moves x = true, if moves x then v x else u x) =
        ∏ x ∈ a with moves x = true, v x := by
    apply Finset.prod_congr rfl
    intro x hx
    simp [(Finset.mem_filter.mp hx).2]
  have hpartition (a : Finset α) (u : α → R) :
      (∏ x ∈ a with moves x = false, u x) * (∏ x ∈ a with moves x = true, u x) =
        ∏ x ∈ a, u x := by
    simpa only [Bool.not_eq_false] using
      Finset.prod_filter_mul_prod_filter_not a (fun x => moves x = false) u
  rw [prod_interfacePerturbedSwitch, prod_interfacePerturbedSwitch]
  simp only [hfalse, htrue]
  ac_nf
  rw [← hpartition left f, ← hpartition right g]
  ac_rfl

/-- The finite-list product weight is unchanged when a cut is crossed only by moving whole
connected components of groups and attached mark occurrences (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
The compatibility and cutoff claims are handled by the corresponding switch lemmas. -/
theorem interfacePerturbedSwitch_pairWeight
    [DecidableEq (F.Label world)] (ref : Finset (F.Plaquette world))
    (change : α → Finset (F.Plaquette world)) (excess : α → ℝ)
    (left right : Finset α) (Ml Mr : Finset (F.Label world))
    (moves : α → Bool) (markMoves : F.Label world → Bool)
    (hcut : ∀ x ∈ Ml ∪ Mr, ∀ g ∈ left ∪ right,
      (∃ p ∈ change g, p ∈ F.carrier world x) → moves g = markMoves x) :
    let weight := fun G M => interfacePerturbedPositiveMarkedHistoryWeight F β world
      (interfacePerturbedToggleFaces F world ref change G) (∑ g ∈ G, excess g) M
    weight (interfacePerturbedSwitch moves left right) (interfacePerturbedSwitch markMoves Ml Mr) *
      weight (interfacePerturbedSwitch moves right left) (interfacePerturbedSwitch markMoves Mr Ml) =
        weight left Ml * weight right Mr := by
  classical
  intro weight
  let factor := fun G x => interfacePositiveMarkWeight F β world x *
    interfacePerturbedMarkIndicator F β world
      (interfacePerturbedToggleFaces F world ref change G) x
  have hmarked (G H : Finset α) (M N : Finset (F.Label world))
      (hcut' : ∀ x ∈ M ∪ N, ∀ g ∈ G ∪ H,
        (∃ p ∈ change g, p ∈ F.carrier world x) → moves g = markMoves x) :
      (∏ x ∈ interfacePerturbedSwitch markMoves M N,
        factor (interfacePerturbedSwitch moves G H) x) =
      ∏ x ∈ interfacePerturbedSwitch markMoves M N,
        if markMoves x then factor H x else factor G x := by
    apply Finset.prod_congr rfl
    intro x hx
    have hu := interfacePerturbedSwitch_subset markMoves M N (M ∪ N)
      (Finset.subset_union_left) (fun _ hy _ => Finset.mem_union_right _ hy) hx
    have he := interfacePerturbedSwitch_markFactor F β world ref change G H moves
      x (markMoves x) (hcut' x hu)
    cases hm : markMoves x <;> simpa [factor, hm] using he
  have hmark :
      (∏ x ∈ interfacePerturbedSwitch markMoves Ml Mr,
        factor (interfacePerturbedSwitch moves left right) x) *
      (∏ x ∈ interfacePerturbedSwitch markMoves Mr Ml,
        factor (interfacePerturbedSwitch moves right left) x) =
      (∏ x ∈ Ml, factor left x) * ∏ x ∈ Mr, factor right x := by
    rw [hmarked left right Ml Mr hcut,
      hmarked right left Mr Ml (by simpa only [Finset.union_comm] using hcut)]
    exact prod_interfacePerturbedSwitch_pair markMoves Ml Mr (factor left) (factor right)
  have henergy := prod_interfacePerturbedSwitch_pair moves left right
    (fun g => Real.exp (-β * excess g)) (fun g => Real.exp (-β * excess g))
  simp only [ite_self, ← Real.exp_sum, ← Finset.mul_sum] at henergy
  let e := fun G : Finset α => Real.exp (-β * ∑ g ∈ G, excess g)
  let m := fun G (M : Finset (F.Label world)) => ∏ x ∈ M, factor G x
  let G := interfacePerturbedSwitch moves left right
  let H := interfacePerturbedSwitch moves right left
  let M := interfacePerturbedSwitch markMoves Ml Mr
  let N := interfacePerturbedSwitch markMoves Mr Ml
  change (e G * m G M) * (e H * m H N) = (e left * m left Ml) * (e right * m right Mr)
  calc
    _ = (e G * e H) * (m G M * m H N) := by ac_rfl
    _ = (e left * e right) * (m left Ml * m right Mr) :=
      congrArg₂ (· * ·) henergy hmark
    _ = _ := by ac_rfl

/-- The edges used for marked switching. Both occurrences of the same label have the same
neighbors, so one label vertex suffices for deciding whether they move. An isolated mark is
never selected by a group-rooted component. -/
def interfacePerturbedSwitchEdge
    (compatible : α → α → Prop) (change : α → Finset (F.Plaquette world))
    (groups : Finset α) (marks : Finset (F.Label world)) :
    α ⊕ F.Label world → α ⊕ F.Label world → Prop
  | .inl g, .inl h => g ∈ groups ∧ h ∈ groups ∧ ¬ compatible g h
  | .inl g, .inr x => g ∈ groups ∧ x ∈ marks ∧ ∃ p ∈ change g, p ∈ F.carrier world x
  | _, _ => False

/-- Select the entire component of each observed group in the uncolored union graph. -/
def interfacePerturbedSwitchSelection
    (compatible : α → α → Prop) (change : α → Finset (F.Plaquette world))
    (groups : Finset α) (marks : Finset (F.Label world)) (observed : α → Prop)
    (a : α ⊕ F.Label world) : Bool := by
  classical
  exact decide (∃ g ∈ groups, observed g ∧
    Relation.EqvGen (interfacePerturbedSwitchEdge F world compatible change groups marks)
      (.inl g) a)

private theorem interfacePerturbedSwitchSelection_eq_of_edge
    (compatible : α → α → Prop) (change : α → Finset (F.Plaquette world))
    (groups : Finset α) (marks : Finset (F.Label world)) (observed : α → Prop)
    (a b : α ⊕ F.Label world)
    (hab : interfacePerturbedSwitchEdge F world compatible change groups marks a b) :
    interfacePerturbedSwitchSelection F world compatible change groups marks observed a =
      interfacePerturbedSwitchSelection F world compatible change groups marks observed b := by
  classical
  unfold interfacePerturbedSwitchSelection
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_iff]
  constructor
  · rintro ⟨g, hg, hobs, hga⟩
    exact ⟨g, hg, hobs, Relation.EqvGen.trans _ _ _ hga (.rel _ _ hab)⟩
  · rintro ⟨g, hg, hobs, hgb⟩
    exact ⟨g, hg, hobs, Relation.EqvGen.trans _ _ _ hgb (.symm _ _ (.rel _ _ hab))⟩

/-- The graph-derived selection satisfies the two edge conditions used in the compatibility
and product-weight proofs (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfacePerturbedSwitchSelection_edge_conditions [DecidableEq (F.Label world)]
    (compatible : α → α → Prop) (change : α → Finset (F.Plaquette world))
    (left right : Finset α) (Ml Mr : Finset (F.Label world)) (observed : α → Prop) :
    let moves :=
      interfacePerturbedSwitchSelection F world compatible change (left ∪ right) (Ml ∪ Mr) observed
    (∀ g ∈ left, ∀ h ∈ right, ¬ compatible g h → moves (.inl g) = moves (.inl h)) ∧
    (∀ x ∈ Ml ∪ Mr, ∀ g ∈ left ∪ right,
      (∃ p ∈ change g, p ∈ F.carrier world x) → moves (.inl g) = moves (.inr x)) := by
  intro moves
  constructor
  · intro g hg h hh hbad
    exact interfacePerturbedSwitchSelection_eq_of_edge F world compatible change
      (left ∪ right) (Ml ∪ Mr) observed (.inl g) (.inl h)
      ⟨Finset.mem_union_left _ hg, Finset.mem_union_right _ hh, hbad⟩
  · intro x hx g hg htouch
    exact interfacePerturbedSwitchSelection_eq_of_edge F world compatible change
      (left ∪ right) (Ml ∪ Mr) observed (.inl g) (.inr x) ⟨hg, hx, htouch⟩

/-- The uncolored vertex set is invariant after a swap. Hence the graph-based selection is
unchanged when recomputed on the swapped pair. -/
theorem interfacePerturbedSwitch_union (moves : α → Bool) (left right : Finset α) :
    interfacePerturbedSwitch moves left right ∪ interfacePerturbedSwitch moves right left =
      left ∪ right := by
  ext g
  cases h : moves g <;> simp [h, or_comm]

end

end TiltedIsing.Impl.Interface
