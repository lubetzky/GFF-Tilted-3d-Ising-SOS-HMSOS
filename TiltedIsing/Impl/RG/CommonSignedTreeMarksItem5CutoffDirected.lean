-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressFamily

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Directed exhaustion on complete signed cutoffs -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

namespace LatticeWindow

/-- Inclusion in the canonical row and centered-placement cutoffs. -/
def Included (F G : LatticeWindow) : Prop :=
  (∀ n, F.self n ⊆ G.self n) ∧ (∀ n, F.branch n ⊆ G.branch n) ∧
    F.vacuum ⊆ G.vacuum ∧ ∀ q, F.internal q ⊆ G.internal q

/-- A common enlargement preserves the row and center selections of both windows. -/
noncomputable def merge (F G : LatticeWindow) : LatticeWindow := by
  classical
  exact ⟨fun n => F.self n ∪ G.self n, fun n => F.branch n ∪ G.branch n,
    F.vacuum ∪ G.vacuum, fun q => F.internal q ∪ G.internal q⟩

theorem included_merge_left (F G : LatticeWindow) : F.Included (F.merge G) := by
  classical
  exact ⟨fun _ => Finset.subset_union_left, fun _ => Finset.subset_union_left,
    Finset.subset_union_left, fun _ => Finset.subset_union_left⟩

theorem included_merge_right (F G : LatticeWindow) : G.Included (F.merge G) := by
  classical
  exact ⟨fun _ => Finset.subset_union_right, fun _ => Finset.subset_union_right,
    Finset.subset_union_right, fun _ => Finset.subset_union_right⟩

theorem internalAt_subset_of_included {F G : LatticeWindow} (h : F.Included G)
    {n : ℕ} (x : Fin n → Pt) (q : ℕ) : F.internalAt x q ⊆ G.internalAt x q := by
  classical
  unfold internalAt
  intro i hi
  obtain ⟨k, hk, hi⟩ := Finset.mem_biUnion.mp hi
  exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.image_subset_image (h.2.2.2 q) hi⟩

end LatticeWindow

namespace Item5Cutoff

/-- All windows are enlarged together, including the external probe
window and the closed ordinary projection columns. -/
def Included (F G : Item5Cutoff) : Prop :=
  (∀ j, (F.1.lattice j).Included (G.1.lattice j)) ∧
    (∀ j n, F.1.ordinary j n ⊆ G.1.ordinary j n) ∧
    (∀ j, F.1.sourceTrim j ⊆ G.1.sourceTrim j) ∧ F.2 ⊆ G.2

/-- Union does not break permutation closure or split a signed fibre. -/
noncomputable def merge (F G : Item5Cutoff) : Item5Cutoff := by
  classical
  refine ⟨⟨fun j => (F.1.lattice j).merge (G.1.lattice j),
      fun j n => F.1.ordinary j n ∪ G.1.ordinary j n, ?_,
      fun j => F.1.sourceTrim j ∪ G.1.sourceTrim j⟩, F.2 ∪ G.2⟩
  intro j n π z
  simp only [Finset.mem_union, F.1.ordinary_closed j n π z, G.1.ordinary_closed j n π z]

theorem included_merge_left (F G : Item5Cutoff) : Included F (merge F G) :=
  ⟨fun _ => LatticeWindow.included_merge_left _ _, fun _ _ => Finset.subset_union_left,
    fun _ => Finset.subset_union_left, Finset.subset_union_left⟩

theorem included_merge_right (F G : Item5Cutoff) : Included G (merge F G) :=
  ⟨fun _ => LatticeWindow.included_merge_right _ _, fun _ _ => Finset.subset_union_right,
    fun _ => Finset.subset_union_right, Finset.subset_union_right⟩

/-- Used only to witness the empty set of occurrences on exhaustion. -/
def empty : Item5Cutoff := by
  refine ⟨⟨fun _ => ⟨fun _ => ∅, fun _ => ∅, ∅, fun _ => ∅⟩, fun _ _ => ∅,
    ?_, fun _ => ∅⟩, ∅⟩
  intro j n π z
  simp only [Finset.notMem_empty, iff_self]

end Item5Cutoff

namespace Item5AddressFamily

/-- Enlarging every cutoff preserves all previously selected occurrences. -/
def Nested (A : Item5AddressFamily) : Prop :=
  ∀ F G, F.Included G → A.select F ⊆ A.select G

theorem nested_single (z : ℂ) : (single z).Nested :=
  fun _ _ _ => Finset.Subset.rfl

theorem Nested.atOrdinaryEndpoint {A : Item5AddressFamily} (h : A.Nested) (s : Option ℕ) :
    (A.atOrdinaryEndpoint s).Nested := h

theorem Nested.withWickLinks {A : Item5AddressFamily} (h : A.Nested) (links : List Item5WickLink) :
    (A.withWickLinks links).Nested := h

theorem Nested.withEndpointLinks {A : Item5AddressFamily} (h : A.Nested) (links : List (Pt × Pt)) :
    (A.withEndpointLinks links).Nested := h

theorem Nested.scale {A : Item5AddressFamily} (h : A.Nested) (z : ℂ) : (A.scale z).Nested := h

theorem nested_bind {ι : Type} (window : Item5Cutoff → Finset ι)
    (A : ι → Item5AddressFamily)
    (hw : ∀ F G, F.Included G → window F ⊆ window G)
    (hA : ∀ i, (A i).Nested) : (bind window A).Nested :=
  fun F G h => Finset.sigma_mono (hw F G h) fun i => hA i F G h

theorem nested_product {ι : Type} [Fintype ι] (A : ι → Item5AddressFamily)
    (hA : ∀ i, (A i).Nested) : (product A).Nested := by
  classical
  intro F G h
  exact Fintype.piFinset_subset _ _ fun i => hA i F G h

/-- Every finite set of supported addresses is included in a single
common cutoff, with its complete signed fibres. -/
theorem exists_subset_supportedWindow (A : Item5AddressFamily) (hA : A.Nested)
    (S : Finset A.Supported) : ∃ F, S ⊆ A.supportedWindow F := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Item5Cutoff.empty, Finset.empty_subset _⟩
  | insert i S _ ih =>
    obtain ⟨F, hF⟩ := i.property
    obtain ⟨G, hG⟩ := ih
    refine ⟨F.merge G, ?_⟩
    intro k hk
    apply Finset.mem_subtype.mpr
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hA _ _ (Item5Cutoff.included_merge_left F G) hF
    · exact hA _ _ (Item5Cutoff.included_merge_right F G) (Finset.mem_subtype.mp (hG hk))

/-- A uniform finite absolute bound entails summability of the actual
signed coefficients, with no analytic identification of the sum required. -/
theorem summable_of_bounded_cutoffs (A : Item5AddressFamily) (hA : A.Nested)
    {C : ℝ} (hC : ∀ F, ∑ i ∈ A.select F, ‖A.coefficient i‖ ≤ C) :
    Summable fun i : A.Supported => A.coefficient i.val := by
  classical
  apply Summable.of_norm
  apply summable_of_sum_le (c := C) (fun _ => norm_nonneg _)
  intro S
  obtain ⟨F, hF⟩ := A.exists_subset_supportedWindow hA S
  refine (Finset.sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ => norm_nonneg _)).trans ?_
  have hsum : (∑ i ∈ A.supportedWindow F, ‖A.coefficient i.val‖) =
      ∑ i ∈ A.select F, ‖A.coefficient i‖ := by
    unfold supportedWindow
    exact Finset.sum_subtype_of_mem (fun i : A.Ix => ‖A.coefficient i‖) (fun _ hi => ⟨F, hi⟩)
  exact hsum.trans_le (hC F)

end Item5AddressFamily

end TiltedIsing.Impl.RG.Packet3
