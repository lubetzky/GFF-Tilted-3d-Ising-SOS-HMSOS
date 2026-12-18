-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.InteractionCostGasSetup
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic

/-! # Switching copy colors on union components

See the proof of Proposition 6.9 [`prop:pi_decay`]. The graph uses the union of the two copies' polymer
types. If a type occurs in both copies, its two occurrences are
incompatible (its support is nonempty), and are exchanged together.
Thus this graph has the same components as the occurrence graph after
identifying those two occurrences; multiplicities remain in the weights.
-/

@[expose] public section
namespace TiltedIsing.Impl.Tetris
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Compatibility is symmetric, with the square-star adjacency. -/
theorem gasSupportsCompatible_symm {Λ : Finset Square} {D E : GasPolymer Λ}
    (h : GasSupportsCompatible D E) : GasSupportsCompatible E D := by
  refine ⟨(Finset.inter_comm _ _).trans h.1, ?_⟩
  intro y hy x hx hxy
  exact h.2 x hx y hy (sqStarGraph.adj_symm hxy)

/-- The uncolored graph of present polymer types, the proof of Proposition 6.9 [`prop:pi_decay`]. -/
def gasUnionGraph {Λ : Finset Square} (U : Finset (GasPolymer Λ)) :
    SimpleGraph (GasPolymer Λ) where
  Adj D E := D ≠ E ∧ D ∈ U ∧ E ∈ U ∧ ¬ GasSupportsCompatible D E
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1,
    fun he => h.2.2.2 (gasSupportsCompatible_symm he)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- All present types in components meeting the observable type set A,
the proof of Proposition 6.9 [`prop:pi_decay`]. Paths are in the present union graph. -/
def gasSwitchSelection {Λ : Finset Square} (U A : Finset (GasPolymer Λ)) :
    Finset (GasPolymer Λ) :=
  U.filter fun D => ∃ E ∈ A, (gasUnionGraph U).Reachable E D

/-- Every present observable type belongs to a selected component. -/
theorem gasSwitchSelection_of_mem {Λ : Finset Square} (U A : Finset (GasPolymer Λ))
    {D : GasPolymer Λ} (hD : D ∈ U) (hA : D ∈ A) : D ∈ gasSwitchSelection U A := by
  exact Finset.mem_filter.mpr ⟨hD, D, hA, SimpleGraph.Reachable.refl _⟩

/-- Selected components have no incompatibility edge to unselected present types. -/
theorem gasSwitchSelection_cross {Λ : Finset Square} (U A : Finset (GasPolymer Λ))
    {D E : GasPolymer Λ} (hD : D ∈ gasSwitchSelection U A) (hE : E ∈ U)
    (hne : E ∉ gasSwitchSelection U A) : GasSupportsCompatible D E := by
  by_contra hbad
  have hDE : D ≠ E := by intro he; subst E; exact hne hD
  obtain ⟨hDU, a, ha, hpath⟩ := Finset.mem_filter.mp hD
  have hedge : (gasUnionGraph U).Adj D E := ⟨hDE, hDU, hE, hbad⟩
  exact hne (Finset.mem_filter.mpr ⟨hE, a, ha, hpath.trans hedge.reachable⟩)

/-- The first color after swapping the types in S, the proof of Proposition 6.9 [`prop:pi_decay`]. -/
def gasSwapPart {Λ : Finset Square} (S F G : Finset (GasPolymer Λ)) :
    Finset (GasPolymer Λ) := (F \ S) ∪ (G ∩ S)

/-- Swapping preserves the uncolored union. -/
theorem gasSwapPart_union {Λ : Finset Square} (S F G : Finset (GasPolymer Λ)) :
    gasSwapPart S F G ∪ gasSwapPart S G F = F ∪ G := by
  ext D
  simp only [gasSwapPart, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- Swapping a fixed selection twice recovers each color. -/
theorem gasSwapPart_involutive {Λ : Finset Square} (S F G : Finset (GasPolymer Λ)) :
    gasSwapPart S (gasSwapPart S F G) (gasSwapPart S G F) = F := by
  ext D
  simp only [gasSwapPart, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- The two resulting color families are compatible internally, because every
cross-color pair would cross the selected-component boundary. -/
theorem gasSwapPart_compatible {Λ : Finset Square} (A : Finset (GasPolymer Λ))
    (F G : GasFamily Λ) :
    (gasSwapPart (gasSwitchSelection (F.val ∪ G.val) A) F.val G.val :
      Set (GasPolymer Λ)).Pairwise GasSupportsCompatible := by
  intro D hD E hE hne
  rcases Finset.mem_union.mp hD with hD | hD <;>
    rcases Finset.mem_union.mp hE with hE | hE
  · exact F.property (Finset.mem_sdiff.mp hD).1 (Finset.mem_sdiff.mp hE).1 hne
  · exact gasSupportsCompatible_symm (gasSwitchSelection_cross _ _
      (Finset.mem_inter.mp hE).2
      (Finset.mem_union_left _ (Finset.mem_sdiff.mp hD).1)
      (Finset.mem_sdiff.mp hD).2)
  · exact gasSwitchSelection_cross _ _ (Finset.mem_inter.mp hD).2
      (Finset.mem_union_left _ (Finset.mem_sdiff.mp hE).1)
      (Finset.mem_sdiff.mp hE).2
  · exact G.property (Finset.mem_inter.mp hD).1 (Finset.mem_inter.mp hE).1 hne

/-- Copy swapping preserves the full product activity, including types
that occur once in each copy (the proof of Proposition 6.9 [`prop:pi_decay`]). -/
theorem gasSwapPart_weight {Λ : Finset Square} (z : GasPolymer Λ → NNReal)
    (S F G : Finset (GasPolymer Λ)) :
    (∏ D ∈ gasSwapPart S F G, (z D : ENNReal)) *
        (∏ D ∈ gasSwapPart S G F, (z D : ENNReal)) =
      (∏ D ∈ F, (z D : ENNReal)) * (∏ D ∈ G, (z D : ENNReal)) := by
  have hd (X Y : Finset (GasPolymer Λ)) : Disjoint (X \ S) (Y ∩ S) := by
    apply Finset.disjoint_left.mpr
    intro D hD hE
    exact (Finset.mem_sdiff.mp hD).2 (Finset.mem_inter.mp hE).2
  simp only [gasSwapPart, Finset.prod_union (hd _ _)]
  have hf : (∏ D ∈ F \ S, (z D : ENNReal)) * (∏ D ∈ F ∩ S, (z D : ENNReal)) =
      ∏ D ∈ F, (z D : ENNReal) := by
    rw [← Finset.prod_union (hd F F)]
    congr 1
    ext D
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hg : (∏ D ∈ G \ S, (z D : ENNReal)) * (∏ D ∈ G ∩ S, (z D : ENNReal)) =
      ∏ D ∈ G, (z D : ENNReal) := by
    rw [← Finset.prod_union (hd G G)]
    congr 1
    ext D
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  calc
    _ = ((∏ D ∈ F \ S, (z D : ENNReal)) * (∏ D ∈ F ∩ S, (z D : ENNReal))) *
        ((∏ D ∈ G \ S, (z D : ENNReal)) * (∏ D ∈ G ∩ S, (z D : ENNReal))) := by ac_rfl
    _ = _ := by rw [hf, hg]

/-- Compatible families restricted to an allowed polymer-type family,
the proof of Proposition 6.9 [`prop:pi_decay`]. -/
abbrev GasAllowedFamily {Λ : Finset Square} (L : Finset (GasPolymer Λ)) :=
  {F : GasFamily Λ // F.val ⊆ L}

instance gasAllowedFamilyFinite {Λ : Finset Square} (L : Finset (GasPolymer Λ)) :
    Finite (GasAllowedFamily L) := inferInstance

/-- Two samples with possibly different allowed families and common activities. -/
abbrev GasAllowedPair {Λ : Finset Square} (L M : Finset (GasPolymer Λ)) :=
  GasAllowedFamily L × GasAllowedFamily M

/-- The exceptional event: a selected union component contains a type
allowed in just one gas (the proof of Proposition 6.9 [`prop:pi_decay`]). -/
def gasSwitchExceptional {Λ : Finset Square} {L M : Finset (GasPolymer Λ)}
    (A : Finset (GasPolymer Λ)) (p : GasAllowedPair L M) : Prop :=
  ¬ gasSwitchSelection (p.1.val.val ∪ p.2.val.val) A ⊆ L ∩ M

/-- Swap outside the exceptional event, and do nothing on it,
as required by the proof of Proposition 6.9 [`prop:pi_decay`]. -/
def gasColoredSwitch {Λ : Finset Square} {L M : Finset (GasPolymer Λ)}
    (A : Finset (GasPolymer Λ)) (p : GasAllowedPair L M) : GasAllowedPair L M := by
  by_cases he : gasSwitchExceptional A p
  · exact p
  · have hs : gasSwitchSelection (p.1.val.val ∪ p.2.val.val) A ⊆ L ∩ M :=
      Classical.not_not.mp he
    refine (⟨⟨gasSwapPart (gasSwitchSelection (p.1.val.val ∪ p.2.val.val) A)
      p.1.val.val p.2.val.val, gasSwapPart_compatible A p.1.val p.2.val⟩, ?_⟩,
      ⟨⟨gasSwapPart (gasSwitchSelection (p.1.val.val ∪ p.2.val.val) A)
      p.2.val.val p.1.val.val, ?_⟩, ?_⟩)
    · intro D hD
      rcases Finset.mem_union.mp hD with hD | hD
      · exact p.1.property (Finset.mem_sdiff.mp hD).1
      · exact (Finset.mem_inter.mp (hs (Finset.mem_inter.mp hD).2)).1
    · simpa only [Finset.union_comm p.2.val.val p.1.val.val] using
        gasSwapPart_compatible A p.2.val p.1.val
    · intro D hD
      rcases Finset.mem_union.mp hD with hD | hD
      · exact p.2.property (Finset.mem_sdiff.mp hD).1
      · exact (Finset.mem_inter.mp (hs (Finset.mem_inter.mp hD).2)).2

/-- The switch leaves the uncolored union unchanged. -/
theorem gasColoredSwitch_union {Λ : Finset Square} {L M : Finset (GasPolymer Λ)}
    (A : Finset (GasPolymer Λ)) (p : GasAllowedPair L M) :
    (gasColoredSwitch A p).1.val.val ∪ (gasColoredSwitch A p).2.val.val =
      p.1.val.val ∪ p.2.val.val := by
  by_cases he : gasSwitchExceptional A p
  · simp [gasColoredSwitch, he]
  · simp only [gasColoredSwitch, dif_neg he]
    exact gasSwapPart_union _ _ _

/-- The exceptional event is invariant under the switch. -/
theorem gasColoredSwitch_exceptional {Λ : Finset Square} {L M : Finset (GasPolymer Λ)}
    (A : Finset (GasPolymer Λ)) (p : GasAllowedPair L M) :
    gasSwitchExceptional A (gasColoredSwitch A p) ↔ gasSwitchExceptional A p := by
  simp only [gasSwitchExceptional, gasColoredSwitch_union]

/-- Color swapping on the selected union components is an involution. -/
theorem gasColoredSwitch_involutive {Λ : Finset Square} {L M : Finset (GasPolymer Λ)}
    (A : Finset (GasPolymer Λ)) : Function.Involutive (gasColoredSwitch (L := L) (M := M) A) := by
  intro p
  by_cases he : gasSwitchExceptional A p
  · simp [gasColoredSwitch, he]
  · have he' : ¬ gasSwitchExceptional A (gasColoredSwitch A p) :=
      (gasColoredSwitch_exceptional A p).not.mpr he
    conv_lhs => rw [gasColoredSwitch, dif_neg he']
    simp only [gasColoredSwitch_union]
    apply Prod.ext <;> apply Subtype.ext <;> apply Subtype.ext
    all_goals
      simp only [gasColoredSwitch, dif_neg he, gasSwapPart_involutive]

/-- The pair weight is unchanged, for arbitrary common activities. -/
theorem gasColoredSwitch_weight {Λ : Finset Square} {L M : Finset (GasPolymer Λ)}
    (z : GasPolymer Λ → NNReal) (A : Finset (GasPolymer Λ)) (p : GasAllowedPair L M) :
    finiteGasFamilyWeight z (gasColoredSwitch A p).1.val *
        finiteGasFamilyWeight z (gasColoredSwitch A p).2.val =
      finiteGasFamilyWeight z p.1.val * finiteGasFamilyWeight z p.2.val := by
  by_cases he : gasSwitchExceptional A p
  · simp [gasColoredSwitch, he]
  · simp only [gasColoredSwitch, dif_neg he, finiteGasFamilyWeight]
    exact gasSwapPart_weight z _ _ _

/-- Every observable type changes copy off the exceptional event. -/
theorem gasColoredSwitch_observableTypes {Λ : Finset Square}
    {L M : Finset (GasPolymer Λ)} (A : Finset (GasPolymer Λ))
    (p : GasAllowedPair L M) (he : ¬ gasSwitchExceptional A p) :
    (gasColoredSwitch A p).1.val.val ∩ A = p.2.val.val ∩ A ∧
    (gasColoredSwitch A p).2.val.val ∩ A = p.1.val.val ∩ A := by
  have hall {D : GasPolymer Λ} (hD : D ∈ p.1.val.val ∪ p.2.val.val) (hA : D ∈ A) :=
    gasSwitchSelection_of_mem _ _ hD hA
  constructor <;> ext D
  all_goals
    simp only [gasColoredSwitch, dif_neg he, gasSwapPart, Finset.mem_inter,
      Finset.mem_union, Finset.mem_sdiff]
    by_cases hA : D ∈ A
    · have hF (hD : D ∈ p.1.val.val) := hall (Finset.mem_union_left _ hD) hA
      have hG (hD : D ∈ p.2.val.val) := hall (Finset.mem_union_right _ hD) hA
      tauto
    · tauto

end
end TiltedIsing.Impl.Tetris
