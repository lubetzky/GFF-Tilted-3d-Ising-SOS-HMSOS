-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.ColoredSwitchTypes
import Mathlib.Tactic

/-! # Relation-parametric contour gas switching

The proof of the full-type switching construction, specialized to
an arbitrary symmetric hard-core relation. This supplies the Ising
plaquette carrier required in the proof of Proposition 6.25 [`prop:ising-contour-kernel`]; no square-support
representation or alternative contour geometry is introduced.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Hard-core types with an arbitrary symmetric compatibility relation.
This carrier admits the Ising plaquette gas without representing its types
by two-dimensional square supports (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
structure ContourGasCarrier where
  Carrier : Type
  compatible : Carrier → Carrier → Prop
  compatible_symm : Symmetric compatible

namespace ContourGas
variable {G : ContourGasCarrier}

/-- Compatibility of the full contour types. -/
def Compatible (G : ContourGasCarrier) (D E : G.Carrier) : Prop :=
  G.compatible D E

/-- Present full-type families are finite and internally compatible. -/
abbrev Family (G : ContourGasCarrier) :=
  {F : Finset G.Carrier // (F : Set G.Carrier).Pairwise (Compatible G)}

/-- Full-type product activity, with internal states retained. -/
def familyWeight (G : ContourGasCarrier) (z : G.Carrier → NNReal) (F : Family G) : ENNReal :=
  ∏ D ∈ F.val, (z D : ENNReal)

theorem compatible_symm {D E : G.Carrier} (h : Compatible G D E) : Compatible G E D :=
  G.compatible_symm h

/-- The uncolored graph of present polymer types, the proof of Proposition 6.9 [`prop:pi_decay`]. -/
def gasUnionGraph (U : Finset (G.Carrier)) :
    SimpleGraph (G.Carrier) where
  Adj D E := D ≠ E ∧ D ∈ U ∧ E ∈ U ∧ ¬ Compatible G D E
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1,
    fun he => h.2.2.2 (compatible_symm (G := G) he)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- All present types in components meeting the observable type set A,
the proof of Proposition 6.9 [`prop:pi_decay`]. Paths are in the present union graph. -/
def gasSwitchSelection (U : Finset G.Carrier) (A : Set G.Carrier) :
    Finset (G.Carrier) :=
  U.filter fun D => ∃ E ∈ A, (gasUnionGraph (G := G) U).Reachable E D

/-- Every present observable type belongs to a selected component. -/
theorem gasSwitchSelection_of_mem (U : Finset G.Carrier) (A : Set G.Carrier)
    {D : G.Carrier} (hD : D ∈ U) (hA : D ∈ A) : D ∈ gasSwitchSelection (G := G) U A := by
  exact Finset.mem_filter.mpr ⟨hD, D, hA, SimpleGraph.Reachable.refl _⟩

/-- Selected components have no incompatibility edge to unselected present types. -/
theorem gasSwitchSelection_cross (U : Finset G.Carrier) (A : Set G.Carrier)
    {D E : G.Carrier} (hD : D ∈ gasSwitchSelection (G := G) U A) (hE : E ∈ U)
    (hne : E ∉ gasSwitchSelection (G := G) U A) : Compatible G D E := by
  by_contra hbad
  have hDE : D ≠ E := by intro he; subst E; exact hne hD
  obtain ⟨hDU, a, ha, hpath⟩ := Finset.mem_filter.mp hD
  have hedge : (gasUnionGraph (G := G) U).Adj D E := ⟨hDE, hDU, hE, hbad⟩
  exact hne (Finset.mem_filter.mpr ⟨hE, a, ha, hpath.trans hedge.reachable⟩)

/-- The first color after swapping the types in S, the proof of Proposition 6.9 [`prop:pi_decay`]. -/
def gasSwapPart (S F H : Finset (G.Carrier)) :
    Finset (G.Carrier) := (F \ S) ∪ (H ∩ S)

/-- Swapping preserves the uncolored union. -/
theorem gasSwapPart_union (S F H : Finset (G.Carrier)) :
    gasSwapPart (G := G) S F H ∪ gasSwapPart (G := G) S H F = F ∪ H := by
  ext D
  simp only [gasSwapPart, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- Swapping a fixed selection twice recovers each color. -/
theorem gasSwapPart_involutive (S F H : Finset (G.Carrier)) :
    gasSwapPart (G := G) S (gasSwapPart (G := G) S F H) (gasSwapPart (G := G) S H F) = F := by
  ext D
  simp only [gasSwapPart, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- The two resulting color families are compatible internally, because every
cross-color pair would cross the selected-component boundary. -/
theorem gasSwapPart_compatible (A : Set G.Carrier)
    (F H : Family G) :
    (gasSwapPart (G := G) (gasSwitchSelection (G := G) (F.val ∪ H.val) A) F.val H.val :
      Set (G.Carrier)).Pairwise (Compatible G) := by
  intro D hD E hE hne
  rcases Finset.mem_union.mp hD with hD | hD <;>
    rcases Finset.mem_union.mp hE with hE | hE
  · exact F.property (Finset.mem_sdiff.mp hD).1 (Finset.mem_sdiff.mp hE).1 hne
  · exact compatible_symm (G := G) (gasSwitchSelection_cross (G := G) _ _
      (Finset.mem_inter.mp hE).2
      (Finset.mem_union_left _ (Finset.mem_sdiff.mp hD).1)
      (Finset.mem_sdiff.mp hD).2)
  · exact gasSwitchSelection_cross (G := G) _ _ (Finset.mem_inter.mp hD).2
      (Finset.mem_union_left _ (Finset.mem_sdiff.mp hE).1)
      (Finset.mem_sdiff.mp hE).2
  · exact H.property (Finset.mem_inter.mp hD).1 (Finset.mem_inter.mp hE).1 hne

/-- Copy swapping preserves the full product activity, including types
that occur once in each copy (the proof of Proposition 6.9 [`prop:pi_decay`]). -/
theorem gasSwapPart_weight (z : G.Carrier → NNReal)
    (S F H : Finset (G.Carrier)) :
    (∏ D ∈ gasSwapPart (G := G) S F H, (z D : ENNReal)) *
        (∏ D ∈ gasSwapPart (G := G) S H F, (z D : ENNReal)) =
      (∏ D ∈ F, (z D : ENNReal)) * (∏ D ∈ H, (z D : ENNReal)) := by
  have hd (X Y : Finset (G.Carrier)) : Disjoint (X \ S) (Y ∩ S) := by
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
  have hg : (∏ D ∈ H \ S, (z D : ENNReal)) * (∏ D ∈ H ∩ S, (z D : ENNReal)) =
      ∏ D ∈ H, (z D : ENNReal) := by
    rw [← Finset.prod_union (hd H H)]
    congr 1
    ext D
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  calc
    _ = ((∏ D ∈ F \ S, (z D : ENNReal)) * (∏ D ∈ F ∩ S, (z D : ENNReal))) *
        ((∏ D ∈ H \ S, (z D : ENNReal)) * (∏ D ∈ H ∩ S, (z D : ENNReal))) := by ac_rfl
    _ = _ := by rw [hf, hg]

/-- Compatible families restricted to an allowed polymer-type family,
the proof of Proposition 6.9 [`prop:pi_decay`]. -/
abbrev GasAllowedFamily (L : Set G.Carrier) :=
  {F : Family G // (F.val : Set G.Carrier) ⊆ L}


/-- Two samples with possibly different allowed families and common activities. -/
abbrev GasAllowedPair (L M : Set G.Carrier) :=
  GasAllowedFamily (G := G) L × GasAllowedFamily (G := G) M

/-- The exceptional event: a selected union component contains a type
allowed in just one gas (the proof of Proposition 6.9 [`prop:pi_decay`]). -/
def gasSwitchExceptional {L M : Set G.Carrier}
    (A : Set G.Carrier) (p : GasAllowedPair (G := G) L M) : Prop :=
  ¬ (gasSwitchSelection (G := G) (p.1.val.val ∪ p.2.val.val) A : Set G.Carrier) ⊆ L ∩ M

/-- Swap outside the exceptional event, and do nothing on it,
as required by the proof of Proposition 6.9 [`prop:pi_decay`]. -/
def gasColoredSwitch {L M : Set G.Carrier}
    (A : Set G.Carrier) (p : GasAllowedPair (G := G) L M) : GasAllowedPair (G := G) L M := by
  by_cases he : gasSwitchExceptional (G := G) A p
  · exact p
  · have hs : (gasSwitchSelection (G := G) (p.1.val.val ∪ p.2.val.val) A : Set G.Carrier) ⊆ L ∩ M :=
      Classical.not_not.mp he
    refine (⟨⟨gasSwapPart (G := G) (gasSwitchSelection (G := G) (p.1.val.val ∪ p.2.val.val) A)
      p.1.val.val p.2.val.val, gasSwapPart_compatible (G := G) A p.1.val p.2.val⟩, ?_⟩,
      ⟨⟨gasSwapPart (G := G) (gasSwitchSelection (G := G) (p.1.val.val ∪ p.2.val.val) A)
      p.2.val.val p.1.val.val, ?_⟩, ?_⟩)
    · intro D hD
      rcases Finset.mem_union.mp hD with hD | hD
      · exact p.1.property (Finset.mem_sdiff.mp hD).1
      · exact (hs (Finset.mem_inter.mp hD).2).1
    · simpa only [Finset.union_comm p.2.val.val p.1.val.val] using
        gasSwapPart_compatible (G := G) A p.2.val p.1.val
    · intro D hD
      rcases Finset.mem_union.mp hD with hD | hD
      · exact p.2.property (Finset.mem_sdiff.mp hD).1
      · exact (hs (Finset.mem_inter.mp hD).2).2

/-- The switch leaves the uncolored union unchanged. -/
theorem gasColoredSwitch_union {L M : Set G.Carrier}
    (A : Set G.Carrier) (p : GasAllowedPair (G := G) L M) :
    (gasColoredSwitch (G := G) A p).1.val.val ∪ (gasColoredSwitch (G := G) A p).2.val.val =
      p.1.val.val ∪ p.2.val.val := by
  by_cases he : gasSwitchExceptional (G := G) A p
  · simp [gasColoredSwitch, he]
  · simp only [gasColoredSwitch, dif_neg he]
    exact gasSwapPart_union (G := G) _ _ _

/-- The exceptional event is invariant under the switch. -/
theorem gasColoredSwitch_exceptional {L M : Set G.Carrier}
    (A : Set G.Carrier) (p : GasAllowedPair (G := G) L M) :
    gasSwitchExceptional (G := G) A (gasColoredSwitch (G := G) A p) ↔ gasSwitchExceptional (G := G) A p := by
  simp only [gasSwitchExceptional, gasColoredSwitch_union (G := G)]

/-- Color swapping on the selected union components is an involution. -/
theorem gasColoredSwitch_involutive {L M : Set G.Carrier}
    (A : Set G.Carrier) : Function.Involutive (gasColoredSwitch (G := G) (L := L) (M := M) A) := by
  intro p
  by_cases he : gasSwitchExceptional (G := G) A p
  · simp [gasColoredSwitch, he]
  · have he' : ¬ gasSwitchExceptional (G := G) A (gasColoredSwitch (G := G) A p) :=
      (gasColoredSwitch_exceptional (G := G) A p).not.mpr he
    conv_lhs => rw [gasColoredSwitch, dif_neg he']
    simp only [gasColoredSwitch_union (G := G)]
    apply Prod.ext <;> apply Subtype.ext <;> apply Subtype.ext
    all_goals
      simp only [gasColoredSwitch, dif_neg he, gasSwapPart_involutive (G := G)]

/-- The pair weight is unchanged, for arbitrary common activities. -/
theorem gasColoredSwitch_weight {L M : Set G.Carrier}
    (z : G.Carrier → NNReal) (A : Set G.Carrier) (p : GasAllowedPair (G := G) L M) :
    familyWeight G z (gasColoredSwitch (G := G) A p).1.val *
        familyWeight G z (gasColoredSwitch (G := G) A p).2.val =
      familyWeight G z p.1.val * familyWeight G z p.2.val := by
  by_cases he : gasSwitchExceptional (G := G) A p
  · simp [gasColoredSwitch, he]
  · simp only [gasColoredSwitch, dif_neg he, familyWeight]
    exact gasSwapPart_weight (G := G) z _ _ _

/-- Every observable type changes copy off the exceptional event. -/
theorem gasColoredSwitch_observableTypes
    {L M : Set G.Carrier} (A : Set G.Carrier)
    (p : GasAllowedPair (G := G) L M) (he : ¬ gasSwitchExceptional (G := G) A p) :
    ((gasColoredSwitch (G := G) A p).1.val.val : Set G.Carrier) ∩ A = (p.2.val.val : Set G.Carrier) ∩ A ∧
    ((gasColoredSwitch (G := G) A p).2.val.val : Set G.Carrier) ∩ A = (p.1.val.val : Set G.Carrier) ∩ A := by
  have hall {D : G.Carrier} (hD : D ∈ p.1.val.val ∪ p.2.val.val) (hA : D ∈ A) :=
    gasSwitchSelection_of_mem (G := G) _ _ hD hA
  constructor <;> ext D
  all_goals
    simp only [gasColoredSwitch, dif_neg he, gasSwapPart, Set.mem_inter_iff, Finset.mem_coe,
      Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    by_cases hA : D ∈ A
    · have hF (hD : D ∈ p.1.val.val) := hall (Finset.mem_union_left _ hD) hA
      have hG (hD : D ∈ p.2.val.val) := hall (Finset.mem_union_right _ hD) hA
      tauto
    · tauto


end ContourGas
end
end TiltedIsing.Impl.Ising
