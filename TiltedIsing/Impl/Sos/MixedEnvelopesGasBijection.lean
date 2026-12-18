-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesGasComponents

@[expose] public section
namespace TiltedIsing.Impl.Sos.EnlargedGas
open Set SimpleGraph
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
variable {α δ : Type*} [DecidableEq α] [DecidableEq δ]

/-- Independence of the actual base footprints before enlargement (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
def Compatible (base : α → Finset δ) (F : Finset α) : Prop :=
  (F : Set α).Pairwise (fun a b => Disjoint (base a) (base b))

/-- An enlarged connected summand, retaining all of its base atoms. -/
def IsSummand (base Q : α → Finset δ) (B : Finset α) : Prop :=
  B.Nonempty ∧ Compatible base B ∧ ((overlapGraph Q).induce (B : Set α)).Connected

/-- Independent enlarged groups with their actual atom states (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
def IsDecoration (base Q : α → Finset δ) (C : Finset (Finset α)) : Prop :=
  (∀ B ∈ C, IsSummand base Q B) ∧
    (C : Set (Finset α)).Pairwise (fun B D => Disjoint (mixedFamilyPattern Q B) (mixedFamilyPattern Q D))

/-- Grouping retains compatibility and gives disjoint enlarged union patterns. -/
theorem components_isDecoration (base Q : α → Finset δ) (F : Finset α)
    (hF : Compatible base F) : IsDecoration base Q (mixedComponents Q F) := by
  refine ⟨?_, ?_⟩
  · intro B hB
    obtain ⟨K, rfl⟩ := (mem_mixedComponents Q F B).mp hB
    refine ⟨mixedComponent_nonempty Q F K, ?_, mixedComponent_connected Q F K⟩
    intro a ha b hb hne
    exact hF (mixedComponent_subset Q F K ha) (mixedComponent_subset Q F K hb) hne
  · intro B hB D hD hne
    apply Finset.disjoint_left.mpr
    intro q hqB hqD
    obtain ⟨a, ha, hqa⟩ := Finset.mem_biUnion.mp hqB
    obtain ⟨b, hb, hqb⟩ := Finset.mem_biUnion.mp hqD
    have hp := (mixedComponents_isOverlapPartition Q F).2.2 hB hD hne a ha b hb
    exact Finset.disjoint_left.mp hp.2 hqa hqb

/-- A family of independent enlarged groups is a no-cross-edge partition of its atoms. -/
theorem IsDecoration.isOverlapPartition (base Q : α → Finset δ)
    (hne : ∀ a, (Q a).Nonempty) (C : Finset (Finset α)) (hC : IsDecoration base Q C) :
    IsOverlapPartition Q (C.biUnion id) C := by
  refine ⟨rfl, fun B hB => ⟨(hC.1 B hB).1, (hC.1 B hB).2.2⟩, ?_⟩
  intro B hB D hD hBD a ha b hb
  have hd := hC.2 hB hD hBD
  have hab : Disjoint (Q a) (Q b) := hd.mono
    (fun q hq => Finset.mem_biUnion.mpr ⟨a, ha, hq⟩)
    (fun q hq => Finset.mem_biUnion.mpr ⟨b, hb, hq⟩)
  refine ⟨?_, hab⟩
  intro he
  subst b
  obtain ⟨q, hq⟩ := hne a
  exact Finset.disjoint_left.mp hab hq hq

/-- Independent enlarged groups can always be reunited, because their base footprints are
subsets of their selected patterns. -/
theorem IsDecoration.union_compatible (base Q : α → Finset δ)
    (hsub : ∀ a, base a ⊆ Q a) (C : Finset (Finset α)) (hC : IsDecoration base Q C) :
    Compatible base (C.biUnion id) := by
  intro a ha b hb hne
  obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨D, hD, hbD⟩ := Finset.mem_biUnion.mp hb
  by_cases hBD : B = D
  · exact (hC.1 B hB).2.1 haB (hBD ▸ hbD) hne
  · exact (hC.2 hB hD hBD).mono
      (fun q hq => Finset.mem_biUnion.mpr ⟨a, haB, hsub a hq⟩)
      (fun q hq => Finset.mem_biUnion.mpr ⟨b, hbD, hsub b hq⟩)

/-- Canonical grouping and independent insertion are inverse on finite actual atom families.
This includes the empty family and uses no convergence assumption. -/
def componentEquiv (base Q : α → Finset δ) (hne : ∀ a, (Q a).Nonempty)
    (hsub : ∀ a, base a ⊆ Q a) :
    {F : Finset α // Compatible base F} ≃
      {C : Finset (Finset α) // IsDecoration base Q C} where
  toFun F := ⟨mixedComponents Q F.1, components_isDecoration base Q F.1 F.2⟩
  invFun C := ⟨C.1.biUnion id, C.2.union_compatible base Q hsub C.1⟩
  left_inv F := Subtype.ext (mixedComponents_union Q F.1)
  right_inv C := Subtype.ext
    (overlapPartition_unique Q (C.1.biUnion id) C.1
      (C.2.isOverlapPartition base Q hne C.1)).symm

/-- Weights factor exactly over the canonical groups. -/
theorem componentEquiv_weight (base Q : α → Finset δ) (hne : ∀ a, (Q a).Nonempty)
    (hsub : ∀ a, base a ⊆ Q a) (w : α → ENNReal)
    (F : {F : Finset α // Compatible base F}) :
    (∏ a ∈ F.1, w a) =
      ∏ B ∈ (componentEquiv base Q hne hsub F).1, ∏ a ∈ B, w a :=
  overlapPartition_weight Q w F.1 (mixedComponents Q F.1) (mixedComponents_isOverlapPartition Q F.1)

end
end TiltedIsing.Impl.Sos.EnlargedGas
end
