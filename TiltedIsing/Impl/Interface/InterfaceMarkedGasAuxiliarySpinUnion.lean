-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInnerNeighborhood
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnComponent
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.ColumnDisplacement

/-! # Exact changed spins under auxiliary history restriction

Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

private theorem rebase_changes_iff {Λ : Type} [AddCommGroup Λ]
    {P : Λ →+ Cube} {i : Fin 3} {τ : Cube → Bool}
    (D : Finset (CylAxisDefect P i τ)) (hD : CylAxisDefectFamilySeparated D)
    (ρ : Cube → Bool) (c : Cube)
    (hρ : ∀ d ∈ D, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support → ρ c = τ c) :
    rebaseCylAxisDefectPatch D hD ρ c ≠ ρ c ↔ ∃ d ∈ D, d.configuration c ≠ τ c := by
  constructor
  · intro hc
    unfold rebaseCylAxisDefectPatch at hc
    by_cases hs : ∃ d ∈ D, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support
    · obtain ⟨d, hd, hdc⟩ := hs
      rw [if_pos ⟨d, hd, hdc⟩,
        combineCylAxisDefectFamily_eq_on_support D hD d hd c hdc, hρ d hd hdc] at hc
      exact ⟨d, hd, hc⟩
    · exact (hc (if_neg hs)).elim
  · rintro ⟨d, hd, hc⟩
    have hdc := d.supportLiftEq ▸ axisDefectSupport_of_spin_ne i _ _ c hc
    unfold rebaseCylAxisDefectPatch
    rw [if_pos ⟨d, hd, hdc⟩, combineCylAxisDefectFamily_eq_on_support D hD d hd c hdc,
      hρ d hd hdc]
    exact hc

private theorem bool_eq_of_change_iff (a b r : Bool) (h : a ≠ r ↔ b ≠ r) : a = b := by
  cases a <;> cases b <;> cases r <;> simp_all

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "R" => auxiliaryReference S
local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "G" => cylInterfaceBaseOverlapGraph H F

private abbrev lowerBase (d : CylHistoryDefect H) : AuxiliaryHistoryBaseComponent X :=
  (G).connectedComponentMk (cylInterfaceLowerBaseObject H F d)

private abbrev verticalBase (d : ↥F) : AuxiliaryHistoryBaseComponent X :=
  (G).connectedComponentMk (Sum.inr d)

private theorem base_eq_of_common_face (a b : CylInterfaceBaseObject H F) (q : OrientedReferenceFace)
    (ha : q ∈ cylInterfaceBaseAssignedFootprint H F a)
    (hb : q ∈ cylInterfaceBaseAssignedFootprint H F b) :
    (G).connectedComponentMk a = (G).connectedComponentMk b := by
  by_cases h : a = b
  · rw [h]
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (show (G).Adj a b from ⟨h, q, ha, hb⟩)

private theorem auxiliaryCube_readFromOneBase
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) (z : Square) (k : ℤ) :
    let c : Cube := (z.1, z.2, k)
    ∃ B : Option (AuxiliaryHistoryBaseComponent X),
      (∀ a : CylHistoryOuterDefect H, a.val.configuration c ≠ (R) c →
        B = some (lowerBase X (Sum.inl a))) ∧
      (∀ g : CylHistoryInnerDefect H, g.val.configuration c ≠ (H).intermediate c →
        B = some (lowerBase X (Sum.inr g))) ∧
      (∀ d : ↥F, d.val.configuration c ≠ (H).finalSurface c →
        B = some (verticalBase X d)) := by
  let c : Cube := (z.1, z.2, k)
  let q := columnReferenceFace R z
  let T : Set (CylInterfaceBaseObject H F) := {o | q ∈ cylInterfaceBaseAssignedFootprint H F o}
  have hg := graphConfiguration_of_verticalAntitone R
    (auxiliaryReference_hasFiberEnds S 2 hS.ne') (auxiliaryReference_isMonotone S).2.2
  have hl (d : CylHistoryDefect H) (hd : cylHistoryDefectChangesColumn H z d) :
      cylInterfaceLowerBaseObject H F d ∈ T :=
    cylHistoryAssignedFootprint_subset_component H d
      (cylHistoryDefectChangesColumn_face_mem H hg z d hd)
  have hv (d : ↥F) (hd : d.val.configuration c ≠ (H).finalSurface c) :
      Sum.inr d ∈ T := by
    have hs := d.val.supportLiftEq ▸ axisDefectSupport_of_spin_ne 2 _ _ c hd
    have hz : z ∈ nbhd2 (cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.val.support) :=
      mem_nbhd2_of_sqStarDist_le hs (by simp [c, axisPlanePoint, sqStarDist_eq_supDist])
    exact ⟨columnReferenceFace_mem R hg z, hz, by
      simpa [q, columnReferenceFace, axisPlanePoint, TiltedIsing.unitVec] using hz⟩
  by_cases ht : T.Nonempty
  · obtain ⟨o, ho⟩ := ht
    have he (o' : CylInterfaceBaseObject H F) (ho' : o' ∈ T) :
        (G).connectedComponentMk o = (G).connectedComponentMk o' :=
      base_eq_of_common_face X o o' q ho ho'
    refine ⟨some ((G).connectedComponentMk o), ?_, ?_, ?_⟩
    · exact fun a ha => congrArg some (he _ (hl (Sum.inl a) ⟨k, ha⟩))
    · exact fun g hg' => congrArg some (he _ (hl (Sum.inr g) ⟨k, hg'⟩))
    · exact fun d hd => congrArg some (he _ (hv d hd))
  · refine ⟨none, ?_, ?_, ?_⟩
    · exact fun a ha => (ht ⟨_, hl (Sum.inl a) ⟨k, ha⟩⟩).elim
    · exact fun g hg' => (ht ⟨_, hl (Sum.inr g) ⟨k, hg'⟩⟩).elim
    · exact fun d hd => (ht ⟨_, hv d hd⟩).elim

private theorem restrict_eq_of_same_cube_membership
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (keep keep' : AuxiliaryHistoryBaseComponent X → Prop) (c : Cube)
    (ho : ∀ a : CylHistoryOuterDefect H, a.val.configuration c ≠ (R) c →
      (keep (lowerBase X (Sum.inl a)) ↔ keep' (lowerBase X (Sum.inl a))))
    (hi : ∀ g : CylHistoryInnerDefect H, g.val.configuration c ≠ (H).intermediate c →
      (keep (lowerBase X (Sum.inr g)) ↔ keep' (lowerBase X (Sum.inr g))))
    (hv : ∀ d : ↥F, d.val.configuration c ≠ (H).finalSurface c →
      (keep (verticalBase X d) ↔ keep' (verticalBase X d))) :
    cylInterfaceRestrictedInterface X.history keep c =
      cylInterfaceRestrictedInterface X.history keep' c := by
  have outer (p : AuxiliaryHistoryBaseComponent X → Prop) :
      cylInterfaceRestrictedIntermediate H F p c ≠ (R) c ↔
        ∃ a : CylHistoryOuterDefect H, a.val.configuration c ≠ (R) c ∧
          p (lowerBase X (Sum.inl a)) := by
    unfold cylInterfaceRestrictedIntermediate
    constructor
    · intro hc
      obtain ⟨a, ha, hchange⟩ := cyl_patch_changed_spin_member _ _ c hc
      obtain ⟨_, ha', hkeep⟩ := Finset.mem_filter.mp ha
      exact ⟨⟨a, ha'⟩, hchange, hkeep⟩
    · rintro ⟨a, ha, hkeep⟩
      exact cyl_patch_changed_spin_of_member _ _ a.val
        (Finset.mem_filter.mpr ⟨a.property, a.property, hkeep⟩) c ha
  have inner (p : AuxiliaryHistoryBaseComponent X → Prop) :
      cylInterfaceRestrictedOutput H F p c ≠ cylInterfaceRestrictedIntermediate H F p c ↔
        ∃ g : CylHistoryInnerDefect H, g.val.configuration c ≠ (H).intermediate c ∧
          p (lowerBase X (Sum.inr g)) := by
    unfold cylInterfaceRestrictedOutput
    rw [rebase_changes_iff]
    · constructor
      · rintro ⟨g, hg, hchange⟩
        obtain ⟨_, hg', hkeep⟩ := Finset.mem_filter.mp hg
        exact ⟨⟨g, hg'⟩, hchange, hkeep⟩
      · rintro ⟨g, hg, hkeep⟩
        exact ⟨g.val, Finset.mem_filter.mpr ⟨g.property, g.property, hkeep⟩, hg⟩
    · intro g hg hs
      obtain ⟨_, hg', hkeep⟩ := Finset.mem_filter.mp hg
      exact auxiliaryRestrictedIntermediate_innerNeighborhood_eq X p ⟨g, hg'⟩ hkeep c
        (mem_nbhd2_of_sqStarDist_le hs (by simp [sqStarDist_eq_supDist]))
  have vertical (p : AuxiliaryHistoryBaseComponent X → Prop) :
      cylInterfaceRestrictedInterface X.history p c ≠ cylInterfaceRestrictedOutput H F p c ↔
        ∃ d : ↥F, d.val.configuration c ≠ (H).finalSurface c ∧ p (verticalBase X d) := by
    unfold cylInterfaceRestrictedInterface
    rw [rebase_changes_iff]
    · constructor
      · rintro ⟨d, hd, hchange⟩
        obtain ⟨_, hd', hkeep⟩ := Finset.mem_filter.mp hd
        exact ⟨⟨d, hd'⟩, hchange, hkeep⟩
      · rintro ⟨d, hd, hkeep⟩
        exact ⟨d.val, Finset.mem_filter.mpr ⟨d.property, d.property, hkeep⟩, hd⟩
    · intro d hd hs
      obtain ⟨_, hd', hkeep⟩ := Finset.mem_filter.mp hd
      obtain ⟨x, y, k⟩ := c
      exact (auxiliaryRestrictedLower_neighborhood_eq X hS p ⟨d, hd'⟩ hkeep (x, y)
        (mem_nbhd2_of_sqStarDist_le hs (by simp [axisPlanePoint, sqStarDist_eq_supDist])) k).2
  have hout := bool_eq_of_change_iff _ _ ((R) c) ((outer _).trans
    ((exists_congr fun a => and_congr_right (ho a)).trans (outer _).symm))
  have hin : cylInterfaceRestrictedOutput H F keep c = cylInterfaceRestrictedOutput H F keep' c := by
    apply bool_eq_of_change_iff _ _ (cylInterfaceRestrictedIntermediate H F keep c)
    rw [inner, hout, inner]
    exact exists_congr fun g => and_congr_right (hi g)
  apply bool_eq_of_change_iff _ _ (cylInterfaceRestrictedOutput H F keep c)
  rw [vertical, hin, vertical]
  exact exists_congr fun d => and_congr_right (hv d)

/-- In any active auxiliary sector the changed spins of a selected subfamily are exactly
the union of the changed spins of its isolated base components. -/
theorem auxiliaryRestrictedInterface_changed_iff
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (keep : AuxiliaryHistoryBaseComponent X → Prop) (c : Cube) :
    cylInterfaceRestrictedInterface X.history keep c ≠ (R) c ↔
      ∃ B : AuxiliaryHistoryBaseComponent X, keep B ∧
        cylInterfaceRestrictedInterface X.history (fun D => D = B) c ≠ (R) c := by
  constructor
  · intro hc
    obtain ⟨B, hB, he⟩ := auxiliaryRestrictedInterface_owner X keep c hc
    exact ⟨B, hB, fun h => hc (he.symm.trans h)⟩
  · rintro ⟨B, hB, hc⟩
    obtain ⟨x, y, k⟩ := c
    obtain ⟨o, ho, hi, hv⟩ := auxiliaryCube_readFromOneBase X hS (x, y) k
    by_cases he : o = some B
    · have eqKeep (D : AuxiliaryHistoryBaseComponent X) (hD : o = some D) :
          keep D ↔ D = B := by
        have h := Option.some.inj (hD.symm.trans he)
        exact ⟨fun _ => h, fun hd => hd ▸ hB⟩
      have heq := restrict_eq_of_same_cube_membership X hS keep (fun D => D = B) (x, y, k)
        (fun a ha => eqKeep _ (ho a ha)) (fun g hg => eqKeep _ (hi g hg))
        (fun d hd => eqKeep _ (hv d hd))
      exact fun h => hc (heq.symm.trans h)
    · have noKeep (D : AuxiliaryHistoryBaseComponent X) (hD : o = some D) :
          D = B ↔ False := iff_false_intro fun hb => he (hD.trans (congrArg some hb))
      have heq := restrict_eq_of_same_cube_membership X hS (fun D => D = B) (fun _ => False)
        (x, y, k) (fun a ha => noKeep _ (ho a ha)) (fun g hg => noKeep _ (hi g hg))
        (fun d hd => noKeep _ (hv d hd))
      exact (hc (heq.trans (congrFun (auxiliaryRestrictedInterface_none X) _))).elim

end
end TiltedIsing.Impl.Interface
