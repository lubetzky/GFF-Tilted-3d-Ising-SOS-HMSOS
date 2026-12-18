-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryBinaryExpanded
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHistoryReadback
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnComponent
import TiltedIsing.Impl.Interface.ColumnDisplacement

/-! # Exact normalized-block carrier of the revised auxiliary gas

Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]. Independent isolated blocks
reconstruct a unique actual auxiliary history.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

section SpinReadout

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
local notation "G" => cylLiftFirstInterfaceBaseOverlapGraph H F

private abbrev lowerBase (d : CylHistoryDefect H) : AuxiliaryLiftFirstBaseComponent X :=
  (G).connectedComponentMk (cylLiftFirstInterfaceLowerBaseObject H F d)

private abbrev verticalBase (d : ↥F) : AuxiliaryLiftFirstBaseComponent X :=
  (G).connectedComponentMk (Sum.inr d)

private theorem base_eq_of_common_face (a b : CylLiftFirstInterfaceBaseObject H F) (q : OrientedReferenceFace)
    (ha : q ∈ cylLiftFirstInterfaceBaseAssignedFootprint H F a)
    (hb : q ∈ cylLiftFirstInterfaceBaseAssignedFootprint H F b) :
    (G).connectedComponentMk a = (G).connectedComponentMk b := by
  by_cases h : a = b
  · rw [h]
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (show (G).Adj a b from ⟨h, q, ha, hb⟩)

private theorem auxiliaryCube_readFromOneBase
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) (z : Square) (k : ℤ) :
    let c : Cube := (z.1, z.2, k)
    ∃ B : Option (AuxiliaryLiftFirstBaseComponent X),
      (∀ a : CylHistoryOuterDefect H, a.val.configuration c ≠ (R) c →
        B = some (lowerBase X (Sum.inl a))) ∧
      (∀ g : CylHistoryInnerDefect H, g.val.configuration c ≠ (H).intermediate c →
        B = some (lowerBase X (Sum.inr g))) ∧
      (∀ d : ↥F, d.val.configuration c ≠ (H).finalSurface c →
        B = some (verticalBase X d)) := by
  let c : Cube := (z.1, z.2, k)
  let q := columnReferenceFace R z
  let T : Set (CylLiftFirstInterfaceBaseObject H F) := {o | q ∈ cylLiftFirstInterfaceBaseAssignedFootprint H F o}
  have hg := graphConfiguration_of_verticalAntitone R
    (auxiliaryReference_hasFiberEnds S 2 hS.ne') (auxiliaryReference_isMonotone S).2.2
  have hl (d : CylHistoryDefect H) (hd : cylHistoryDefectChangesColumn H z d) :
      cylLiftFirstInterfaceLowerBaseObject H F d ∈ T :=
    Set.mem_iUnion₂.mpr ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl,
      cylLiftFirstHistoryDefectChangesColumn_face_mem H hg z d hd⟩
  have hv (d : ↥F) (hd : d.val.configuration c ≠ (H).finalSurface c) :
      Sum.inr d ∈ T := by
    have hs := d.val.supportLiftEq ▸ axisDefectSupport_of_spin_ne 2 _ _ c hd
    have hz : z ∈ nbhd2 (cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.val.support) :=
      mem_nbhd2_of_sqStarDist_le hs (by simp [c, axisPlanePoint, sqStarDist_eq_supDist])
    exact (cylLiftFirst_dot_mem_iff (auxiliaryPeriodMap S) 2 R d.val.support _ true).mpr
      ⟨columnReferenceFace_mem R hg z, hz, by
        simpa [q, columnReferenceFace, axisPlanePoint, TiltedIsing.unitVec] using hz⟩
  by_cases ht : T.Nonempty
  · obtain ⟨o, ho⟩ := ht
    have he (o' : CylLiftFirstInterfaceBaseObject H F) (ho' : o' ∈ T) :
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
    (keep keep' : AuxiliaryLiftFirstBaseComponent X → Prop) (c : Cube)
    (ho : ∀ a : CylHistoryOuterDefect H, a.val.configuration c ≠ (R) c →
      (keep (lowerBase X (Sum.inl a)) ↔ keep' (lowerBase X (Sum.inl a))))
    (hi : ∀ g : CylHistoryInnerDefect H, g.val.configuration c ≠ (H).intermediate c →
      (keep (lowerBase X (Sum.inr g)) ↔ keep' (lowerBase X (Sum.inr g))))
    (hv : ∀ d : ↥F, d.val.configuration c ≠ (H).finalSurface c →
      (keep (verticalBase X d) ↔ keep' (verticalBase X d))) :
    cylLiftFirstInterfaceRestrictedInterface X.history keep c =
      cylLiftFirstInterfaceRestrictedInterface X.history keep' c := by
  have outer (p : AuxiliaryLiftFirstBaseComponent X → Prop) :
      cylLiftFirstInterfaceRestrictedIntermediate H F p c ≠ (R) c ↔
        ∃ a : CylHistoryOuterDefect H, a.val.configuration c ≠ (R) c ∧
          p (lowerBase X (Sum.inl a)) := by
    unfold cylLiftFirstInterfaceRestrictedIntermediate
    constructor
    · intro hc
      obtain ⟨a, ha, hchange⟩ := cyl_patch_changed_spin_member _ _ c hc
      obtain ⟨_, ha', hkeep⟩ := Finset.mem_filter.mp ha
      exact ⟨⟨a, ha'⟩, hchange, hkeep⟩
    · rintro ⟨a, ha, hkeep⟩
      exact cyl_patch_changed_spin_of_member _ _ a.val
        (Finset.mem_filter.mpr ⟨a.property, a.property, hkeep⟩) c ha
  have inner (p : AuxiliaryLiftFirstBaseComponent X → Prop) :
      cylLiftFirstInterfaceRestrictedOutput H F p c ≠ cylLiftFirstInterfaceRestrictedIntermediate H F p c ↔
        ∃ g : CylHistoryInnerDefect H, g.val.configuration c ≠ (H).intermediate c ∧
          p (lowerBase X (Sum.inr g)) := by
    unfold cylLiftFirstInterfaceRestrictedOutput
    rw [rebase_changes_iff]
    · constructor
      · rintro ⟨g, hg, hchange⟩
        obtain ⟨_, hg', hkeep⟩ := Finset.mem_filter.mp hg
        exact ⟨⟨g, hg'⟩, hchange, hkeep⟩
      · rintro ⟨g, hg, hkeep⟩
        exact ⟨g.val, Finset.mem_filter.mpr ⟨g.property, g.property, hkeep⟩, hg⟩
    · intro g hg hs
      obtain ⟨_, hg', hkeep⟩ := Finset.mem_filter.mp hg
      exact auxiliaryLiftFirstRestrictedIntermediate_innerNeighborhood_eq X p ⟨g, hg'⟩ hkeep c
        (mem_nbhd2_of_sqStarDist_le hs (by simp [sqStarDist_eq_supDist]))
  have vertical (p : AuxiliaryLiftFirstBaseComponent X → Prop) :
      cylLiftFirstInterfaceRestrictedInterface X.history p c ≠ cylLiftFirstInterfaceRestrictedOutput H F p c ↔
        ∃ d : ↥F, d.val.configuration c ≠ (H).finalSurface c ∧ p (verticalBase X d) := by
    unfold cylLiftFirstInterfaceRestrictedInterface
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
      exact (auxiliaryLiftFirstRestrictedLower_neighborhood_eq X hS p ⟨d, hd'⟩ hkeep (x, y)
        (mem_nbhd2_of_sqStarDist_le hs (by simp [axisPlanePoint, sqStarDist_eq_supDist])) k).2
  have hout := bool_eq_of_change_iff _ _ ((R) c) ((outer _).trans
    ((exists_congr fun a => and_congr_right (ho a)).trans (outer _).symm))
  have hin : cylLiftFirstInterfaceRestrictedOutput H F keep c = cylLiftFirstInterfaceRestrictedOutput H F keep' c := by
    apply bool_eq_of_change_iff _ _ (cylLiftFirstInterfaceRestrictedIntermediate H F keep c)
    rw [inner, hout, inner]
    exact exists_congr fun g => and_congr_right (hi g)
  apply bool_eq_of_change_iff _ _ (cylLiftFirstInterfaceRestrictedOutput H F keep c)
  rw [vertical, hin, vertical]
  exact exists_congr fun d => and_congr_right (hv d)

/-- In any active auxiliary sector the changed spins of a selected subfamily are exactly
the union of the changed spins of its isolated base components. -/
theorem auxiliaryLiftFirstRestrictedInterface_changed_iff
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (keep : AuxiliaryLiftFirstBaseComponent X → Prop) (c : Cube) :
    cylLiftFirstInterfaceRestrictedInterface X.history keep c ≠ (R) c ↔
      ∃ B : AuxiliaryLiftFirstBaseComponent X, keep B ∧
        cylLiftFirstInterfaceRestrictedInterface X.history (fun D => D = B) c ≠ (R) c := by
  constructor
  · intro hc
    obtain ⟨B, hB, he⟩ := auxiliaryLiftFirstRestrictedInterface_owner X keep c hc
    exact ⟨B, hB, fun h => hc (he.symm.trans h)⟩
  · rintro ⟨B, hB, hc⟩
    obtain ⟨x, y, k⟩ := c
    obtain ⟨o, ho, hi, hv⟩ := auxiliaryCube_readFromOneBase X hS (x, y) k
    by_cases he : o = some B
    · have eqKeep (D : AuxiliaryLiftFirstBaseComponent X) (hD : o = some D) :
          keep D ↔ D = B := by
        have h := Option.some.inj (hD.symm.trans he)
        exact ⟨fun _ => h, fun hd => hd ▸ hB⟩
      have heq := restrict_eq_of_same_cube_membership X hS keep (fun D => D = B) (x, y, k)
        (fun a ha => eqKeep _ (ho a ha)) (fun g hg => eqKeep _ (hi g hg))
        (fun d hd => eqKeep _ (hv d hd))
      exact fun h => hc (heq.symm.trans h)
    · have noKeep (D : AuxiliaryLiftFirstBaseComponent X) (hD : o = some D) :
          D = B ↔ False := iff_false_intro fun hb => he (hD.trans (congrArg some hb))
      have heq := restrict_eq_of_same_cube_membership X hS (fun D => D = B) (fun _ => False)
        (x, y, k) (fun a ha => noKeep _ (ho a ha)) (fun g hg => noKeep _ (hi g hg))
        (fun d hd => noKeep _ (hv d hd))
      exact (hc (heq.trans (congrFun (auxiliaryLiftFirstRestrictedInterface_none X) _))).elim

end SpinReadout

section Compatible

variable {S : InterfaceMatchingSector}
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

/-- Changes in a history are exactly the changes recorded in its isolated normalized blocks. -/
theorem auxiliaryLiftFirstNormalizedBlocks_change_iff (X : AuxiliaryInterfaceHistory S) (c : Cube) :
    X.history.interface c ≠ auxiliaryReference S c ↔
      ∃ B ∈ auxiliaryLiftFirstNormalizedBlocks hS X, B.val.history.interface c ≠ auxiliaryReference S c := by
  have hall := auxiliaryLiftFirstRestrictedInterface_changed_iff X hS (fun _ => True) c
  rw [auxiliaryLiftFirstRestrictedInterface_all X] at hall
  constructor
  · intro hC
    obtain ⟨C, _, hC⟩ := hall.mp hC
    have hc : C ∈ Finset.univ := Finset.mem_univ _
    rw [← (auxiliaryLiftFirstExpandedComponents_isOverlapPartition X).1] at hc
    obtain ⟨K, hK, hCK⟩ := Finset.mem_biUnion.mp hc
    refine ⟨auxiliaryLiftFirstIsolatedBlock X hS ⟨K, hK⟩, (mem_auxiliaryLiftFirstNormalizedBlocks_iff hS X _).mpr ⟨_, rfl⟩, ?_⟩
    exact (auxiliaryLiftFirstRestrictedInterface_changed_iff X hS (· ∈ K) c).mpr ⟨C, hCK, hC⟩
  · rintro ⟨B, hB, hC⟩
    obtain ⟨K, rfl⟩ := (mem_auxiliaryLiftFirstNormalizedBlocks_iff hS X B).mp hB
    obtain ⟨C, _, h'⟩ := (auxiliaryLiftFirstRestrictedInterface_changed_iff X hS (· ∈ K.val) c).mp hC
    exact hall.mpr ⟨C, trivial, h'⟩

/-- The finite collection of normalized blocks determines the actual auxiliary history. -/
theorem auxiliaryLiftFirstNormalizedBlocks_injective :
    Function.Injective (auxiliaryLiftFirstNormalizedBlocks hS : AuxiliaryInterfaceHistory S → _) := by
  intro X Y hXY
  apply auxiliaryHistory_interface_injective S
  funext c
  have h : X.history.interface c ≠ auxiliaryReference S c ↔
      Y.history.interface c ≠ auxiliaryReference S c := by
    rw [auxiliaryLiftFirstNormalizedBlocks_change_iff hS X, auxiliaryLiftFirstNormalizedBlocks_change_iff hS Y, hXY]
  have bool_eq (a b r : Bool) (he : a ≠ r ↔ b ≠ r) : a = b := by
    cases a <;> cases b <;> cases r <;> simp_all
  exact bool_eq _ _ _ h

/-- Extracting the normalized blocks of a binary insertion gives exactly the
union of the two original normalized collections. -/
theorem auxiliaryLiftFirstNormalizedBlocks_union (X Y : AuxiliaryInterfaceHistory S)
    (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y)) :
    auxiliaryLiftFirstNormalizedBlocks hS (auxiliaryLiftFirstUnionHistory X Y h hS) =
      auxiliaryLiftFirstNormalizedBlocks hS X ∪ auxiliaryLiftFirstNormalizedBlocks hS Y := by
  let Z := auxiliaryLiftFirstUnionHistory X Y h hS
  let f := auxiliaryLiftFirstUnionExpandedBlock_left X Y h hS
  let g := auxiliaryLiftFirstUnionExpandedBlock_right X Y h hS
  have hL (A : ↥(auxiliaryLiftFirstExpandedComponents X)) :
      ∃ hA : f A.val ∈ auxiliaryLiftFirstExpandedComponents Z,
        auxiliaryLiftFirstIsolatedBlock Z hS ⟨f A.val, hA⟩ = auxiliaryLiftFirstIsolatedBlock X hS A := by
    have hA : f A.val ∈ auxiliaryLiftFirstExpandedComponents Z := by
      rw [auxiliaryLiftFirstUnionExpandedComponents]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ A.2)
    refine ⟨hA, Subtype.ext (auxiliaryHistory_interface_injective S ?_)⟩
    change cylLiftFirstInterfaceRestrictedInterface Z.history (· ∈ f A.val) =
      cylLiftFirstInterfaceRestrictedInterface X.history (· ∈ A.val)
    have he : (fun C => C ∈ f A.val) = auxiliaryLiftFirstUnionSelectionLeft X Y h hS (· ∈ A.val) := by
      funext C
      apply propext
      simp only [auxiliaryLiftFirstUnionExpandedBlock_left, Finset.mem_map, Function.Embedding.coeFn_mk,
        auxiliaryLiftFirstUnionSelectionLeft, f]
      exact ⟨fun ⟨D, hD, hE⟩ => ⟨D, hE, hD⟩, fun ⟨D, hE, hD⟩ => ⟨D, hD, hE⟩⟩
    rw [he]
    exact auxiliaryLiftFirstUnionRestrictedInterface_left X Y h hS _
  have hR (B : ↥(auxiliaryLiftFirstExpandedComponents Y)) :
      ∃ hB : g B.val ∈ auxiliaryLiftFirstExpandedComponents Z,
        auxiliaryLiftFirstIsolatedBlock Z hS ⟨g B.val, hB⟩ = auxiliaryLiftFirstIsolatedBlock Y hS B := by
    have hB : g B.val ∈ auxiliaryLiftFirstExpandedComponents Z := by
      rw [auxiliaryLiftFirstUnionExpandedComponents]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ B.2)
    refine ⟨hB, Subtype.ext (auxiliaryHistory_interface_injective S ?_)⟩
    change cylLiftFirstInterfaceRestrictedInterface Z.history (· ∈ g B.val) =
      cylLiftFirstInterfaceRestrictedInterface Y.history (· ∈ B.val)
    have he : (fun C => C ∈ g B.val) = auxiliaryLiftFirstUnionSelectionRight X Y h hS (· ∈ B.val) := by
      funext C
      apply propext
      simp only [auxiliaryLiftFirstUnionExpandedBlock_right, Finset.mem_map, Function.Embedding.coeFn_mk,
        auxiliaryLiftFirstUnionSelectionRight, g]
      exact ⟨fun ⟨D, hD, hE⟩ => ⟨D, hE, hD⟩, fun ⟨D, hE, hD⟩ => ⟨D, hD, hE⟩⟩
    rw [he]
    exact auxiliaryLiftFirstUnionRestrictedInterface_right X Y h hS _
  ext C
  simp only [Finset.mem_union, mem_auxiliaryLiftFirstNormalizedBlocks_iff]
  constructor
  · rintro ⟨⟨K, hK⟩, rfl⟩
    change K ∈ auxiliaryLiftFirstExpandedComponents (auxiliaryLiftFirstUnionHistory X Y h hS) at hK
    rw [auxiliaryLiftFirstUnionExpandedComponents] at hK
    rcases Finset.mem_union.mp hK with hA | hB
    · obtain ⟨A, hAmem, rfl⟩ := Finset.mem_image.mp hA
      exact Or.inl ⟨⟨A, hAmem⟩, (hL ⟨A, hAmem⟩).choose_spec.symm⟩
    · obtain ⟨B, hBmem, rfl⟩ := Finset.mem_image.mp hB
      exact Or.inr ⟨⟨B, hBmem⟩, (hR ⟨B, hBmem⟩).choose_spec.symm⟩
  · rintro (⟨A, rfl⟩ | ⟨B, rfl⟩)
    · obtain ⟨hA, he⟩ := hL A
      exact ⟨⟨f A.val, hA⟩, he⟩
    · obtain ⟨hB, he⟩ := hR B
      exact ⟨⟨g B.val, hB⟩, he⟩

/-- Extracting the components of an already normalized history returns that one block. -/
theorem auxiliaryLiftFirstNormalizedBlocks_singleton (B : AuxiliaryLiftFirstNormalizedBlock S) :
    auxiliaryLiftFirstNormalizedBlocks hS B.val = {B} := by
  have hU : Finset.univ ∈ auxiliaryLiftFirstExpandedComponents B.val := by rw [B.2]; simp
  let K : ↥(auxiliaryLiftFirstExpandedComponents B.val) := ⟨Finset.univ, hU⟩
  have he : auxiliaryLiftFirstIsolatedBlock B.val hS K = B := by
    apply Subtype.ext
    apply auxiliaryHistory_interface_injective S
    have hp : (fun C => C ∈ K.val) = (fun _ => True) := by
      funext C
      simp [K]
    change cylLiftFirstInterfaceRestrictedInterface B.val.history (· ∈ K.val) = B.val.history.interface
    rw [hp, auxiliaryLiftFirstRestrictedInterface_all]
  ext D
  rw [mem_auxiliaryLiftFirstNormalizedBlocks_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨J, rfl⟩
    have hJ : J.val ∈ {Finset.univ} := cast (congrArg (fun F => J.val ∈ F) B.2) J.2
    rw [Finset.mem_singleton] at hJ
    rw [show J = K from Subtype.ext hJ]
    exact he
  · rintro rfl
    exact ⟨K, he⟩

/-- The empty auxiliary history produces no normalized block. -/
theorem auxiliaryLiftFirstNormalizedBlocks_empty :
    auxiliaryLiftFirstNormalizedBlocks hS (auxiliaryEmptyHistory S hS) = ∅ := by
  let X := auxiliaryEmptyHistory S hS
  have hEmpty (C : AuxiliaryLiftFirstBaseComponent X) : False := by
    obtain ⟨d, _⟩ := C.nonempty_supp
    rcases d with c | d
    · obtain ⟨a, _⟩ := c.nonempty_supp
      rcases a with a | a
      · exact Finset.notMem_empty a.val a.2
      · exact Finset.notMem_empty a.val a.2
    · exact Finset.notMem_empty d.val d.2
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro B hB
  obtain ⟨K, _⟩ := (mem_auxiliaryLiftFirstNormalizedBlocks_iff hS X B).mp hB
  obtain ⟨C, _⟩ := ((auxiliaryLiftFirstExpandedComponents_isOverlapPartition X).2.1 K.val K.2).1
  exact hEmpty C

/-- Every compatible finite collection of normalized blocks inserts on the actual cylinder. -/
theorem auxiliaryLiftFirstNormalizedBlocks_exists (F : AuxiliaryLiftFirstCompatibleBlocks S) :
    ∃ X, auxiliaryLiftFirstNormalizedBlocks hS X = F.val := by
  obtain ⟨F, hp⟩ := F
  change ∃ X, auxiliaryLiftFirstNormalizedBlocks hS X = F
  induction F using Finset.induction_on with
  | empty => exact ⟨auxiliaryEmptyHistory S hS, auxiliaryLiftFirstNormalizedBlocks_empty hS⟩
  | @insert B F hB ih =>
    have hf : (↑F : Set (AuxiliaryLiftFirstNormalizedBlock S)).Pairwise
        (fun A D => Disjoint (auxiliaryLiftFirstExpandedFaces A.val) (auxiliaryLiftFirstExpandedFaces D.val)) :=
      hp.mono (fun _ ha => Finset.mem_insert_of_mem ha)
    obtain ⟨Y, hY⟩ := ih hf
    have hd : Disjoint (auxiliaryLiftFirstExpandedFaces B.val) (auxiliaryLiftFirstExpandedFaces Y) := by
      rw [← auxiliaryLiftFirstNormalizedBlocks_window hS Y, hY]
      apply Finset.disjoint_left.mpr
      intro q hq hq'
      obtain ⟨D, hDF, hD⟩ := Finset.mem_biUnion.mp hq'
      exact Finset.disjoint_left.mp (hp (Finset.mem_insert_self B F)
        (Finset.mem_insert_of_mem hDF) (fun he => hB (he.symm ▸ hDF))) hq hD
    refine ⟨auxiliaryLiftFirstUnionHistory B.val Y hd hS, ?_⟩
    rw [auxiliaryLiftFirstNormalizedBlocks_union, auxiliaryLiftFirstNormalizedBlocks_singleton, hY, Finset.singleton_union]

/-- Active auxiliary histories are equivalent to compatible finite collections of
their independent normalized overlap blocks. -/
def auxiliaryLiftFirstNormalizedBlocksEquiv :
    AuxiliaryInterfaceHistory S ≃ AuxiliaryLiftFirstCompatibleBlocks S :=
  Equiv.ofBijective
    (fun X => ⟨auxiliaryLiftFirstNormalizedBlocks hS X, auxiliaryLiftFirstNormalizedBlocks_pairwise hS X⟩)
    ⟨fun _ _ he => auxiliaryLiftFirstNormalizedBlocks_injective hS (congrArg Subtype.val he), by
      intro F
      obtain ⟨X, hX⟩ := auxiliaryLiftFirstNormalizedBlocks_exists hS F
      exact ⟨X, Subtype.ext hX⟩⟩

end Compatible

end
end TiltedIsing.Impl.Interface
