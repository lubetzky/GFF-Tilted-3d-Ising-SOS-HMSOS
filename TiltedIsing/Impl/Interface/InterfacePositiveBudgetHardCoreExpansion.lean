-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetTheorems
public import TiltedIsing.Impl.Sos.PositiveBudgetGasSummation

/-! # Hard-core regrouping of the complete interface component sum -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- One actual complete history component with exact common-lift footprint `P`. -/
abbrev InterfacePositiveBudgetComponentHistory (P : Set OrientedReferenceFace) :=
  {G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ //
    interfaceProposedGroupFootprint G = P}

/-- Independent actual complete component histories, one at each member of a footprint family. -/
abbrev InterfacePositiveBudgetComponentSelections
    (Ps : InterfacePositiveBudgetFootprintFamilies n Θ₁ Θ₂ φ) :=
  ∀ P : {P // P ∈ Ps.1},
    @InterfacePositiveBudgetComponentHistory n Θ₁ Θ₂ φ hφ P.1

/-- A total option-valued choice map for component histories, used to avoid a dependent function
field in the decorated hard-core carrier. -/
abbrev InterfacePositiveBudgetSelectionMap :=
  Set OrientedReferenceFace → Option (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)

/-- A hard-core footprint family and its component choices. The choice map is empty off the
family and names exactly one matching actual component history on each footprint. -/
abbrev InterfacePositiveBudgetDecoratedCollection :=
  {D : InterfacePositiveBudgetFootprintFamilies n Θ₁ Θ₂ φ ×
      InterfacePositiveBudgetSelectionMap (φ := φ) (hφ := hφ) //
    ∀ P : Set OrientedReferenceFace,
      (P ∈ D.1.1 → ∃ G, D.2 P = some G ∧ interfaceProposedGroupFootprint G = P) ∧
      (P ∉ D.1.1 → D.2 P = none)}

/-- The selected actual component history at one footprint in the hard-core family. -/
noncomputable def interfacePositiveBudgetDecoratedHistory
    (D : InterfacePositiveBudgetDecoratedCollection (φ := φ) (hφ := hφ))
    (P : {P // P ∈ D.1.1.1}) : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ :=
  Classical.choose ((D.2 P.1).1 P.2)

/-- The selected history has precisely the footprint indexing it. -/
theorem interfacePositiveBudgetDecoratedHistory_footprint
    (D : InterfacePositiveBudgetDecoratedCollection (φ := φ) (hφ := hφ))
    (P : {P // P ∈ D.1.1.1}) :
    interfaceProposedGroupFootprint (interfacePositiveBudgetDecoratedHistory D P) = P.1 :=
  (Classical.choose_spec ((D.2 P.1).1 P.2)).2

/-- The option map records exactly the selected history on a footprint in the family. -/
theorem interfacePositiveBudgetDecoratedHistory_map
    (D : InterfacePositiveBudgetDecoratedCollection (φ := φ) (hφ := hφ))
    (P : {P // P ∈ D.1.1.1}) :
    D.1.2 P.1 = some (interfacePositiveBudgetDecoratedHistory D P) :=
  (Classical.choose_spec ((D.2 P.1).1 P.2)).1

/-- Encode a family of one-component histories as a total option map. -/
noncomputable def interfacePositiveBudgetDecoratedOfComponentSelections
    (Ps : InterfacePositiveBudgetFootprintFamilies n Θ₁ Θ₂ φ)
    (s : InterfacePositiveBudgetComponentSelections (φ := φ) (hφ := hφ) Ps) :
    InterfacePositiveBudgetDecoratedCollection (φ := φ) (hφ := hφ) := by
  classical
  let m : InterfacePositiveBudgetSelectionMap (φ := φ) (hφ := hφ) := fun P =>
    if hP : P ∈ Ps.1 then some (s ⟨P, hP⟩).1 else none
  refine ⟨⟨Ps, m⟩, ?_⟩
  intro P
  by_cases hP : P ∈ Ps.1
  · constructor
    · intro _
      refine ⟨(s ⟨P, hP⟩).1, ?_, (s ⟨P, hP⟩).2⟩
      simp [m, hP]
    · intro hnot
      exact (hnot hP).elim
  · constructor
    · intro hmem
      exact (hP hmem).elim
    · intro _
      simp [m, hP]

/-- The option-valued decorated carrier is equivalent to a hard-core footprint family with one
actual complete history selected at each footprint. -/
noncomputable def interfacePositiveBudgetDecoratedSelectionEquiv :
    InterfacePositiveBudgetDecoratedCollection (φ := φ) (hφ := hφ) ≃
      Σ Ps : InterfacePositiveBudgetFootprintFamilies n Θ₁ Θ₂ φ,
        InterfacePositiveBudgetComponentSelections (φ := φ) (hφ := hφ) Ps where
  toFun D :=
    ⟨D.1.1, fun P =>
      ⟨interfacePositiveBudgetDecoratedHistory D P,
        interfacePositiveBudgetDecoratedHistory_footprint D P⟩⟩
  invFun p := interfacePositiveBudgetDecoratedOfComponentSelections p.1 p.2
  left_inv D := by
    classical
    rcases D with ⟨⟨Ps, m⟩, hvalid⟩
    let D' : InterfacePositiveBudgetDecoratedCollection (φ := φ) (hφ := hφ) :=
      ⟨⟨Ps, m⟩, hvalid⟩
    let sD : InterfacePositiveBudgetComponentSelections (φ := φ) (hφ := hφ) Ps :=
      fun P => ⟨interfacePositiveBudgetDecoratedHistory D' P,
        interfacePositiveBudgetDecoratedHistory_footprint D' P⟩
    apply Subtype.ext
    change (Ps, fun P => if h : P ∈ Ps.1 then some (sD ⟨P, h⟩).1 else none) = (Ps, m)
    apply Prod.ext
    · rfl
    · funext P
      by_cases hP : P ∈ Ps.1
      · have hmap := interfacePositiveBudgetDecoratedHistory_map D' ⟨P, hP⟩
        change (if h : P ∈ Ps.1 then some (sD ⟨P, h⟩).1 else none) = m P
        simp only [dif_pos hP, sD]
        exact hmap.symm
      · have hnone := (hvalid P).2 hP
        change (if h : P ∈ Ps.1 then some (sD ⟨P, h⟩).1 else none) = m P
        simp only [dif_neg hP]
        exact hnone.symm
  right_inv p := by
    classical
    rcases p with ⟨Ps, s⟩
    have hsel :
        (fun P : {P // P ∈ Ps.1} =>
          ⟨interfacePositiveBudgetDecoratedHistory
              (interfacePositiveBudgetDecoratedOfComponentSelections Ps s) P,
            interfacePositiveBudgetDecoratedHistory_footprint
              (interfacePositiveBudgetDecoratedOfComponentSelections Ps s) P⟩) = s := by
      funext P
      apply Subtype.ext
      let D := interfacePositiveBudgetDecoratedOfComponentSelections Ps s
      have hmap : D.1.2 P.1 = some (s P).1 := by
        simp [D, interfacePositiveBudgetDecoratedOfComponentSelections, P.2]
      exact Option.some.inj
        ((interfacePositiveBudgetDecoratedHistory_map D P).symm.trans hmap)
    exact Sigma.ext rfl (heq_of_eq hsel)

/-- Disjoint triangle supports force disjoint common-lift footprints. -/
theorem interfacePositiveBudget_footprintDisjoint_of_triangleSupportDisjoint
    (P Q : Set OrientedReferenceFace)
    (hPQ : Disjoint (projectedFootprintTriangleSupport P)
      (projectedFootprintTriangleSupport Q)) : Disjoint P Q := by
  apply Set.disjoint_left.mpr
  intro q hqP hqQ
  have hvP : (plaquetteEdge q.1.1 q.1.2).1 ∈ projectedFootprintTriangleSupport P :=
    ⟨q, hqP, Or.inl rfl⟩
  have hvQ : (plaquetteEdge q.1.1 q.1.2).1 ∈ projectedFootprintTriangleSupport Q :=
    ⟨q, hqQ, Or.inl rfl⟩
  exact (Set.disjoint_left.mp hPQ) hvP hvQ

/-- Two actual periodic group footprints have disjoint quotient images whenever they are disjoint
on the common lift. -/
theorem interfacePositiveBudget_groupProjectedFootprints_disjoint
    (G H : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hGH : Disjoint (interfaceProposedGroupFootprint G)
      (interfaceProposedGroupFootprint H)) :
    Disjoint
      (interfaceBudgetComponentProjectedFootprint G)
      (interfaceBudgetComponentProjectedFootprint H) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨q, hq, rfl⟩ ⟨r, hr, hqr⟩
  have hOrbit : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r := hqr.symm
  have hrG : q ∈ interfaceProposedGroupFootprint H :=
    (interfaceBudgetBaseFootprint_orbitInvariant H.history H.component q r hOrbit).mpr hr
  exact (Set.disjoint_left.mp hGH) hq hrG

/-- A component's assigned footprint lies on the final reference surface. -/
theorem interfacePositiveBudget_groupFootprint_subset_reference
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    interfaceProposedGroupFootprint G ⊆ orientedReferenceFaces φ.1 :=
  interfaceBaseFootprintComponents_subset G.history.lower G.history.verticalDefects G.component

/-- The common-lift footprint of a base component is nonempty. -/
theorem interfacePositiveBudget_groupFootprint_nonempty
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    (interfaceProposedGroupFootprint G).Nonempty :=
  interfaceBudgetBaseFootprintComponents_nonempty G.history G.component

/-- In a compatible collection, a common-lift footprint identifies its component. -/
theorem interfacePositiveBudgetCollection_footprint_injectiveOn
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W)
    {G H : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ}
    (hG : G ∈ S.1) (hH : H ∈ S.1)
    (hfoot : interfaceProposedGroupFootprint G = interfaceProposedGroupFootprint H) :
    G = H := by
  by_contra hne
  have hdisj := S.2.2 G hG H hH hne
  rcases interfacePositiveBudget_groupFootprint_nonempty G with ⟨q, hq⟩
  have hqH : q ∈ interfaceProposedGroupFootprint H := by
    rw [← hfoot]
    exact hq
  let z := quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q
  exact (Set.disjoint_left.mp hdisj)
    ⟨q, hq, rfl⟩ ⟨q, hqH, rfl⟩

/-- The footprints of a compatible collection form a source hard-core family. -/
noncomputable def interfacePositiveBudgetCollectionFootprintFamily
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W) :
    InterfacePositiveBudgetFootprintFamilies n Θ₁ Θ₂ φ := by
  classical
  refine ⟨S.1.image interfaceProposedGroupFootprint, ?_⟩
  constructor
  · intro P hP
    rcases Finset.mem_image.mp hP with ⟨G, hG, rfl⟩
    exact ⟨interfacePositiveBudget_groupFootprint_nonempty G,
      interfacePositiveBudget_groupFootprint_subset_reference G⟩
  · intro P hP Q hQ hne
    rcases Finset.mem_image.mp hP with ⟨G, hG, rfl⟩
    rcases Finset.mem_image.mp hQ with ⟨H, hH, rfl⟩
    have hGH : G ≠ H := by
      intro he
      subst H
      exact hne rfl
    have hLift := interfaceBudgetCollection_projectedDisjoint_lifted W S G hG H hH hGH
    exact referenceFootprints_triangleSupport_disjoint φ hφ _ _
      (interfacePositiveBudget_groupFootprint_subset_reference G)
      (interfacePositiveBudget_groupFootprint_subset_reference H) hLift

/-- A chosen component history and its membership witness for each footprint in a compatible
collection. -/
noncomputable def interfacePositiveBudgetCollectionSelectionData
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W)
    (P : {P // P ∈ (interfacePositiveBudgetCollectionFootprintFamily W S).1}) :
    {G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ //
      G ∈ S.1 ∧ interfaceProposedGroupFootprint G = P.1} := by
  classical
  let hmem : ∃ G ∈ S.1, interfaceProposedGroupFootprint G = P.1 := by
    rcases Finset.mem_image.mp P.2 with ⟨G, hG, hfoot⟩
    exact ⟨G, hG, hfoot⟩
  exact ⟨Classical.choose hmem, Classical.choose_spec hmem⟩

/-- Select the actual component history for each footprint in a compatible collection. -/
noncomputable def interfacePositiveBudgetCollectionSelections
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W) :
    InterfacePositiveBudgetSelectionMap (φ := φ) (hφ := hφ) := by
  intro P
  by_cases hP : P ∈ (interfacePositiveBudgetCollectionFootprintFamily W S).1
  · exact some (interfacePositiveBudgetCollectionSelectionData W S ⟨P, hP⟩).1
  · exact none

/-- Every selected state from a collection is one of its component histories. -/
theorem interfacePositiveBudgetCollectionSelections_mem
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W)
    (P : {P // P ∈ (interfacePositiveBudgetCollectionFootprintFamily W S).1}) :
    interfacePositiveBudgetCollectionSelections W S P.1 =
      some (interfacePositiveBudgetCollectionSelectionData W S P).1 := by
  simp [interfacePositiveBudgetCollectionSelections, P.2]

/-- Decomposing a compatible collection gives a valid hard-core family and total choice map. -/
noncomputable def interfacePositiveBudgetCollectionDecorated
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W) :
    InterfacePositiveBudgetDecoratedCollection (φ := φ) (hφ := hφ) := by
  classical
  refine ⟨⟨interfacePositiveBudgetCollectionFootprintFamily W S,
    interfacePositiveBudgetCollectionSelections W S⟩, ?_⟩
  intro P
  by_cases hP : P ∈ (interfacePositiveBudgetCollectionFootprintFamily W S).1
  · constructor
    · intro _
      refine ⟨(interfacePositiveBudgetCollectionSelectionData W S ⟨P, hP⟩).1, ?_, ?_⟩
      · simp [interfacePositiveBudgetCollectionSelections, hP]
      · exact (interfacePositiveBudgetCollectionSelectionData W S ⟨P, hP⟩).2.2
    · intro hnot
      exact (hnot hP).elim
  · constructor
    · intro hmem
      exact (hP hmem).elim
    · intro _
      simp [interfacePositiveBudgetCollectionSelections, hP]

/-- The canonical selected component from a decomposed compatible collection lies in it. -/
theorem interfacePositiveBudgetCollectionDecoratedHistory_mem
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W)
    (P : {P // P ∈ (interfacePositiveBudgetCollectionFootprintFamily W S).1}) :
    interfacePositiveBudgetDecoratedHistory
      (interfacePositiveBudgetCollectionDecorated W S) P ∈ S.1 := by
  let D := interfacePositiveBudgetCollectionDecorated W S
  let G := interfacePositiveBudgetDecoratedHistory D P
  let H := (interfacePositiveBudgetCollectionSelectionData W S P).1
  have hGfoot := interfacePositiveBudgetDecoratedHistory_footprint D P
  have hHmem : H ∈ S.1 := (interfacePositiveBudgetCollectionSelectionData W S P).2.1
  have hHfoot : interfaceProposedGroupFootprint H = P.1 :=
    (interfacePositiveBudgetCollectionSelectionData W S P).2.2
  have hGmem : G ∈ S.1 := by
    have hmap := interfacePositiveBudgetDecoratedHistory_map D P
    have hdata : D.1.2 P.1 = some H := by
      change interfacePositiveBudgetCollectionSelections W S P.1 = some H
      simp [interfacePositiveBudgetCollectionSelections, P.2]
      rfl
    have hGH : G = H := Option.some.inj (hmap.symm.trans hdata)
    rw [hGH]
    exact hHmem
  exact hGmem

/-- Decompose a compatible collection into its footprint family and its single-component states. -/
noncomputable def interfacePositiveBudgetCollection_decompose
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W) :
    InterfacePositiveBudgetDecoratedCollection (φ := φ) (hφ := hφ) :=
  interfacePositiveBudgetCollectionDecorated W S

/-- Insert independent histories with a hard-core family of footprints into the full-reference
compatible-collection carrier. -/
noncomputable def interfacePositiveBudgetCollectionOfSelections
    (D : InterfacePositiveBudgetDecoratedCollection (φ := φ) (hφ := hφ)) :
    @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) := by
  classical
  let Ps := D.1.1
  let s : {P // P ∈ Ps.1} → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ :=
    fun P => interfacePositiveBudgetDecoratedHistory D P
  let f := s
  have hinj : Function.Injective f := by
    intro P Q hPQ
    apply Subtype.ext
    have hf := congrArg interfaceProposedGroupFootprint hPQ
    rw [interfacePositiveBudgetDecoratedHistory_footprint D P,
      interfacePositiveBudgetDecoratedHistory_footprint D Q] at hf
    exact hf
  let F := Ps.1.attach.image f
  have hsubset : ∀ G ∈ F, interfaceBudgetComponentProjectedFootprint G ⊆
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ : Set _) := by
    intro G hG q hq
    rcases Finset.mem_image.mp hG with ⟨P, hP, rfl⟩
    rcases hq with ⟨r, hr, rfl⟩
    rw [interfacePositiveBudgetDecoratedHistory_footprint D P] at hr
    have hrφ : r ∈ orientedReferenceFaces φ.1 := (Ps.2.1 P.1 P.2).2 hr
    change quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r ∈
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ : Set _)
    rw [interfacePositiveBudgetReferencePatch_coe]
    exact ⟨r, hrφ, rfl⟩
  have hdisj : ∀ G ∈ F, ∀ H ∈ F, G ≠ H →
      Disjoint (interfaceBudgetComponentProjectedFootprint G)
        (interfaceBudgetComponentProjectedFootprint H) := by
    intro G hG H hH hne
    rcases Finset.mem_image.mp hG with ⟨P, hP, rfl⟩
    rcases Finset.mem_image.mp hH with ⟨Q, hQ, rfl⟩
    have hPQ : P.1 ≠ Q.1 := by
      intro he
      apply hne
      have hsub : P = Q := Subtype.ext he
      subst Q
      rfl
    have hsupports := Ps.2.2 P.1 P.2 Q.1 Q.2 hPQ
    have hfootDisj := interfacePositiveBudget_footprintDisjoint_of_triangleSupportDisjoint
      P.1 Q.1 hsupports
    have hLift : Disjoint (interfaceProposedGroupFootprint (s P))
        (interfaceProposedGroupFootprint (s Q)) := by
      rw [interfacePositiveBudgetDecoratedHistory_footprint D P,
        interfacePositiveBudgetDecoratedHistory_footprint D Q]
      exact hfootDisj
    exact interfacePositiveBudget_groupProjectedFootprints_disjoint
      (s P) (s Q) hLift
  exact ⟨F, hsubset, hdisj⟩

/-- Reindexing a decorated hard-core collection recovers the chosen component histories. -/
theorem interfacePositiveBudgetCollectionOfSelections_decompose
    (D : InterfacePositiveBudgetDecoratedCollection (φ := φ) (hφ := hφ)) :
    interfacePositiveBudgetCollection_decompose
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
        (interfacePositiveBudgetCollectionOfSelections D) = D := by
  classical
  let Ps := D.1.1
  let s : {P // P ∈ Ps.1} → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ :=
    fun P => interfacePositiveBudgetDecoratedHistory D P
  let f : {P // P ∈ Ps.1} → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ :=
    s
  have hPsVal :
      ((Ps.1.attach.image f).image interfaceProposedGroupFootprint) = Ps.1 := by
    ext P
    constructor
    · intro hP
      rcases Finset.mem_image.mp hP with ⟨G, hG, hfoot⟩
      rcases Finset.mem_image.mp hG with ⟨Q, hQ, hG⟩
      subst G
      have hQfoot := interfacePositiveBudgetDecoratedHistory_footprint D Q
      change interfaceProposedGroupFootprint (s Q) = P at hfoot
      rw [hQfoot] at hfoot
      subst P
      exact Q.2
    · intro hP
      apply Finset.mem_image.mpr
      refine ⟨s ⟨P, hP⟩, ?_, ?_⟩
      · apply Finset.mem_image.mpr
        exact ⟨⟨P, hP⟩, Finset.mem_attach _ _, rfl⟩
      · exact interfacePositiveBudgetDecoratedHistory_footprint D ⟨P, hP⟩
  have hPs : interfacePositiveBudgetCollectionFootprintFamily
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
      (interfacePositiveBudgetCollectionOfSelections D) = Ps := by
    apply Subtype.ext
    change (Ps.1.attach.image f).image interfaceProposedGroupFootprint = Ps.1
    exact hPsVal
  apply Subtype.ext
  apply Prod.ext hPs
  funext P
  by_cases hP : P ∈ Ps.1
  · have hP' : P ∈ (interfacePositiveBudgetCollectionFootprintFamily
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
        (interfacePositiveBudgetCollectionOfSelections D)).1 := by
      rw [hPs]
      exact hP
    let P' : {P // P ∈ (interfacePositiveBudgetCollectionFootprintFamily
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
        (interfacePositiveBudgetCollectionOfSelections D)).1} := ⟨P, hP'⟩
    let S := interfacePositiveBudgetCollectionOfSelections D
    let Gleft := (interfacePositiveBudgetCollectionSelectionData
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) S P').1
    let Gright := interfacePositiveBudgetDecoratedHistory D ⟨P, hP⟩
    have hleftMem : Gleft ∈ S.1 :=
      (interfacePositiveBudgetCollectionSelectionData
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) S P').2.1
    have hrightMem : Gright ∈ S.1 := by
      change Gright ∈ (Ps.1.attach.image f)
      apply Finset.mem_image.mpr
      exact ⟨⟨P, hP⟩, Finset.mem_attach _ _, rfl⟩
    have hleftFoot : interfaceProposedGroupFootprint Gleft = P :=
      (interfacePositiveBudgetCollectionSelectionData
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) S P').2.2
    have hrightFoot : interfaceProposedGroupFootprint Gright = P :=
      interfacePositiveBudgetDecoratedHistory_footprint D ⟨P, hP⟩
    have hgroups : Gleft = Gright :=
      interfacePositiveBudgetCollection_footprint_injectiveOn
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) S hleftMem hrightMem
          (hleftFoot.trans hrightFoot.symm)
    have hmap := interfacePositiveBudgetDecoratedHistory_map D ⟨P, hP⟩
    change interfacePositiveBudgetCollectionSelections
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
      (interfacePositiveBudgetCollectionOfSelections D) P = D.1.2 P
    have hleftMap : interfacePositiveBudgetCollectionSelections
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
        (interfacePositiveBudgetCollectionOfSelections D) P = some Gleft := by
      simp only [interfacePositiveBudgetCollectionSelections, dif_pos hP']
      have hPsel :
          (⟨P, hP'⟩ : {P // P ∈ (interfacePositiveBudgetCollectionFootprintFamily
            (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
            (interfacePositiveBudgetCollectionOfSelections D)).1}) = P' := by
        apply Subtype.ext
        rfl
      change some (interfacePositiveBudgetCollectionSelectionData
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
        (interfacePositiveBudgetCollectionOfSelections D) ⟨P, hP'⟩).1 = some Gleft
      rw [hPsel]
    rw [hleftMap, hmap]
    exact congrArg some hgroups
  · have hP' : P ∉ (interfacePositiveBudgetCollectionFootprintFamily
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
        (interfacePositiveBudgetCollectionOfSelections D)).1 := by
      rw [hPs]
      exact hP
    have hnone := (D.2 P).2 hP
    change interfacePositiveBudgetCollectionSelections
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
      (interfacePositiveBudgetCollectionOfSelections D) P = D.1.2 P
    have hleftMap : interfacePositiveBudgetCollectionSelections
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
        (interfacePositiveBudgetCollectionOfSelections D) P = none := by
      simp [interfacePositiveBudgetCollectionSelections, hP']
    rw [hleftMap]
    exact hnone.symm

/-- Decomposing a compatible collection and reinserting its selected components returns it. -/
theorem interfacePositiveBudgetCollection_decompose_compose
    (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)) :
    interfacePositiveBudgetCollectionOfSelections
      (interfacePositiveBudgetCollection_decompose
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) S) = S := by
  classical
  apply Subtype.ext
  ext G
  let D := interfacePositiveBudgetCollectionDecorated
    (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) S
  let f : {P // P ∈ D.1.1.1} → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ :=
    fun P => interfacePositiveBudgetDecoratedHistory D P
  constructor
  · intro hG
    change G ∈ (D.1.1.1.attach.image f) at hG
    rcases Finset.mem_image.mp hG with ⟨P, hP, rfl⟩
    exact interfacePositiveBudgetCollectionDecoratedHistory_mem
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) S P
  · intro hG
    let P : {P // P ∈ (interfacePositiveBudgetCollectionFootprintFamily
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) S).1} :=
      ⟨interfaceProposedGroupFootprint G,
        Finset.mem_image.mpr ⟨G, hG, rfl⟩⟩
    let D := interfacePositiveBudgetCollectionDecorated
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) S
    let H := interfacePositiveBudgetDecoratedHistory D P
    have hHmem : H ∈ S.1 :=
      interfacePositiveBudgetCollectionDecoratedHistory_mem
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) S P
    have hHfoot := interfacePositiveBudgetDecoratedHistory_footprint D P
    have hHG : H = G := interfacePositiveBudgetCollection_footprint_injectiveOn
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) S (G := H) (H := G) hHmem hG
        (hHfoot.trans rfl)
    change G ∈ (D.1.1.1.attach.image f)
    apply Finset.mem_image.mpr
    exact ⟨P, Finset.mem_attach _ P, hHG⟩

/-- The source Boltzmann factor of one allocated complete group energy. -/
def interfacePositiveBudgetGroupWeight (t : ℝ)
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-t * interfaceProposedGroupEnergy G))

/-- Product weight of a decorated hard-core family. -/
def interfacePositiveBudgetDecoratedWeight (t : ℝ)
    (D : InterfacePositiveBudgetDecoratedCollection (φ := φ) (hφ := hφ)) : ℝ≥0∞ :=
  ∏ P : {P // P ∈ D.1.1.1},
    interfacePositiveBudgetGroupWeight t (interfacePositiveBudgetDecoratedHistory D P)

/-- Collection insertion preserves the product of its component Boltzmann weights. -/
theorem interfacePositiveBudgetCollectionOfSelections_weight
    (t : ℝ) (D : InterfacePositiveBudgetDecoratedCollection (φ := φ) (hφ := hφ)) :
    interfaceCompatibleComponentCollectionWeight (φ := φ) t
        (interfacePositiveBudgetCollectionOfSelections D).1 =
      interfacePositiveBudgetDecoratedWeight t D := by
  classical
  let Ps := D.1.1
  let s : {P // P ∈ Ps.1} → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ :=
    fun P => interfacePositiveBudgetDecoratedHistory D P
  let f : {P // P ∈ Ps.1} → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ :=
    s
  have hinj : Function.Injective f := by
    intro P Q hPQ
    apply Subtype.ext
    have hf := congrArg interfaceProposedGroupFootprint hPQ
    rw [interfacePositiveBudgetDecoratedHistory_footprint D P,
      interfacePositiveBudgetDecoratedHistory_footprint D Q] at hf
    exact hf
  have hsum :
      (∑ G ∈ (Ps.1.attach.image f), interfaceProposedGroupEnergy G) =
        ∑ P ∈ Ps.1.attach, interfaceProposedGroupEnergy (f P) := by
    rw [Finset.sum_image (by
      intro P hP Q hQ hPQ
      exact hinj hPQ)]
  have hcollection :
      (interfacePositiveBudgetCollectionOfSelections D).1 = Ps.1.attach.image f := by
    rfl
  unfold interfaceCompatibleComponentCollectionWeight
    interfacePositiveBudgetDecoratedWeight interfacePositiveBudgetGroupWeight
  rw [hcollection]
  rw [hsum]
  have harg : -t * (∑ P ∈ Ps.1.attach, interfaceProposedGroupEnergy (f P)) =
      ∑ P ∈ Ps.1.attach, (-t * interfaceProposedGroupEnergy (f P)) := by
    rw [Finset.mul_sum]
  rw [harg, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
  · symm
    rw [← Finset.prod_coe_sort_eq_attach]
  · intro P hP
    positivity

/-- Compatible collections on the full reference patch are equivalent to their hard-core
footprints together with the selected actual component histories. -/
noncomputable def interfacePositiveBudgetCollectionDecoratedEquiv :
    @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) ≃
      InterfacePositiveBudgetDecoratedCollection (φ := φ) (hφ := hφ) where
  toFun := interfacePositiveBudgetCollection_decompose
    (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
  invFun := interfacePositiveBudgetCollectionOfSelections
  left_inv S := interfacePositiveBudgetCollection_decompose_compose S
  right_inv D := interfacePositiveBudgetCollectionOfSelections_decompose D

/-- Exact hard-core component expansion of the unbounded complete-history partition sum. -/
theorem interfacePositiveBudget_hardCore_component_expansion (t : ℝ) :
    (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) =
      interfacePositiveBudgetHardCoreComponentSum n Θ₁ Θ₂ t φ hφ := by
  classical
  let W := interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ
  change (∑' S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W,
      interfaceCompatibleComponentCollectionWeight t S.1) = _
  let e := interfacePositiveBudgetCollectionDecoratedEquiv
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) (φ := φ) (hφ := hφ)
  let E := interfacePositiveBudgetDecoratedSelectionEquiv
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) (φ := φ) (hφ := hφ)
  calc
    _ = ∑' D : InterfacePositiveBudgetDecoratedCollection (φ := φ) (hφ := hφ),
        interfacePositiveBudgetDecoratedWeight t D := by
      rw [← e.tsum_eq]
      apply tsum_congr
      intro S
      have hcomp := interfacePositiveBudgetCollection_decompose_compose S
      calc
        interfaceCompatibleComponentCollectionWeight t S.1 =
            interfaceCompatibleComponentCollectionWeight t
              (interfacePositiveBudgetCollectionOfSelections (e S)).1 := by
          exact congrArg (fun X : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W =>
            interfaceCompatibleComponentCollectionWeight t X.1) hcomp.symm
        _ = interfacePositiveBudgetDecoratedWeight t (e S) :=
          interfacePositiveBudgetCollectionOfSelections_weight t (e S)
    _ = ∑' p : Σ Ps : InterfacePositiveBudgetFootprintFamilies n Θ₁ Θ₂ φ,
        InterfacePositiveBudgetComponentSelections (φ := φ) (hφ := hφ) Ps,
        interfacePositiveBudgetDecoratedWeight t (E.symm p) := by
      rw [← E.tsum_eq]
      apply tsum_congr
      intro D
      exact (congrArg (interfacePositiveBudgetDecoratedWeight t)
        (E.symm_apply_apply D)).symm
    _ = ∑' Ps : InterfacePositiveBudgetFootprintFamilies n Θ₁ Θ₂ φ,
        ∑' s : InterfacePositiveBudgetComponentSelections (φ := φ) (hφ := hφ) Ps,
          ∏ P : {P // P ∈ Ps.1},
            interfacePositiveBudgetGroupWeight t (s P).1 := by
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro Ps
      apply tsum_congr
      intro s
      let D := interfacePositiveBudgetDecoratedOfComponentSelections Ps s
      change (∏ P : {P // P ∈ Ps.1},
          interfacePositiveBudgetGroupWeight t
            (interfacePositiveBudgetDecoratedHistory (E.symm ⟨Ps, s⟩) P)) = _
      apply Finset.prod_congr rfl
      intro P hP
      have hmap : D.1.2 P.1 = some (s P).1 := by
        simp [D, interfacePositiveBudgetDecoratedOfComponentSelections, P.2]
      have hchosen : interfacePositiveBudgetDecoratedHistory D P = (s P).1 :=
        Option.some.inj
          ((interfacePositiveBudgetDecoratedHistory_map D P).symm.trans hmap)
      change interfacePositiveBudgetGroupWeight t
          (interfacePositiveBudgetDecoratedHistory D P) =
        interfacePositiveBudgetGroupWeight t (s P).1
      rw [hchosen]
    _ = ∑' Ps : InterfacePositiveBudgetFootprintFamilies n Θ₁ Θ₂ φ,
        ∏ P : {P // P ∈ Ps.1},
          ∑' G : @InterfacePositiveBudgetComponentHistory n Θ₁ Θ₂ φ hφ P.1,
            interfacePositiveBudgetGroupWeight t G.1 := by
      apply tsum_congr
      intro Ps
      exact sosBudget_tsum_pi_prod
        (fun P : {P // P ∈ Ps.1} =>
          @InterfacePositiveBudgetComponentHistory n Θ₁ Θ₂ φ hφ P.1)
        (fun _ G => interfacePositiveBudgetGroupWeight t G.1)
    _ = interfacePositiveBudgetHardCoreComponentSum n Θ₁ Θ₂ t φ hφ := by
      unfold interfacePositiveBudgetHardCoreComponentSum
      apply tsum_congr
      intro Ps
      let c : Set OrientedReferenceFace → ℝ≥0∞ :=
        interfacePositiveBudgetSingleComponentCoefficient (φ := φ) (hφ := hφ) t
      change (∏ P : {P // P ∈ Ps.1}, c P.1) = ∏ P ∈ Ps.1, c P
      exact Finset.prod_coe_sort (s := Ps.1) c

end
end TiltedIsing.Impl.Interface

end
