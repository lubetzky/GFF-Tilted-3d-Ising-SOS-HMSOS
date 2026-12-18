-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryCarriedConnectivity
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryExpandedAttachment
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryAttachment
import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprintsConnectedness
import TiltedIsing.Impl.Interface.ConnectedCarrierUnion

/-! # Connected lift-first expanded base components on the actual matching cylinder -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical

private theorem interfacePlaquetteAdj_projectionCross
    (q r : OrientedReferenceFace) (hqr : TiltedIsing.PlaquetteAdj q.1 r.1) :
    ∃ x ∈ projectedPlaquetteTriangles q.1,
      ∃ y ∈ projectedPlaquetteTriangles r.1, honeycomb.Adj x y := by
  obtain ⟨hneq, c, i, j, hij, hq, hr⟩ := hqr
  have hk : ∃ k : Fin 4, q.1 = interfaceSquareEdgeBond c i j k := by
    rcases hq with h | h | h | h
    · exact ⟨0, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨1, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨2, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨3, by simpa [interfaceSquareEdgeBond] using h⟩
  have hl : ∃ l : Fin 4, r.1 = interfaceSquareEdgeBond c i j l := by
    rcases hr with h | h | h | h
    · exact ⟨0, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨1, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨2, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨3, by simpa [interfaceSquareEdgeBond] using h⟩
  obtain ⟨k, hk⟩ := hk
  obtain ⟨l, hl⟩ := hl
  have hkl : k ≠ l := by
    intro he
    apply hneq
    rw [hk, hl, he]
  obtain ⟨x, hx, y, hy, hxy⟩ := interfaceSquareEdgeTriangles_cross c i j hij k l hkl
  exact ⟨x, by simpa [hk] using hx, y, by simpa [hl] using hy, hxy⟩

variable {S : InterfaceMatchingSector}

local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => honeycombTorus S.n S.Θ₁ S.Θ₂
local notation "π" => quotientHex L
local notation "φ" => auxiliaryReference S

private theorem auxiliaryFaceProjection_eq_of_orbit_eq
    (h₃ : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) (q r : OrientedReferenceFace)
    (he : quotientOrientedFace
        (cylQuotient (auxiliaryPeriodMap S) (cylNoVerticalPeriod_auxiliary S h₃)
          (cylFiniteIndex_auxiliary S h₃)) q =
      quotientOrientedFace
        (cylQuotient (auxiliaryPeriodMap S) (cylNoVerticalPeriod_auxiliary S h₃)
          (cylFiniteIndex_auxiliary S h₃)) r) :
    π '' projectedPlaquetteTriangles q.1 = π '' projectedPlaquetteTriangles r.1 := by
  have hd := congrArg (fun q => q.1.2) he
  have hp := QuotientAddGroup.eq_iff_sub_mem.mp (congrArg (fun q => q.1.1) he)
  rw [cylQuotient_physicalPeriods (cylNoVerticalPeriod_auxiliary S h₃)
    (cylFiniteIndex_auxiliary S h₃)] at hp
  obtain ⟨t, ht⟩ := hp
  have he' : interfaceTranslateBond (auxiliaryPeriodMap S t) r.1 = q.1 := by
    apply Prod.ext
    · change r.1.1 + auxiliaryPeriodMap S t = q.1.1
      rw [ht]
      abel
    · exact hd.symm
  rw [← he', projectedPlaquetteTriangles_translateBond]
  have hperiod : diagProj (auxiliaryPeriodMap S t) = t.val :=
    matchingPeriodHom_projection S.planeMatching t
  rw [hperiod]
  ext v
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, (quotientHex_translate_period t.property u).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨translateHex t.val u, ⟨u, hu, rfl⟩, quotientHex_translate_period t.property u⟩

private theorem auxiliaryFaceProjectedTriangles_connected (b : Bond) :
    ((G).induce (π '' projectedPlaquetteTriangles b)).Connected := by
  have he : π '' projectedPlaquetteTriangles b =
      {π (plaquetteEdge b.1 b.2).1, π (plaquetteEdge b.1 b.2).2} := by
    ext v
    simp [projectedPlaquetteTriangles]
  rw [he]
  exact SimpleGraph.induce_pair_connected_of_adj ((quotientHoneycomb_adj_iff L _ _).mpr
    ⟨_, _, rfl, rfl, plaquetteEdge_adj _ _⟩)

private theorem auxiliaryOldBaseFootprint_projected_connected
    (X : AuxiliaryInterfaceHistory S)
    (h₃ : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (C : AuxiliaryLiftFirstBaseComponent X) :
    ((G).induce (π '' projectedFootprintTriangleSupport
      (cylLiftFirstInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects C).1)).Connected := by
  let Q := cylQuotient (auxiliaryPeriodMap S) (cylNoVerticalPeriod_auxiliary S h₃)
    (cylFiniteIndex_auxiliary S h₃)
  let W := (cylLiftFirstInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects C).1
  let A := quotientOrientedFace Q '' W
  let B (u : ↥A) := π '' projectedPlaquetteTriangles u.property.choose.1
  have hB' (u : ↥A) (q : OrientedReferenceFace) (hq : quotientOrientedFace Q q = u.val) :
      B u = π '' projectedPlaquetteTriangles q.1 :=
    auxiliaryFaceProjection_eq_of_orbit_eq h₃ _ _ (u.property.choose_spec.2.trans hq.symm)
  have hB (u : ↥A) : ((G).induce (B u)).Connected := by
    exact auxiliaryFaceProjectedTriangles_connected u.property.choose.1
  have hE {u v : ↥A} (huv : ((quotientPhysicalFaceGraph Q).induce A).Adj u v) :
      ((G).induce (B u ∪ B v)).Connected := by
    obtain ⟨_, q, r, hqr, hq, hr⟩ := huv
    obtain ⟨x, hx, y, hy, hxy⟩ := interfacePlaquetteAdj_projectionCross q r hqr
    exact interfaceConnectedUnion_touch G (B u) (B v) (hB u) (hB v)
      ⟨π x, (hB' u q hq).symm ▸ Set.mem_image_of_mem π hx,
        π y, (hB' v r hr).symm ▸ Set.mem_image_of_mem π hy,
        Or.inr ((quotientHoneycomb_adj_iff L _ _).mpr ⟨x, y, rfl, rfl, hxy⟩)⟩
  have hu := carrierUnion_connected_of_edgeUnions ((quotientPhysicalFaceGraph Q).induce A)
    G B (auxiliaryLiftFirstOldBaseFootprint_quotientConnected X h₃ C) hB hE
  have he : (⋃ u, B u) = π '' projectedFootprintTriangleSupport W := by
    ext v
    constructor
    · intro hv
      obtain ⟨u, a, ha, rfl⟩ := Set.mem_iUnion.mp hv
      exact ⟨a, ⟨u.property.choose, u.property.choose_spec.1,
        by simpa [projectedPlaquetteTriangles] using ha⟩, rfl⟩
    · rintro ⟨a, ⟨q, hq, ha⟩, rfl⟩
      let u : ↥A := ⟨quotientOrientedFace Q q, q, hq, rfl⟩
      exact Set.mem_iUnion.mpr ⟨u, (hB' u q rfl).symm ▸ Set.mem_image_of_mem π
        (by simpa [projectedPlaquetteTriangles] using ha)⟩
  exact he ▸ hu

/-- The input of the expanded tiling closure on every actual auxiliary
base component is connected after diagonal projection (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
theorem auxiliaryLiftFirstExpandedBaseInput_connected
    (X : AuxiliaryInterfaceHistory S)
    (h₃ : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (C : AuxiliaryLiftFirstBaseComponent X) :
    let keep := fun D => D = C
    let W := (cylLiftFirstInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects C).1
    let H := cylLiftFirstInterfaceRestrictedIntermediate X.history.lower X.history.verticalDefects keep
    let σ := cylLiftFirstInterfaceRestrictedOutput X.history.lower X.history.verticalDefects keep
    let I := cylLiftFirstInterfaceRestrictedInterface X.history keep
    ((G).induce (π '' (projectedFootprintTriangleSupport W ∪
      projectCubeSet {x | H x ≠ φ x} ∪ projectCubeSet {x | σ x ≠ φ x} ∪
      projectCubeSet {x | I x ≠ φ x}))).Connected := by
  intro keep W H σ I
  let A := π '' projectedFootprintTriangleSupport W
  let δ (b : Bool) := if b then σ else H
  let J := Σ b : Bool, {z : Square // ∃ k : ℤ, δ b (z.1, z.2, k) ≠ φ (z.1, z.2, k)}
  let D (j : J) := π '' projectCubeSet {x | squareOfCube x = j.2.val ∧ δ j.1 x ≠ φ x}
  have hA : ((G).induce A).Connected := auxiliaryOldBaseFootprint_projected_connected X h₃ C
  have hD (j : J) : ((G).induce (D j)).Connected ∧ (A ∩ D j).Nonempty :=
    auxiliaryLiftFirstIsolatedLowerColumn_connected X h₃ C j.1 j.2.val j.2.property
  have heD : (⋃ j, D j) = π '' projectCubeSet {x | H x ≠ φ x} ∪
      π '' projectCubeSet {x | σ x ≠ φ x} := by
    ext v
    constructor
    · intro hv
      obtain ⟨⟨b, z, hz⟩, a, ⟨x, hx, ha⟩, rfl⟩ := Set.mem_iUnion.mp hv
      cases b
      · exact Or.inl ⟨a, ⟨x, hx.2, ha⟩, rfl⟩
      · exact Or.inr ⟨a, ⟨x, hx.2, ha⟩, rfl⟩
    · intro hv
      rcases hv with ⟨a, ⟨x, hx, ha⟩, rfl⟩ | ⟨a, ⟨x, hx, ha⟩, rfl⟩
      · exact Set.mem_iUnion.mpr ⟨⟨false, squareOfCube x, x.2.2, hx⟩,
          a, ⟨x, ⟨rfl, hx⟩, ha⟩, rfl⟩
      · exact Set.mem_iUnion.mpr ⟨⟨true, squareOfCube x, x.2.2, hx⟩,
          a, ⟨x, ⟨rfl, hx⟩, ha⟩, rfl⟩
  let A' := A ∪ (π '' projectCubeSet {x | H x ≠ φ x} ∪ π '' projectCubeSet {x | σ x ≠ φ x})
  have hA' : ((G).induce A').Connected := by
    change ((G).induce (A ∪ _)).Connected
    rw [← heD]
    exact interfaceConnectedCore_attachedUnion G A hA D (fun j => (hD j).1) (fun j => (hD j).2)
  let K := {c : Cube // I c ≠ σ c}
  let B (c : K) := interfaceThirdStageProjectedSignReach (n := S.n) (Θ₁ := S.Θ₁) (Θ₂ := S.Θ₂) I σ c
  have hB (c : K) : ((G).induce (B c)).Connected :=
    interfaceThirdStageProjectedSignReach_connected c.property
  have htouch (c : K) : ∃ x ∈ A', ∃ y ∈ B c, x = y ∨ (G).Adj x y := by
    obtain ⟨x, hx, y, hy, hxy⟩ := auxiliaryLiftFirstIsolatedThirdStage_signReach_touches X h₃ C c c.property
    have hx' : x ∈ π '' (projectedFootprintTriangleSupport W ∪ projectCubeSet {x | σ x ≠ φ x}) := hx
    rw [Set.image_union] at hx'
    exact ⟨x, hx'.elim Or.inl (Or.inr ∘ Or.inr), y, hy, hxy⟩
  have heB : (⋃ c, B c) = π '' projectCubeSet {x | I x ≠ σ x} := by
    ext v
    constructor
    · intro hv
      obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hv
      obtain ⟨x, hx, a, ha, rfl⟩ := Set.mem_iUnion₂.mp hc
      exact ⟨a, ⟨x, interfaceThirdStageSignReach_subset c.property hx, ha⟩, rfl⟩
    · rintro ⟨a, ⟨x, hx, ha⟩, rfl⟩
      refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Set.mem_iUnion₂.mpr ?_⟩
      exact ⟨x, interfaceThirdStageSignReach_root hx, a, ha, rfl⟩
  have h := interfaceConnectedCore_touchingFamily G A' hA' B hB htouch
  rw [heB] at h
  have hstage : {x | σ x ≠ φ x} ∪ {x | I x ≠ σ x} =
      {x | σ x ≠ φ x} ∪ {x | I x ≠ φ x} := by
    ext x
    cases hi : I x <;> cases hs : σ x <;> cases hp : φ x <;> simp [hi, hs, hp]
  have hproj (Z T : Set Cube) : projectCubeSet (Z ∪ T) = projectCubeSet Z ∪ projectCubeSet T := by
    ext x
    simp [projectCubeSet, Set.mem_union, exists_or, or_and_right]
  have he : π '' projectCubeSet {x | σ x ≠ φ x} ∪ π '' projectCubeSet {x | I x ≠ σ x} =
      π '' projectCubeSet {x | σ x ≠ φ x} ∪ π '' projectCubeSet {x | I x ≠ φ x} := by
    rw [← Set.image_union, ← hproj, hstage, hproj, Set.image_union]
  change ((G).induce ((π '' projectedFootprintTriangleSupport W ∪
      (π '' projectCubeSet {x | H x ≠ φ x} ∪ π '' projectCubeSet {x | σ x ≠ φ x})) ∪
        π '' projectCubeSet {x | I x ≠ σ x})).Connected at h
  rw [Set.image_union, Set.image_union, Set.image_union, Set.union_assoc, Set.union_assoc]
  rw [Set.union_assoc, Set.union_assoc, he] at h
  exact h

/-- The projected triangles of an actual isolated expanded footprint remain
connected after closing the input in the matching's reference tiling. -/
theorem auxiliaryLiftFirstExpandedBaseFootprint_projected_connected
    (X : AuxiliaryInterfaceHistory S)
    (h₃ : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (C : AuxiliaryLiftFirstBaseComponent X) :
    ((G).induce (π '' projectedFootprintTriangleSupport
      (cylLiftFirstInterfaceExpandedFootprint X.history C))).Connected := by
  let keep := fun D => D = C
  let W := (cylLiftFirstInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects C).1
  let H := cylLiftFirstInterfaceRestrictedIntermediate X.history.lower X.history.verticalDefects keep
  let σ := cylLiftFirstInterfaceRestrictedOutput X.history.lower X.history.verticalDefects keep
  let I := cylLiftFirstInterfaceRestrictedInterface X.history keep
  let T := projectedFootprintTriangleSupport W ∪ projectCubeSet {x | H x ≠ φ x} ∪
    projectCubeSet {x | σ x ≠ φ x} ∪ projectCubeSet {x | I x ≠ φ x}
  let F := interfaceReferenceTilingClosure φ T
  let A := π '' T
  let B (q : ↥F) := π '' projectedPlaquetteTriangles q.val.1
  have hA : ((G).induce A).Connected := auxiliaryLiftFirstExpandedBaseInput_connected X h₃ C
  have hB (q : ↥F) : ((G).induce (B q)).Connected := by
    exact auxiliaryFaceProjectedTriangles_connected q.val.1
  have hmeet (q : ↥F) : (A ∩ B q).Nonempty := by
    obtain ⟨v, hv, ht⟩ := q.property.2
    exact ⟨π v, ⟨v, ht, rfl⟩, ⟨v, hv, rfl⟩⟩
  have he : (⋃ q, B q) = π '' projectedFootprintTriangleSupport F := by
    ext v
    constructor
    · intro hv
      obtain ⟨q, u, hu, rfl⟩ := Set.mem_iUnion.mp hv
      exact ⟨u, ⟨q.val, q.property, by simpa [projectedPlaquetteTriangles] using hu⟩, rfl⟩
    · rintro ⟨u, ⟨q, hq, hu⟩, rfl⟩
      refine Set.mem_iUnion.mpr ⟨⟨q, hq⟩, u, ?_, rfl⟩
      simpa [projectedPlaquetteTriangles] using hu
  have hsub : A ⊆ π '' projectedFootprintTriangleSupport F := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨q, hq, hvq⟩ := auxiliaryReference_covers_triangle S v
    exact ⟨v, ⟨q, ⟨hq, v, hvq, hv⟩, by simpa [projectedPlaquetteTriangles] using hvq⟩, rfl⟩
  have h := interfaceConnectedCore_attachedUnion G A hA B hB hmeet
  rw [he, Set.union_eq_right.mpr hsub] at h
  exact h

end TiltedIsing.Impl.Interface
