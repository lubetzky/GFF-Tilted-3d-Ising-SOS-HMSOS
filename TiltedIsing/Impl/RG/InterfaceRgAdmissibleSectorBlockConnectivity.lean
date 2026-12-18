-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorMarkConnectivity
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryExpandedConnectivity
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPatternFaces
import TiltedIsing.Impl.Interface.ConnectedCarrierUnion
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined

/-! # Connected supports of isolated active history blocks -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Contact" => U.family.Plaquette (some s)
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n (U.sectorEquiv s))
  (InterfaceMatchingSector.Θ₁ (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₂ (U.sectorEquiv s))
local notation "G" => honeycombTorus (InterfaceMatchingSector.n (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₁ (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₂ (U.sectorEquiv s))
local notation "π" => quotientHex Λ

/-- The quotient triangle support of a reference window on the matching cylinder. -/
def auxiliaryContactWindowTriangleSupport (W : Finset Contact) : Set (QuotientHexVertex Λ) :=
  periodicPatternSupport (InterfaceMatchingSector.n (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₁ (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₂ (U.sectorEquiv s))
    ((W.subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s))

theorem mem_auxiliaryContactWindowTriangleSupport_iff (W : Finset Contact)
    (v : QuotientHexVertex Λ) :
    v ∈ auxiliaryContactWindowTriangleSupport U s W ↔
      ∃ q : ↥Ref, q.val ∈ W ∧ v ∈ periodicTileEdge _ _ _ (auxiliaryContactReferenceTile U s q) := by
  unfold auxiliaryContactWindowTriangleSupport
  rw [Finset.mem_coe, TiltedIsing.Impl.Lozenge.mem_periodicPatternSupport_iff]
  constructor
  · rintro ⟨e, he, hv⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp he
    exact ⟨q, Finset.mem_subtype.mp hq, by simpa [periodicTileEdge, Sym2.mem_iff] using hv⟩
  · rintro ⟨q, hq, hv⟩
    exact ⟨_, Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr hq),
      by simpa [periodicTileEdge, Sym2.mem_iff] using hv⟩

private theorem auxiliaryContactWindowTriangles_image_of_reference
    (W : Set OrientedReferenceFace) (hW : W ⊆ orientedReferenceFaces (auxiliaryReference S₀))
    (A : Finset (CylOrientedFace (auxiliaryPeriodMap S₀)))
    (hA : (A : Set _) = cylOrientedFace (auxiliaryPeriodMap S₀) '' W) :
    auxiliaryContactWindowTriangleSupport U s (auxiliaryWindowContactFaces U s A) =
      π '' projectedFootprintTriangleSupport W := by
  let e := U.auxiliaryPlaquetteEquiv s
  have hr (q : OrientedReferenceFace) (hq : q ∈ W) :
      e.symm (interfaceCylinderPlaquetteProjection S₀ q.1) ∈ Ref := by
    apply (auxiliaryContactFace_equiv_mem U s _ (auxiliaryReference_plaquettes_finite S₀) _).mpr
    exact ⟨q.1, (hW hq).1, (e.apply_symm_apply _).symm⟩
  have hm (q : OrientedReferenceFace) (hq : q ∈ W) (v : QuotientHexVertex Λ) :
      v ∈ periodicTileEdge _ _ _ (auxiliaryContactReferenceTile U s
        ⟨e.symm (interfaceCylinderPlaquetteProjection S₀ q.1), hr q hq⟩) ↔
        v ∈ π '' projectedPlaquetteTriangles q.1 := by
    obtain ⟨_, hplaquette⟩ := orientedReferenceFace_positive_of_monotone _
      (auxiliaryReference_isMonotone S₀) q (hW hq)
    rw [auxiliaryContactReferenceTile_eq_projectPeriodicTile U s _ _ hplaquette _
      (e.apply_symm_apply _), periodicTileEdge_project _ _ _ _ (plaquetteEdge_adj _ _)]
    simp [projectedPlaquetteTriangles, Sym2.mem_iff]
  ext v
  rw [mem_auxiliaryContactWindowTriangleSupport_iff]
  constructor
  · rintro ⟨p, hp, hv⟩
    obtain ⟨r, hAr, he⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hq, rfl⟩ := hA ▸ Finset.mem_coe.mpr hAr
    have hcode : (⟨e.symm (interfaceCylinderPlaquetteProjection S₀ q.1), hr q hq⟩ : ↥Ref) = p :=
      Subtype.ext he
    obtain ⟨x, hx, rfl⟩ := (hm q hq v).mp (hcode.symm ▸ hv)
    exact ⟨x, ⟨q, hq, by simpa [projectedPlaquetteTriangles] using hx⟩, rfl⟩
  · rintro ⟨x, ⟨q, hq, hx⟩, rfl⟩
    refine ⟨⟨_, hr q hq⟩, ?_, (hm q hq _).mpr ⟨x, by simpa [projectedPlaquetteTriangles] using hx, rfl⟩⟩
    apply Finset.mem_image.mpr
    exact ⟨cylOrientedFace (auxiliaryPeriodMap S₀) q,
      Finset.mem_coe.mp (hA.symm ▸ Set.mem_image_of_mem _ hq), rfl⟩

/-- Every actual normalized history block covers a connected set of quotient triangles. -/
theorem auxiliaryNormalizedBlockFootprint_connected
    (h₃ : AuxiliarySectorVerticalActive S₀) (B : AuxiliaryNormalizedBlock S₀) :
    ((G).induce (auxiliaryContactWindowTriangleSupport U s
      (auxiliaryNormalizedBlockFootprint U s B))).Connected := by
  let X := B.val
  let E := auxiliaryHistoryExpandedFootprint X
  let A := AuxiliaryHistoryBaseComponent X
  let H := (overlapGraph E).induce (Finset.univ : Finset A)
  have hH : H.Connected := ((auxiliaryHistoryExpandedComponents_isOverlapPartition X).2.1
    _ (B.property.symm ▸ Finset.mem_singleton_self Finset.univ)).2
  let P (j : ↥(↑(Finset.univ : Finset A) : Set A)) :=
    auxiliaryContactWindowTriangleSupport U s (auxiliaryWindowContactFaces U s (E j.val))
  have hP (j : ↥(↑(Finset.univ : Finset A) : Set A)) : ((G).induce (P j)).Connected := by
    unfold P
    rw [auxiliaryContactWindowTriangles_image_of_reference U s
      (cylInterfaceExpandedFootprint X.history j.val) (fun _ hq => hq.1) (E j.val)
      (Set.Finite.coe_toFinset _)]
    exact auxiliaryExpandedBaseFootprint_projected_connected X h₃ j.val
  have hE {a b : ↥(↑(Finset.univ : Finset A) : Set A)} (hab : H.Adj a b) :
      ((G).induce (P a ∪ P b)).Connected := by
    obtain ⟨r, ha, hb⟩ := Finset.not_disjoint_iff.mp hab.2
    let p : Contact := (U.auxiliaryPlaquetteEquiv s).symm (auxiliaryBondOrbitEquiv S₀ r.1)
    have hpa : p ∈ auxiliaryWindowContactFaces U s (E a.val) := Finset.mem_image_of_mem _ ha
    have hpb : p ∈ auxiliaryWindowContactFaces U s (E b.val) := Finset.mem_image_of_mem _ hb
    have href : p ∈ Ref := auxiliaryHistoryExpandedFaces_contact_subset U s X
      (Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨a.val, a.property, ha⟩))
    let q : ↥Ref := ⟨p, href⟩
    let v := (auxiliaryContactReferenceTile U s q).1
    have hv : v ∈ periodicTileEdge _ _ _ (auxiliaryContactReferenceTile U s q) := by
      simp [v, periodicTileEdge, Sym2.mem_iff]
    exact (G).induce_union_connected (hP a).preconnected (hP b).preconnected
      ⟨v, (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mpr ⟨q, hpa, hv⟩,
        (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mpr ⟨q, hpb, hv⟩⟩
  have he : (⋃ a, P a) = auxiliaryContactWindowTriangleSupport U s
      (auxiliaryNormalizedBlockFootprint U s B) := by
    ext v
    constructor
    · intro hv
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hv
      obtain ⟨q, hq, hv⟩ := (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mp ha
      obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hq
      exact (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mpr
        ⟨q, Finset.mem_image.mpr ⟨r, Finset.mem_biUnion.mpr ⟨a.val, a.property, hr⟩, he⟩, hv⟩
    · intro hv
      obtain ⟨q, hq, hv⟩ := (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mp hv
      obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hq
      obtain ⟨a, ha, har⟩ := Finset.mem_biUnion.mp hr
      exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩,
        (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mpr
          ⟨q, Finset.mem_image.mpr ⟨r, har, he⟩, hv⟩⟩
  rw [← he]
  exact carrierUnion_connected_of_edgeUnions H G P hH hP hE

/-- All projected triangles of a cube changed at any of the three actual
stages of an isolated history block lie in the block's contact window. -/
theorem auxiliaryNormalizedBlock_stageChange_in_window
    (B : AuxiliaryNormalizedBlock S₀) (σ : Cube → Bool)
    (hσ : σ = B.val.history.lower.intermediate ∨ σ = B.val.history.lower.finalSurface ∨
      σ = B.val.history.interface)
    (c : Cube) (hc : σ c ≠ auxiliaryReference S₀ c)
    {v : HexVertex} (hv : v ∈ cubeProjectionTriangles c) :
    π v ∈ auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) := by
  obtain ⟨q, hq, hvq⟩ := auxiliaryReference_covers_triangle S₀ v
  obtain ⟨C, hC⟩ := auxiliaryHistory_stageChange_mem_expandedFootprint B.val σ hσ c hc hq hvq hv
  let e := U.auxiliaryPlaquetteEquiv s
  let p := e.symm (interfaceCylinderPlaquetteProjection S₀ q.1)
  have hp : p ∈ auxiliaryNormalizedBlockFootprint U s B := by
    apply Finset.mem_image.mpr
    exact ⟨cylOrientedFace (auxiliaryPeriodMap S₀) q,
      Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ _, hC⟩, rfl⟩
  let r : ↥Ref := ⟨p, auxiliaryHistoryExpandedFaces_contact_subset U s B.val hp⟩
  apply (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mpr
  refine ⟨r, hp, ?_⟩
  obtain ⟨_, hplaquette⟩ := orientedReferenceFace_positive_of_monotone _
    (auxiliaryReference_isMonotone S₀) q hq
  rw [auxiliaryContactReferenceTile_eq_projectPeriodicTile U s _ _ hplaquette r
    (e.apply_symm_apply _), periodicTileEdge_project _ _ _ _ (plaquetteEdge_adj _ _)]
  simpa [projectedPlaquetteTriangles, Sym2.mem_iff] using
    (Set.mem_image_of_mem π (show v ∈ (projectedPlaquetteTriangles q.1 : Set _) from hvq))

/-- The actual third-stage owner retains the projected lower graph faces in
its complete two-square collar. A common face is in the original vertical footprint.
A new face has an endpoint changed by the lower history (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_verticalOwnerFace_in_window
    (B : AuxiliaryNormalizedBlock S₀) (d : ↥B.val.history.verticalDefects)
    (b : Bond) (hb : IsReferencePlaquette B.val.history.lower.finalSurface b)
    (h₀ : axisPlanePoint 2 b.1 ∈ nbhd2 (cylAxisSupportLift (auxiliaryPeriodMap S₀) 2 d.val.support))
    (h₁ : axisPlanePoint 2 (b.1 + TiltedIsing.unitVec b.2) ∈
      nbhd2 (cylAxisSupportLift (auxiliaryPeriodMap S₀) 2 d.val.support))
    {v : HexVertex} (hv : v ∈ projectedPlaquetteTriangles b) :
    π v ∈ auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) := by
  let X := B.val
  let H := X.history
  let f : OrientedReferenceFace := (b, H.lower.finalSurface b.1)
  by_cases hf : f ∈ orientedReferenceFaces (auxiliaryReference S₀)
  · let a : CylInterfaceBaseObject H.lower H.verticalDefects := .inr d
    let C := (cylInterfaceBaseOverlapGraph H.lower H.verticalDefects).connectedComponentMk a
    have hC : f ∈ (cylInterfaceBaseFootprintComponents H.lower H.verticalDefects C).1 :=
      Set.mem_iUnion₂.mpr ⟨a, (SimpleGraph.ConnectedComponent.mem_supp_iff C a).mpr rfl, hf, h₀, h₁⟩
    have hfW : cylOrientedFace (auxiliaryPeriodMap S₀) f ∈ auxiliaryHistoryExpandedFaces X :=
      Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ _, auxiliaryHistoryExpandedFootprint_contains_old
        X C ⟨f, hC, rfl⟩⟩
    let e := U.auxiliaryPlaquetteEquiv s
    let p := e.symm (interfaceCylinderPlaquetteProjection S₀ b)
    have hp : p ∈ auxiliaryNormalizedBlockFootprint U s B := Finset.mem_image_of_mem _ hfW
    let r : ↥Ref := ⟨p, auxiliaryHistoryExpandedFaces_contact_subset U s X hp⟩
    apply (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mpr
    refine ⟨r, hp, ?_⟩
    obtain ⟨_, hplaquette⟩ := orientedReferenceFace_positive_of_monotone _
      (auxiliaryReference_isMonotone S₀) f hf
    rw [auxiliaryContactReferenceTile_eq_projectPeriodicTile U s _ _ hplaquette r
      (e.apply_symm_apply _), periodicTileEdge_project _ _ _ _ (plaquetteEdge_adj _ _)]
    simpa [f, projectedPlaquetteTriangles, Sym2.mem_iff] using
      (Set.mem_image_of_mem π (show v ∈ (projectedPlaquetteTriangles b : Set _) from hv))
  · have hchange : H.lower.finalSurface b.1 ≠ auxiliaryReference S₀ b.1 ∨
        H.lower.finalSurface (b.1 + TiltedIsing.unitVec b.2) ≠
          auxiliaryReference S₀ (b.1 + TiltedIsing.unitVec b.2) := by
      by_contra! he
      exact hf ((orientedReferenceFaces_mem_congr H.lower.finalSurface (auxiliaryReference S₀)
        f he.1 he.2).mp ⟨hb, rfl⟩)
    rcases hchange with hl | hr
    · exact auxiliaryNormalizedBlock_stageChange_in_window U s B H.lower.finalSurface
        (Or.inr (Or.inl rfl)) b.1 hl (Finset.mem_biUnion.mpr
          ⟨(b.2, true), Finset.mem_univ _, by simpa [cubeBoundaryBond] using hv⟩)
    · exact auxiliaryNormalizedBlock_stageChange_in_window U s B H.lower.finalSurface
        (Or.inr (Or.inl rfl)) (b.1 + TiltedIsing.unitVec b.2) hr (Finset.mem_biUnion.mpr
          ⟨(b.2, false), Finset.mem_univ _, by simpa [cubeBoundaryBond] using hv⟩)

/-- The original pattern contains the projected lower graph faces in
the two-square collar of an actual third-stage change (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_verticalCollarFace_in_window
    (B : AuxiliaryNormalizedBlock S₀) (c : Cube)
    (hc : B.val.history.interface c ≠ B.val.history.lower.finalSurface c)
    (b : Bond) (hb : IsReferencePlaquette B.val.history.lower.finalSurface b)
    (h₀ : axisPlanePoint 2 b.1 ∈ nbhd2 {squareOfCube c})
    (h₁ : axisPlanePoint 2 (b.1 + TiltedIsing.unitVec b.2) ∈ nbhd2 {squareOfCube c})
    {v : HexVertex} (hv : v ∈ projectedPlaquetteTriangles b) :
    π v ∈ auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) := by
  let H := B.val.history
  have howner : ∃ d ∈ H.verticalDefects,
      axisPlanePoint 2 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S₀) 2 d.support := by
    by_contra! hn
    apply hc
    rw [H.interfaceIsPatch]
    exact combineCylAxisDefectFamily_eq_off_support H.verticalDefects H.verticalSeparated c
      (fun d hd h => hn d hd h)
  obtain ⟨d, hd, hcd⟩ := howner
  have hs : {squareOfCube c} ⊆ cylAxisSupportLift (auxiliaryPeriodMap S₀) 2 d.support := by
    rintro _ rfl
    exact hcd
  exact auxiliaryNormalizedBlock_verticalOwnerFace_in_window U s B ⟨d, hd⟩ b hb
    (nbhd2_mono_of_subset hs h₀) (nbhd2_mono_of_subset hs h₁) hv

end
end TiltedIsing.Impl.RG
