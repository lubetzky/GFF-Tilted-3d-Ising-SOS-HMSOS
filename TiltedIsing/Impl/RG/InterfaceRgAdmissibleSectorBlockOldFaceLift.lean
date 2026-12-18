-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryOldCover
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockFirstExit
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorLabelEligibility
import TiltedIsing.Impl.Lozenge.GeometryPeriodicClosure
import TiltedIsing.Impl.RG.HmsosRgGeometricLift
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPatternFaces
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # Common-lift representatives of original-owner faces -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourTransferRegion
open scoped Classical

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- An original-owner reference face projects into the actual block window. -/
theorem auxiliaryNormalizedBlock_oldFace_in_window
    (B : AuxiliaryNormalizedBlock S₀)
    (d : AuxiliaryOldOwner B.val) (f : OrientedReferenceFace)
    (hf : f ∈ orientedReferenceFaces (auxiliaryReference S₀))
    (hd : cylOrientedFace (auxiliaryPeriodMap S₀) f ∈ auxiliaryOldOwnerFaces B.val d)
    {v : HexVertex} (hv : v ∈ projectedPlaquetteTriangles f.1) :
    quotientHex Λ v ∈ auxiliaryContactWindowTriangleSupport U s
      (auxiliaryNormalizedBlockFootprint U s B) := by
  let X := B.val
  let q := cylOrientedFace (auxiliaryPeriodMap S₀) f
  have hq : q ∈ ⋃ C ∈ (Finset.univ : Finset (AuxiliaryHistoryBaseComponent X)),
      cylOrientedFace (auxiliaryPeriodMap S₀) ''
        (cylInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects C).1 := by
    rw [auxiliaryHistory_blockOldFaces_eq_ownerUnion X Finset.univ]
    exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, hd⟩⟩
  obtain ⟨C, hC, hOld⟩ := Set.mem_iUnion₂.mp hq
  have hExpanded : q ∈ auxiliaryHistoryExpandedFaces X :=
    Finset.mem_biUnion.mpr ⟨C, hC, auxiliaryHistoryExpandedFootprint_contains_old X C hOld⟩
  let e := U.auxiliaryPlaquetteEquiv s
  let p := e.symm (interfaceCylinderPlaquetteProjection S₀ f.1)
  have hp : p ∈ auxiliaryNormalizedBlockFootprint U s B := Finset.mem_image_of_mem _ hExpanded
  let r : ↥(interfacePerturbedContactFaces U s (auxiliaryReference S₀)) :=
    ⟨p, auxiliaryHistoryExpandedFaces_contact_subset U s X hp⟩
  apply (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mpr
  refine ⟨r, hp, ?_⟩
  obtain ⟨_, hplaquette⟩ := orientedReferenceFace_positive_of_monotone _
    (auxiliaryReference_isMonotone S₀) f hf
  rw [auxiliaryContactReferenceTile_eq_projectPeriodicTile U s _ _ hplaquette r
    (e.apply_symm_apply _), periodicTileEdge_project _ _ _ _ (plaquetteEdge_adj _ _)]
  simpa [projectedPlaquetteTriangles, Sym2.mem_iff] using
    (Set.mem_image_of_mem (quotientHex Λ) (show v ∈ (projectedPlaquetteTriangles f.1 : Set _) from hv))

/-- A physical face with both quotient triangles in the pattern has a
period translate supported on the selected connected lift. -/
theorem supportedFace_lifts {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (P : TorusPartialMatching L)
    (hP : ((quotientHoneycomb L).induce P.support).Connected) (root : P.liftSupport)
    (f : OrientedReferenceFace)
    (support : ∀ v ∈ projectedPlaquetteTriangles f.1, quotientHex L v ∈ P.support) :
    ∃ a : L,
      let g : OrientedReferenceFace := (interfaceTranslateBond (matchingPeriodHom M a) f.1, f.2)
      cylOrientedFace (matchingPeriodHom M) g = cylOrientedFace (matchingPeriodHom M) f ∧
      IsWBond (P.liftComponent root) g.1 := by
  obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty f.1
  obtain ⟨w, hw, he⟩ := liftComponent_projects_onto_support P hP root (support v hv)
  obtain ⟨hpw, hcolor⟩ := (quotientHex_eq_iff L w v).mp he
  let a : L := ⟨w.1 - v.1, hpw⟩
  let g := interfaceTranslateBond (matchingPeriodHom M a) f.1
  have hw' : w = translateHex a.val v := by
    exact Prod.ext (by change w.1 = v.1 + (w.1 - v.1); abel) hcolor
  have hproj : (projectedPlaquetteTriangles g : Set HexVertex) =
      translateHex a.val '' (projectedPlaquetteTriangles f.1 : Set HexVertex) := by
    rw [show g = interfaceTranslateBond (matchingPeriodHom M a) f.1 from rfl,
      projectedPlaquetteTriangles_translateBond, diagProj_matchingPeriodHom]
    ext y
    exact exists_congr fun u => and_congr Iff.rfl eq_comm
  refine ⟨a, ?_, projectedFace_in_lift_of_one P root g ?_ (u := w) ?_ hw⟩
  · unfold cylOrientedFace
    apply congrArg (fun x => ((x, f.1.2), f.2))
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact ⟨a, by change matchingPeriodHom M a = f.1.1 + matchingPeriodHom M a - f.1.1; abel⟩
  · intro x hx
    change x ∈ (projectedPlaquetteTriangles g : Set HexVertex) at hx
    rw [hproj] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    change quotientHex L (translateHex a.val y) ∈ P.support
    rw [quotientHex_translate_period a.property]
    exact support y hy
  · change w ∈ (projectedPlaquetteTriangles g : Set HexVertex)
    rw [hproj, hw']
    exact ⟨v, hv, rfl⟩

/-- Every original-owner reference face orbit in the actual block has a
representative contained in the selected connected lift. The proof uses
the owner's membership in the old footprint, so it also covers faces
whose two endpoints enter the owner's collar through different columns
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryNormalizedBlock_oldFace_lifts
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆ P.support)
    (d : AuxiliaryOldOwner B.val) (f : OrientedReferenceFace)
    (hf : f ∈ orientedReferenceFaces (auxiliaryReference S₀))
    (hd : cylOrientedFace (auxiliaryPeriodMap S₀) f ∈ auxiliaryOldOwnerFaces B.val d) :
    ∃ a : Λ,
      let g : OrientedReferenceFace := (interfaceTranslateBond (auxiliaryPeriodMap S₀ a) f.1, f.2)
      cylOrientedFace (auxiliaryPeriodMap S₀) g = cylOrientedFace (auxiliaryPeriodMap S₀) f ∧
      ∀ v ∈ projectedPlaquetteTriangles g.1, v ∈ P.liftComponent root := by
  have support (v : HexVertex) (hv : v ∈ projectedPlaquetteTriangles f.1) :
      quotientHex Λ v ∈ P.support :=
    hW (auxiliaryNormalizedBlock_oldFace_in_window U s B d f hf hd hv)
  exact supportedFace_lifts (S₀).planeMatching P hP root f support

/-- Each stored old owner face has a representative whose copy is an
actual oriented face of the other reference and has the same diagonal
torus tile. This uses the common lift of the full owner footprint. -/
theorem auxiliaryNormalizedBlock_oldFace_copy_reference
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆ P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N) (height : ℤ)
    (d : AuxiliaryOldOwner B.val) (f : OrientedReferenceFace)
    (hf : f ∈ orientedReferenceFaces (auxiliaryReference S₀))
    (hd : cylOrientedFace (auxiliaryPeriodMap S₀) f ∈ auxiliaryOldOwnerFaces B.val d) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    let t := (a, a, a) - (b, b, b)
    let tile (q : OrientedReferenceFace) := projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (plaquetteEdge q.1.1 q.1.2)
    ∃ l : Λ,
      let g : OrientedReferenceFace := (interfaceTranslateBond (auxiliaryPeriodMap S₀ l) f.1, f.2)
      let g' : OrientedReferenceFace := (interfaceTranslateBond t g.1, g.2)
      cylOrientedFace (auxiliaryPeriodMap S₀) g = cylOrientedFace (auxiliaryPeriodMap S₀) f ∧
      IsWBond (P.liftComponent root) g.1 ∧
      g' ∈ orientedReferenceFaces (matchingSurface N) ∧ tile g' = tile f := by
  intro a b t tile
  obtain ⟨l, horbit, hlift⟩ := auxiliaryNormalizedBlock_oldFace_lifts U s B P hP root hW d f hf hd
  let φ := auxiliaryReference S₀
  let u := auxiliaryPeriodMap S₀ l
  let g : OrientedReferenceFace := (interfaceTranslateBond u f.1, f.2)
  let g' : OrientedReferenceFace := (interfaceTranslateBond t g.1, g.2)
  refine ⟨l, horbit, hlift, ?_, ?_⟩
  · obtain ⟨hbase, hnext⟩ := meetsW_of_face (b := g.1) hlift
    have compare (x : Cube) (hx : MeetsW (P.liftComponent root) x) :
        φ x = matchingSurface N (x + t) := by
      let A : Cube := (a, a, a)
      let D : Cube := (b, b, b)
      have hA : diagProj A = 0 := by simp [A, diagProj]
      obtain ⟨j, hj⟩ := hx
      have hmeet : MeetsW (P.liftComponent root) (x + A) := ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
      have h := auxiliaryRootedReference_spin_eq_of_meets (S₀).planeMatching N P hM hN
        root height (x + A) hmeet
      change φ (x + A - A) = matchingSurface N (x + A - D) at h
      rw [add_sub_cancel_right] at h
      simpa only [t, sub_eq_add_neg, add_assoc] using h
    have hperiod := auxiliaryReference_periodic S₀ l
    have left : matchingSurface N g'.1.1 = φ f.1.1 := by
      change matchingSurface N (g.1.1 + t) = φ f.1.1
      rw [← compare g.1.1 hbase]
      exact hperiod f.1.1
    have right : matchingSurface N (g'.1.1 + TiltedIsing.unitVec g'.1.2) =
        φ (f.1.1 + TiltedIsing.unitVec f.1.2) := by
      change matchingSurface N (g.1.1 + t + TiltedIsing.unitVec g.1.2) = _
      rw [add_right_comm g.1.1 t, ← compare _ hnext]
      change φ (f.1.1 + u + TiltedIsing.unitVec f.1.2) = _
      rw [add_right_comm f.1.1 u]
      exact hperiod _
    change (matchingSurface N g'.1.1 ≠ matchingSurface N (g'.1.1 + TiltedIsing.unitVec g'.1.2)) ∧
      matchingSurface N g'.1.1 = f.2
    exact ⟨by rw [left, right]; exact hf.1, left.trans hf.2⟩
  · have hdiag : diagProj t = 0 := by simp [t, diagProj, Prod.sub_def]
    have sameEdge : plaquetteEdge (g.1.1 + t) f.1.2 = plaquetteEdge g.1.1 f.1.2 := by
      rw [plaquetteEdge_translate, hdiag]
      simp [translateHex]
    change projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂ (plaquetteEdge (g.1.1 + t) f.1.2) = tile f
    rw [sameEdge]
    change projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂ (plaquetteEdge (f.1.1 + u) f.1.2) = tile f
    rw [plaquetteEdge_translate, show diagProj u = l.val from diagProj_matchingPeriodHom _ _]
    have black (x : Cube) (i : Fin 3) : (plaquetteEdge x i).1.2 = true := by
      fin_cases i <;> rfl
    exact projectPeriodicTile_translate_period l.val l.property _ (black _ _)

end TiltedIsing.Impl.RG
