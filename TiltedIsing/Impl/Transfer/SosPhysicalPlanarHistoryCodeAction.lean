-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryDecode
public import TiltedIsing.Impl.Sos.PlanarHistoryTranslationEquiv

/-! # Translating an anchored SOS code on its proper reference -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Move the whole component to the translated reference, restoring
the old height before selecting the new tile's height. -/
def SosPlanarHistoryCode.translateWithReference
    (φ : PlanarFootprintReference) (v : Cube) (d : SosPlanarHistoryCode) :
    SosPlanarHistoryCode :=
  ((d.denormalize φ).shift v).normalize (planarHistory_referenceShift v φ)

/-- Translation of decoded histories and translation of normalized codes
agree, with both sorting stages using the same reference transport. -/
theorem sosPlanarNormalizedHistoryCode_translate {φ : PlanarFootprintReference}
    (v : Cube) (P : Finset (HexVertex × HexVertex)) (h : SosFinitePlanarHistory φ) :
    ((sosPlanarHistoryCode P h).normalize φ).translateWithReference φ v =
      (sosPlanarHistoryCode (translatedPattern (-diagProj v) P) (h.shift v)).normalize
        (planarHistory_referenceShift v φ) := by
  unfold SosPlanarHistoryCode.translateWithReference
  rw [SosPlanarHistoryCode.denormalize_normalize, sosPlanarHistoryCode_shift]

private theorem shift_diagonalShift_commute (v : Cube) (k : ℤ) (d : SosPlanarHistoryCode) :
    (d.diagonalShift k).shift v = (d.shift v).diagonalShift k := by
  simp only [SosPlanarHistoryCode.shift, SosPlanarHistoryCode.diagonalShift, Finset.image_image,
    Function.comp_def, sub_sub]
  rw [add_comm (k,k,k) v]

private theorem chosenAnchor_eq_of_tile (φ : PlanarFootprintReference)
    (P : Finset (HexVertex × HexVertex)) (hP : ∃ t ∈ P, True)
    (hφ : (P : Set _) ⊆ φ.tiling) :
    sosPlanarHistoryAnchorHeight φ P =
      (φ.face ⟨hP.choose, hφ hP.choose_spec.1⟩).val.1.2.2 := by
  unfold sosPlanarHistoryAnchorHeight
  rw [dite_eq_left hP, dite_eq_left (hφ hP.choose_spec.1)]

private theorem anchorHeight_delta_eq (v : Cube) (φ ψ : PlanarFootprintReference)
    (P : Finset (HexVertex × HexVertex)) (hφ : (P : Set _) ⊆ φ.tiling)
    (hψ : (P : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected) :
    let Q := translatedPattern (-diagProj v) P
    sosPlanarHistoryAnchorHeight (planarHistory_referenceShift v φ) Q -
        sosPlanarHistoryAnchorHeight φ P =
      sosPlanarHistoryAnchorHeight (planarHistory_referenceShift v ψ) Q -
        sosPlanarHistoryAnchorHeight ψ P := by
  let u := -diagProj v
  let Q := translatedPattern u P
  have hP : ∃ e ∈ P, True := by
    obtain ⟨⟨x,hx⟩⟩ := hconn.nonempty
    obtain ⟨e,he,_⟩ := (mem_triangleSupport_iff P x).mp hx
    exact ⟨e,he,trivial⟩
  have hQ : ∃ e ∈ Q, True := by
    refine ⟨translatedEdge u hP.choose, ?_, trivial⟩
    exact (mem_translatedPattern u P hP.choose).mpr hP.choose_spec.1
  obtain ⟨e, he⟩ := (edgeTranslationEquiv u).surjective hQ.choose
  change translatedEdge u e = hQ.choose at he
  have heP : e ∈ P :=
    (mem_translatedPattern u P e).mp (he.symm ▸ hQ.choose_spec.1)
  have hshift (χ : PlanarFootprintReference) (hχ : (P : Set _) ⊆ χ.tiling) :
      (Q : Set _) ⊆ (planarHistory_referenceShift v χ).tiling := by
    intro t ht
    obtain ⟨s, rfl⟩ := (edgeTranslationEquiv u).surjective t
    exact (latticeShiftReference_tiling v χ s).mpr
      (hχ ((mem_translatedPattern u P s).mp ht))
  have hnew (χ : PlanarFootprintReference) (hχ : (P : Set _) ⊆ χ.tiling) :
      sosPlanarHistoryAnchorHeight (planarHistory_referenceShift v χ) Q =
        (χ.face ⟨e, hχ heP⟩).val.1.2.2 - v.2.2 := by
    rw [chosenAnchor_eq_of_tile _ _ hQ (hshift χ hχ)]
    exact congrArg (fun c : Cube => c.2.2) (sosPlanarHistoryFace_shift_base χ v
      ⟨e, hχ heP⟩ ⟨hQ.choose, hshift χ hχ hQ.choose_spec.1⟩ he.symm)
  obtain ⟨k, hk⟩ := planarHistory_commonLift_after_diagonalShift φ ψ P hφ hψ hconn
  let ψ' := planarHistory_referenceShift (k,k,k) ψ
  have hψ' : (P : Set _) ⊆ ψ'.tiling := by
    change _ ⊆ (planarHistory_referenceShift (k,k,k) ψ).tiling
    rwa [planarHistory_referenceShift_tiling_diagonal]
  have hheight (t : HexVertex × HexVertex) (ht : t ∈ P) :
      (φ.face ⟨t, hφ ht⟩).val.1.2.2 = (ψ.face ⟨t, hψ ht⟩).val.1.2.2 - k := by
    let a := (φ.face ⟨t, hφ ht⟩).val
    let b := (ψ'.face ⟨t, hψ' ht⟩).val
    have ha : SosFinitePlanarHistory.faceTile (a,true) = t := φ.face_edge ⟨t,_⟩
    have hb : SosFinitePlanarHistory.faceTile (b,true) = t := ψ'.face_edge ⟨t,_⟩
    have ha' : (a,true) ∈ orientedReferenceFaces ψ'.spin :=
      ((Set.ext_iff.mp hk (a,true)).mp
        ⟨planarHistory_canonicalFace_mem φ ⟨t,hφ ht⟩, ha.symm ▸ ht⟩).1
    have hface := planarHistory_faceTile_injective ψ' ha'
      (planarHistory_canonicalFace_mem ψ' ⟨t,hψ' ht⟩) (ha.trans hb.symm)
    have hbase := sosPlanarHistoryFace_diagonalShift_base ψ k ⟨t,hψ ht⟩ ⟨t,hψ' ht⟩ rfl
    exact (congrArg (fun q : OrientedReferenceFace => q.1.1.2.2) hface).trans
      (congrArg (fun c : Cube => c.2.2) hbase)
  change sosPlanarHistoryAnchorHeight (planarHistory_referenceShift v φ) Q -
      sosPlanarHistoryAnchorHeight φ P = _
  rw [hnew φ hφ, hnew ψ hψ, chosenAnchor_eq_of_tile φ P hP hφ,
    chosenAnchor_eq_of_tile ψ P hP hψ, hheight e heP, hheight _ hP.choose_spec.1]
  omega

/-- Spatial translation of a normalized component uses only its code
and enlarged pattern. Any proper reference containing that connected
pattern produces the same translated code. -/
theorem SosPlanarHistoryCode.translateWithReference_eq_of_commonPattern
    (d : SosPlanarHistoryCode) (v : Cube) (φ ψ : PlanarFootprintReference)
    (hφ : (d.pattern : Set _) ⊆ φ.tiling) (hψ : (d.pattern : Set _) ⊆ ψ.tiling)
    (hc : (honeycomb.induce (triangleSupport d.pattern : Set HexVertex)).Connected) :
    d.translateWithReference φ v = d.translateWithReference ψ v := by
  unfold SosPlanarHistoryCode.translateWithReference SosPlanarHistoryCode.denormalize
  rw [SosPlanarHistoryCode.normalize_eq_diagonalShift, SosPlanarHistoryCode.normalize_eq_diagonalShift,
    shift_diagonalShift_commute, shift_diagonalShift_commute,
    SosPlanarHistoryCode.diagonalShift_add, SosPlanarHistoryCode.diagonalShift_add]
  have h := anchorHeight_delta_eq v φ ψ d.pattern hφ hψ hc
  change (d.shift v).diagonalShift
    (-sosPlanarHistoryAnchorHeight φ d.pattern +
      sosPlanarHistoryAnchorHeight (planarHistory_referenceShift v φ) (d.shift v).pattern) =
    (d.shift v).diagonalShift
      (-sosPlanarHistoryAnchorHeight ψ d.pattern +
        sosPlanarHistoryAnchorHeight (planarHistory_referenceShift v ψ) (d.shift v).pattern)
  congr 1
  change sosPlanarHistoryAnchorHeight (planarHistory_referenceShift v φ) (d.shift v).pattern -
      sosPlanarHistoryAnchorHeight φ d.pattern =
    sosPlanarHistoryAnchorHeight (planarHistory_referenceShift v ψ) (d.shift v).pattern -
      sosPlanarHistoryAnchorHeight ψ d.pattern at h
  omega

/-- Translate a code by using a proper reference of its own enlarged
pattern. On the coherent code support this choice gives the actual
transport on every proper common lift. -/
def SosPlanarHistoryCode.spatialShift (v : Cube) (d : SosPlanarHistoryCode) :
    SosPlanarHistoryCode :=
  if h : ∃ φ : PlanarFootprintReference, (d.pattern : Set _) ⊆ φ.tiling then
    d.translateWithReference h.choose v
  else d.shift v

/-- The reference-independent code operation agrees with the geometric
transport whenever the enlarged pattern is connected and present. -/
theorem SosPlanarHistoryCode.spatialShift_eq (v : Cube) (d : SosPlanarHistoryCode)
    (φ : PlanarFootprintReference) (hφ : (d.pattern : Set _) ⊆ φ.tiling)
    (hc : (honeycomb.induce (triangleSupport d.pattern : Set HexVertex)).Connected) :
    d.spatialShift v = d.translateWithReference φ v := by
  have hex : ∃ ψ : PlanarFootprintReference, (d.pattern : Set _) ⊆ ψ.tiling := ⟨φ, hφ⟩
  unfold SosPlanarHistoryCode.spatialShift
  rw [dite_eq_left hex]
  exact d.translateWithReference_eq_of_commonPattern v _ _ hex.choose_spec hφ hc

/-- Spatial transport on the joint record in diagonal coordinates.
Each coordinate uses one translated query, with whole-component code
transport performed in its discrete window alphabet. -/
def sosHistoryJointSpatialShift (u : HexCoord) (x : SosHistoryJointRecord) :
    SosHistoryJointRecord
  | Sum.inl e => x (Sum.inl (translatedEdge u e))
  | Sum.inr A =>
    let d : SosPlanarHistoryObservation := x (Sum.inr (A.image (translateHex u)))
    Option.map (fun F => F.image (SosPlanarHistoryCode.spatialShift (u.1,u.2,0))) d

theorem sosHistoryJointSpatialShift_continuous (u : HexCoord) :
    Continuous (sosHistoryJointSpatialShift u) := by
  apply continuous_pi
  intro i
  cases i with
  | inl e => exact continuous_apply (Sum.inl (translatedEdge u e))
  | inr A =>
    let f (d : SosPlanarHistoryObservation) : SosPlanarHistoryObservation :=
      Option.map (fun F => F.image (SosPlanarHistoryCode.spatialShift (u.1,u.2,0))) d
    change Continuous (f ∘ (fun x : SosHistoryJointRecord => x (Sum.inr (A.image (translateHex u)))))
    exact continuous_of_discreteTopology.comp (continuous_apply _)

end
end TiltedIsing.Impl.Transfer
end
