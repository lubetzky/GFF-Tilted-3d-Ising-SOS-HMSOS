-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryPhysicalLimit
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCanonicalCovariance
import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryComponentShift

/-! # Physical translation between horizontal faces of the joint SOS record -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Dimers (translatePlaneMatching)
open scoped Classical
noncomputable section

private theorem palmOrientation {M : PlaneHoneycombMatching} {x : SosHistoryJointRecord}
    (hx : hmsosRawMatchingObservation M = fun e => x (Sum.inl e))
    (hp : x ∈ sosHistoryRecordPalmEvent) : M.val (blackVertex 0) = 2 := by
  have h := congrFun hx (blackVertex 0, whiteVertex 0)
  change x (Sum.inl (blackVertex 0, whiteVertex 0)) = true at hp
  rw [hp] at h
  change decide ((blackVertex 0, whiteVertex 0) ∈ surfacePlaquetteImage (matchingSurface M)) = true at h
  have hm := (hmsosMatchingSurface_edge_iff M _).mp (decide_eq_true_iff.mp h)
  apply lozengeNeighbor_injective (blackVertex 0)
  exact hm.2.symm

private theorem palmReferenceShift (M N : PlaneHoneycombMatching)
    (hM : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (hN : ∀ i : Fin 3, HasFiberEnds i (matchingSurface N))
    (hroot : M.val (blackVertex 0) = 2) (hroot' : N.val (blackVertex 0) = 2)
    (u : HexCoord) (hMN : N = translatePlaneMatching (-u) M) :
    ∃ v : HexCoord,
      let φ := sosPalmPlanarReference M hM
      let w : Cube := (v.1,v.2,TiltedIsing.columnHeight φ.spin v)
      diagProj w = u ∧
        sosPalmPlanarReference N hN = planarHistory_referenceShift w φ := by
  have hgraph := footprintStack_graph (matchingSurface M) (matchingSurface_monotone M) (hM 2)
  have hu : M.val (blackVertex u) = 2 := by
    simpa [hMN, translatePlaneMatching, translateHex, blackVertex] using hroot'
  obtain ⟨z,hz⟩ := physicalHorizontalAnchor_surjective M hgraph u hu
  let v := z-(1,1)
  have hv : v+(1,1) = z := sub_add_cancel _ _
  have ha : physicalHorizontalAnchor M (v+(1,1)) = u := hv ▸ hz
  have hN' : physicalRerootMatching M v = N := by
    rw [physicalRerootMatching, physicalHorizontalAnchor_root M hgraph hroot, hMN, ha]
    simp
  refine ⟨v,?_,?_⟩
  · rw [← ha, sosPalmPlanarReference_height_eq]
    ext <;> simp [diagProj, physicalHorizontalAnchor, physicalPalmReferenceHeight, Prod.add_def] <;> ring
  · apply hmsosPlanarReference_eq_of_spin_eq
    funext c
    change matchingSurface N (c+(1,1,1)) =
      matchingSurface M ((c+(v.1,v.2,TiltedIsing.columnHeight (sosPalmPlanarReference M hM).spin v))+(1,1,1))
    rw [← hN', physicalRerootMatching_surface M v hgraph hroot, sosPalmPlanarReference_height_eq]
    rw [physicalPalmReferenceHeight, add_right_comm]

private theorem palmColumnTile_shift (w : Cube) (φ : PlanarFootprintReference) (z : Square) :
    SosFinitePlanarHistory.faceTile
      (columnReferenceFace (planarHistory_referenceShift w φ).spin z) =
    translatedEdge (-diagProj w)
      (SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin (z+(w.1,w.2.1)))) := by
  let q := columnReferenceFace φ.spin (z+(w.1,w.2.1))
  have hh := latticeShiftReference_column w φ z
  change TiltedIsing.columnHeight (planarHistory_referenceShift w φ).spin z = _ at hh
  have he : columnReferenceFace (planarHistory_referenceShift w φ).spin z =
      (sosLocalityFaceShift w).symm q := by
    simp [columnReferenceFace, q, sosLocalityFaceShift, hh, Prod.add_def, Prod.sub_def]
    omega
  rw [he, planarHistory_faceTile_shift_diagram, Equiv.apply_symm_apply]
  rfl

private theorem historyPattern_connected
    {β : ℝ} {F : Finset SosPlanarHistoryCode}
    (h : (SosPlanarHistoryObservation.ofCodes F).IsRealizable β)
    {d : SosPlanarHistoryCode} (hd : d ∈ F) :
    (honeycomb.induce (triangleSupport d.pattern : Set HexVertex)).Connected := by
  obtain ⟨Ω, φ, hΩ, x, hx⟩ := h
  have hF : F = (Finset.univ : Finset ↥x.1.val).image
      (fun P => (sosPlanarHistoryCode P.val (x.2 P).val).normalize φ) := Option.some.inj hx
  rw [hF] at hd
  obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hd
  rw [SosPlanarHistoryCode.normalize_pattern]
  exact (sosPlanarWindowCollection_member Ω x.1 P).2

private theorem shiftedCode_flags (w : Cube) (u : HexCoord) (hw : diagProj w = u)
    (φ : PlanarFootprintReference) (d : SosPlanarHistoryCode)
    (ht : (d.pattern : Set _) ⊆ φ.tiling)
    (hc : (honeycomb.induce (triangleSupport d.pattern : Set HexVertex)).Connected)
    (h : SosFinitePlanarHistory φ) (hd : (sosPlanarHistoryCode d.pattern h).normalize φ = d)
    (c : Cube) :
    let e := d.spatialShift (u.1,u.2,0)
    e.pattern = translatedPattern (-u) d.pattern ∧
      e.stageFlags (planarHistory_referenceShift w φ) c = d.stageFlags φ (c+w) := by
  dsimp only
  have hs : diagProj (u.1,u.2,0) = diagProj w := by rw [hw]; simp [diagProj]
  have he := sosPlanarNormalizedHistoryCode_spatialShift_eq_of_diagProj d.pattern ht hc h _ _ hs
  rw [hd] at he
  have hd' :
      d.translateWithReference φ w =
        (sosPlanarHistoryCode (translatedPattern (-diagProj w) d.pattern) (h.shift w)).normalize
          (planarHistory_referenceShift w φ) :=
    (congrArg (SosPlanarHistoryCode.translateWithReference φ w) hd).symm.trans
      (sosPlanarNormalizedHistoryCode_translate w d.pattern h)
  have hf := sosPlanarHistoryCode_stageFlags d.pattern h (c+w)
  rw [hd] at hf
  rw [he, d.spatialShift_eq w φ ht hc, hd', SosPlanarHistoryCode.normalize_pattern,
    sosPlanarHistoryCode_stageFlags, hf, hw]
  exact ⟨rfl,rfl⟩

private theorem shiftedList_flags {β : ℝ} (w : Cube) (u : HexCoord) (hw : diagProj w = u)
    (φ : PlanarFootprintReference) (F : Finset SosPlanarHistoryCode)
    (hF : (SosPlanarHistoryObservation.ofCodes F).IsRealizable β)
    (hl : ∀ d ∈ F, ∃ h : SosFinitePlanarHistory φ,
      (d.pattern : Set _) ⊆ φ.tiling ∧ (sosPlanarHistoryCode d.pattern h).normalize φ = d)
    (e : HexVertex × HexVertex) (c : Cube) :
    sosNormalizedHistoryColumnFlags (planarHistory_referenceShift w φ)
      (F.image (SosPlanarHistoryCode.spatialShift (u.1,u.2,0))) (translatedEdge (-u) e) c =
    sosNormalizedHistoryColumnFlags φ F e (c+w) := by
  unfold sosNormalizedHistoryColumnFlags
  have he (p : Bool × Bool → Bool) :
      (∃ d ∈ F.image (SosPlanarHistoryCode.spatialShift (u.1,u.2,0)),
        translatedEdge (-u) e ∈ d.pattern ∧
          p (d.stageFlags (planarHistory_referenceShift w φ) c) = true) ↔
      ∃ d ∈ F, e ∈ d.pattern ∧ p (d.stageFlags φ (c+w)) = true := by
    have h (d : SosPlanarHistoryCode) (hd : d ∈ F) :
        (translatedEdge (-u) e ∈ (d.spatialShift (u.1,u.2,0)).pattern ∧
          p ((d.spatialShift (u.1,u.2,0)).stageFlags (planarHistory_referenceShift w φ) c) = true) ↔
          e ∈ d.pattern ∧ p (d.stageFlags φ (c+w)) = true := by
      obtain ⟨s,hs,hh⟩ := hl d hd
      obtain ⟨ht,hf⟩ := shiftedCode_flags w u hw φ d hs (historyPattern_connected hF hd) s hh c
      rw [ht,hf,mem_translatedPattern]
    constructor
    · rintro ⟨d,hd,he,hf⟩
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hd
      exact ⟨s,hs,(h s hs).mp ⟨he,hf⟩⟩
    · rintro ⟨d,hd,he,hf⟩
      exact ⟨_, Finset.mem_image.mpr ⟨d,hd,rfl⟩, (h d hd).mpr ⟨he,hf⟩⟩
  exact Prod.ext (Bool.decide_congr (he Prod.fst)) (Bool.decide_congr (he Prod.snd))

/-- Whenever both diagonal roots are horizontal faces, the certified
physical decoder takes their spatial translation to a physical rerooting. -/
theorem sosDecodeHistoryPalm_spatialShift
    {β : ℝ} (x : SosHistoryJointRecord) (u : HexCoord)
    (M N : PlaneHoneycombMatching)
    (hM : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (hN : ∀ i : Fin 3, HasFiberEnds i (matchingSurface N))
    (hx : hmsosRawMatchingObservation M = fun e => x (Sum.inl e))
    (hy : hmsosRawMatchingObservation N = fun e => sosHistoryJointSpatialShift u x (Sum.inl e))
    (hp : x ∈ sosHistoryRecordPalmEvent)
    (hq : sosHistoryJointSpatialShift u x ∈ sosHistoryRecordPalmEvent)
    (hcoh : x.HasCoherentLists β)
    (hreal : ∀ (A : Finset HexVertex) (F : Finset SosPlanarHistoryCode),
      x (Sum.inr A) = SosPlanarHistoryObservation.ofCodes F →
      ∀ d ∈ F, ∃ h : SosFinitePlanarHistory (sosPalmPlanarReference M hM),
        (d.pattern : Set _) ⊆ (sosPalmPlanarReference M hM).tiling ∧
          (sosPlanarHistoryCode d.pattern h).normalize (sosPalmPlanarReference M hM) = d)
    (hcx : ∀ c, ∃ j, x ∈ sosPalmCubeCell c j)
    (hcy : ∀ c, ∃ j, sosHistoryJointSpatialShift u x ∈ sosPalmCubeCell c j)
    (hg : ∃ p, (sosHistoryPalmMarkedProject x).2 = sosMarkedColumnReadoutOfTriple p) :
    ∃ v, sosDecodeHistoryPalm (sosHistoryJointSpatialShift u x) =
      sosPhysicalTripleShift v (sosDecodeHistoryPalm x) := by
  let y := sosHistoryJointSpatialShift u x
  have hMN : N = translatePlaneMatching (-u) M := by
    apply hmsosRawMatchingObservation_injective
    rw [hmsosRawMatchingObservation_translate, hx, hy]
    rfl
  obtain ⟨v,hw,hψ⟩ := palmReferenceShift M N hM hN (palmOrientation hx hp)
    (palmOrientation hy hq) u hMN
  let φ := sosPalmPlanarReference M hM
  let ψ := sosPalmPlanarReference N hN
  let w : Cube := (v.1,v.2,TiltedIsing.columnHeight φ.spin v)
  change ψ = planarHistory_referenceShift w φ at hψ
  have ht (z : Square) :
      SosFinitePlanarHistory.faceTile (columnReferenceFace ψ.spin z) =
        translatedEdge (-u) (SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin (z+v))) := by
    rw [hψ, palmColumnTile_shift, hw]
  have hwindow (z : Square) :
      (sosCommonLiftColumnWindow ψ z).image (translateHex u) = sosCommonLiftColumnWindow φ (z+v) := by
    simp [sosCommonLiftColumnWindow, ht, translatedEdge, translateHex, Prod.add_def]
  have hheight (z : Square) :
      TiltedIsing.columnHeight ψ.spin z =
        TiltedIsing.columnHeight φ.spin (z+v) - TiltedIsing.columnHeight φ.spin v := by
    rw [hψ]
    exact latticeShiftReference_column w φ z
  have hcodes (A : Finset HexVertex) :
      ∃ F : Finset SosPlanarHistoryCode, x (Sum.inr A) = SosPlanarHistoryObservation.ofCodes F := by
    have hn := (hcoh.1 A).1
    cases h : x (Sum.inr A) with
    | none => exact (hn h).elim
    | some F => exact ⟨F,rfl⟩
  have hd (c : Cube) :
      (sosPalmCubeDecode c y).1 = TiltedIsing.columnHeight ψ.spin (squareOfCube c) ∧
      (sosPalmCubeDecode c y).2 = (sosPalmCubeDecode (c+w) x).2 := by
    obtain ⟨F,hF⟩ := hcodes (sosCommonLiftColumnWindow φ (squareOfCube c+v))
    have hF' : y (Sum.inr (sosCommonLiftColumnWindow ψ (squareOfCube c))) =
        SosPlanarHistoryObservation.ofCodes (F.image (SosPlanarHistoryCode.spatialShift (u.1,u.2,0))) := by
      change Option.map _ (x (Sum.inr ((sosCommonLiftColumnWindow ψ (squareOfCube c)).image
        (translateHex u)))) = _
      rw [hwindow, hF]
      rfl
    obtain ⟨i,hi⟩ := hcx (c+w)
    obtain ⟨j,hj⟩ := hcy c
    have hx' := sosPalmCubeDecode_native x M hM hx (c+w) i hi F hF
    have hy' := sosPalmCubeDecode_native y N hN hy c j hj _ hF'
    have hc := (hcoh.1 (sosCommonLiftColumnWindow φ (squareOfCube c+v))).2
    rw [hF] at hc
    rw [hx', hy']
    refine ⟨rfl,?_⟩
    change sosNormalizedHistoryColumnFlags ψ _ _ c =
      sosNormalizedHistoryColumnFlags φ F
        (SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin (squareOfCube c+v))) (c+w)
    rw [ht, hψ]
    exact shiftedList_flags w u hw φ F hc (hreal _ _ hF) _ c
  have href (z : Square) :
      (sosHistoryPalmMarkedProject x).2.1 z = TiltedIsing.columnHeight φ.spin z := by
    obtain ⟨F,hF⟩ := hcodes (sosCommonLiftColumnWindow φ z)
    obtain ⟨i,hi⟩ := hcx (z.1,z.2,0)
    exact congrArg Prod.fst (sosPalmCubeDecode_native x M hM hx (z.1,z.2,0) i hi F hF)
  have hmark : (sosHistoryPalmMarkedProject y).2 =
      sosMarkedColumnShift v (sosHistoryPalmMarkedProject x).2 := Prod.ext (by
    funext z
    simp only [sosMarkedColumnShift]
    rw [href, href]
    simp only [sosHistoryPalmMarkedProject]
    exact ((hd (z.1,z.2,0)).1).trans (hheight z)) (by
    funext c
    simp only [sosMarkedColumnShift]
    rw [href]
    simp only [sosHistoryPalmMarkedProject]
    exact (hd c).2)
  obtain ⟨p,hp'⟩ := hg
  refine ⟨v,?_⟩
  simp only [sosDecodeHistoryPalm, Function.comp_apply]
  rw [sosDecodeMarkedTriple_eq _ p hp']
  apply sosDecodeMarkedTriple_eq
  rw [hmark, hp', sosMarkedColumnReadoutOfTriple_shift]

end
end TiltedIsing.Impl.Transfer
end
