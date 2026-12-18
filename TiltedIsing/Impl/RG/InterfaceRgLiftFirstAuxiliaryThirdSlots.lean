-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryThirdAssignedMask
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowerSlots
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerColumns
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerSorting
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalReindex
import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprint
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryWallMask

/-! # Directional slots of copied third-stage reference masks -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- Anchored sorting dots identify equal transverse slots on the two cylinders. -/
theorem liftFirst_anchoredSlots_eq_iff {L : AddSubgroup HexCoord}
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (M N : PeriodicHoneycombMatching L)
    (hM : P.ContainedIn M) (hN : P.ContainedIn N)
    (i : Fin 3) {σ τ : Cube → Bool} {h : Square → ℤ} (hg : AxisHeightGraph i σ h)
    (hσ : CylPeriodic (matchingPeriodHom M) σ) (hτ : CylPeriodic (matchingPeriodHom N) τ)
    (hanti : AntitoneIn i τ) (t : Cube) (hcopy : ∀ c, MeetsW (P.liftComponent root) c → τ (c + t) = σ c)
    (F : Set Square) (hf : ∀ f ∈ axisReferenceFootprint i σ F,
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root)
    (x y : OrientedReferenceFace) (hx : x ∈ axisReferenceFootprint i σ F)
    (hy : y ∈ axisReferenceFootprint i σ F) :
    cylLiftFirstFaceIndex (matchingPeriodHom M) i (cylOrientedFace (matchingPeriodHom M) x) =
      cylLiftFirstFaceIndex (matchingPeriodHom M) i (cylOrientedFace (matchingPeriodHom M) y) ↔
    cylLiftFirstFaceIndex (matchingPeriodHom N) i (cylOrientedFace (matchingPeriodHom N) (orientedFaceShift t x)) =
      cylLiftFirstFaceIndex (matchingPeriodHom N) i (cylOrientedFace (matchingPeriodHom N) (orientedFaceShift t y)) := by
  let G := matchingPeriodHom M
  let G' := matchingPeriodHom N
  let z := axisProjection i x.1.1
  let w := axisProjection i y.1.1
  let u := axisProjection i t
  change ((QuotientAddGroup.mk z : CylAxisSquareTorus G i), x.1.2) =
    (QuotientAddGroup.mk w, y.1.2) ↔
    ((QuotientAddGroup.mk (axisProjection i (x.1.1 + t)) : CylAxisSquareTorus G' i), x.1.2) =
    (QuotientAddGroup.mk (axisProjection i (y.1.1 + t)), y.1.2)
  simp only [map_add, Prod.mk.injEq]
  apply and_congr_left'
  rw [QuotientAddGroup.eq_iff_sub_mem, QuotientAddGroup.eq_iff_sub_mem]
  change (∃ d : L, axisProjection i (G d) = z - w) ↔
    (∃ d : L, axisProjection i (G' d) = z + u - (w + u))
  rw [show z + u - (w + u) = z - w by abel]
  have hdz := hf _ (axisColumnDot_mem i σ h hg F z hx.2.1)
  have hdw := hf _ (axisColumnDot_mem i σ h hg F w hy.2.1)
  apply exists_congr
  intro d
  constructor
  · intro hd
    have hstep : w + axisProjection i (G d) = z := by rw [hd]; abel
    have hs := (lowerCollar_period M M P hP hM hM root i (t := 0) hg hσ hdz hdw
      (by simp) (by simp) d hstep).1
    rw [← periodMapStabilizer P hP M N hM hN root ⟨d, hs⟩]
    exact hd
  · intro hd
    have hstep : w + axisProjection i (G' d) = z := by rw [hd]; abel
    have he := (lowerCollar_period M N P hP hM hN root i hg hτ hdz hdw
      (anchoredColumn_eq i z hg hanti hcopy hdz) (anchoredColumn_eq i w hg hanti hcopy hdw) d hstep).2
    rwa [he]

/-- A translated mask with the same slot equality relation has identical plane slices. -/
theorem liftFirst_slotSlices_of_shift {L : Type} [AddCommGroup L] (G G' : L →+ Cube)
    (i : Fin 3) (F F' : Set OrientedReferenceFace) (t : Cube) (ht : diagProj t = 0)
    (hm' : F' = orientedFaceShift t '' F)
    (hindex : ∀ x ∈ F, ∀ y ∈ F,
      cylLiftFirstFaceIndex G i (cylOrientedFace G x) =
        cylLiftFirstFaceIndex G i (cylOrientedFace G y) ↔
      cylLiftFirstFaceIndex G' i (cylOrientedFace G' (orientedFaceShift t x)) =
        cylLiftFirstFaceIndex G' i (cylOrientedFace G' (orientedFaceShift t y))) :
    AuxiliaryLiftFirstSlotSlices G G' i F F' := by
  unfold AuxiliaryLiftFirstSlotSlices
  intro j j' tile
  let T : ↥F ≃ ↥F' := (orientedFaceShift t).subtypeEquiv
    (fun f => by rw [hm', Set.mem_image_equiv, Equiv.symm_apply_apply])
  have index (x y : ↥F) : j x = j y ↔ j' (T x) = j' (T y) :=
    hindex x.val x.property y.val y.property
  have htile (x : ↥F) : tile (T x).val = tile x.val := by
    change plaquetteEdge (x.val.1.1 + t) x.val.1.2 = _
    rw [plaquetteEdge_translate, ht]
    rcases x.val with ⟨⟨c, i⟩, b⟩
    change translatedEdge 0 (plaquetteEdge c i) = plaquetteEdge c i
    simp [translatedEdge, translateHex]
  obtain ⟨E, hE⟩ := exists_rangeEquiv j (fun x => j' (T x)) index
  have hrange : Set.range (fun x => j' (T x)) = Set.range j' := by
    ext k
    exact ⟨fun ⟨x, hx⟩ => ⟨T x, hx⟩, fun ⟨y, hy⟩ => ⟨T.symm y, by simpa using hy⟩⟩
  let E' := E.trans (Set.equivOfEq hrange)
  refine ⟨E', ?_⟩
  rintro ⟨_, x, rfl⟩
  have hindex : (E' ⟨j x, ⟨x, rfl⟩⟩).val = j' (T x) :=
    congrArg Subtype.val (hE x)
  ext z
  constructor
  · rintro ⟨y, hy, hz⟩
    exact ⟨T y, ((index y x).mp hy).trans hindex.symm, (htile y).trans hz⟩
  · rintro ⟨y, hy, hz⟩
    obtain ⟨y, rfl⟩ := T.surjective y
    exact ⟨y, (index y x).mpr (hy.trans hindex), (htile y).symm.trans hz⟩

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

/-- The actual third-stage owners have the same directional slot slices
on the shared lift, using the assignment on the matching reference
(§3.3.3 [`sec:interface-components`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_historyCopy_thirdSlotSlices
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (hM : P.ContainedIn S.planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : HoneycombTorusMatching L)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (h₃M : AuxiliarySectorVerticalActive S)
    (h₃N : AuxiliarySectorVerticalActive
      (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (height : ℤ) :
    let S' := interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N
    let G' := auxiliaryPeriodMap S'
    let a := height - matchingHeight S.planeMatching root.val.1
    let b := height - matchingHeight S'.planeMatching root.val.1
    let A : Cube := (a, a, a)
    let B : Cube := (b, b, b)
    let W := P.liftComponent root
    ∃ Y : AuxiliaryInterfaceHistory S',
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.interface Y.history.interface ∧
      ∃ e : ↥X.history.verticalDefects ≃ ↥Y.history.verticalDefects,
        ∀ d, ∃ (r : Square) (_ : r ∈ cylAxisSupportLift G 2 d.val.support),
          let t := A - B
          let F := cylLiftFirstComponentFaces G 2 (auxiliaryReference S) d.val.support r
          let F' := cylLiftFirstComponentFaces G' 2 (auxiliaryReference S')
            (e d).val.support (r + axisPlanePoint 2 t)
          r + axisPlanePoint 2 t ∈ cylAxisSupportLift G' 2 (e d).val.support ∧
            AuxiliaryLiftFirstSlotSlices G G' 2 F F'  := by
  intro S' G' a b A B W
  obtain ⟨Y, _, hI, e, hmask⟩ :=
    auxiliaryLiftFirst_historyCopy_thirdOwnerMasks X P hP root hM hW N hN h₃M h₃N height
  let φ := auxiliaryReference S
  let ψ := auxiliaryReference S'
  let h := fun z => charge (axisDefectSupport.axisFiber 2 φ z)
  have hg : AxisHeightGraph 2 φ h := axisHeightGraph_of_antitone 2 φ
    (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) 2)
    (hasFiberEndsTwo_iff.mpr (auxiliaryReference_hasVerticalEnds S h₃M))
  have hψ := antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S') 2
  have hA : diagProj A = 0 := by simp [A, a, diagProj]
  have refCopy (c : Cube) (hc : MeetsW W c) : ψ (c + (A - B)) = φ c := by
    have hca : MeetsW W (c + A) := by
      obtain ⟨j, hj⟩ := hc
      exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
    have hh := auxiliaryRootedReference_spin_eq_of_meets S.planeMatching S'.planeMatching
      P hM hN root height (c + A) hca
    change φ (c + A - A) = ψ (c + A - B) at hh
    rw [add_sub_cancel_right, add_sub_assoc] at hh
    exact hh.symm
  refine ⟨Y, hI, e, ?_⟩
  intro d
  obtain ⟨r, hr, hd⟩ := auxiliaryLiftFirst_thirdOwner_haveRoot_on_lift X P hP root hW d
  have hf := auxiliaryLiftFirst_thirdAssignedMask_anchored X P root hW h₃M d r hr hd.1
  obtain ⟨hK, _⟩ := hmask d r hr hd 0
  let t := A - B
  let z := r + axisPlanePoint 2 t
  let K := cylLiftedSupportComponent G 2 d.val.support r
  have hk : cylLiftedSupportComponent G' 2 (e d).val.support z =
      {x | x - axisPlanePoint 2 t ∈ K} := by
    change cylLiftedSupportComponent G' 2 (e d).val.support
      (r + axisPlanePoint 2 (t + G' 0)) = _ at hK
    rw [map_zero, add_zero] at hK
    simpa only [auxiliaryLiftFirstThirdSupportPiece, map_zero, add_zero] using hK
  have hz : z ∈ cylAxisSupportLift G' 2 (e d).val.support := by
    have hzK : z ∈ cylLiftedSupportComponent G' 2 (e d).val.support z := by
      rw [hk]
      change r + axisPlanePoint 2 t - axisPlanePoint 2 t ∈ K
      rw [add_sub_cancel_right]
      exact ⟨hr, .refl⟩
    exact hzK.1
  refine ⟨r, hr, hz, ?_⟩
  let F := cylLiftFirstComponentFaces G 2 φ d.val.support r
  let F' := cylLiftFirstComponentFaces G' 2 ψ (e d).val.support z
  have hm' : F' = orientedFaceShift t '' F := by
    change axisReferenceFootprint 2 ψ
      (nbhd2 (cylLiftedSupportComponent G' 2 (e d).val.support z)) = _
    rw [hk, nbhd2_translate]
    exact (liftFirstShiftedMask_eq_of_anchoredColumnDots 2 φ ψ h hg hψ t (nbhd2 K) refCopy hf).symm
  have ht : diagProj t = 0 := by simp [t, A, B, a, b, diagProj, Prod.sub_def]
  refine liftFirst_slotSlices_of_shift G G' 2 F F' t ht hm' ?_
  intro x hx y hy
  exact liftFirst_anchoredSlots_eq_iff P hP root S.planeMatching S'.planeMatching hM hN 2 hg
    (auxiliaryReference_periodic S) (auxiliaryReference_periodic S') hψ t refCopy (nbhd2 K) hf x y hx hy

end TiltedIsing.Impl.RG
