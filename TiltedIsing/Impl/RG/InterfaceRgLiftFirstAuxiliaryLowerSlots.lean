-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRootedOwners
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryRowIndices
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerColumns
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerSorting
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalReindex
import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprint
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRetainedOwnerMasks
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliarySpinCopy
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage

/-! # Directional row slots of the copied lift-first lower owners -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

private theorem liftFirstAnchoredSlots_eq_iff {L : AddSubgroup HexCoord}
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

/-- The occupied directional slots of two masks correspond with equal
sets of projected lozenges in each slot. -/
def AuxiliaryLiftFirstSlotSlices {L : Type} [AddCommGroup L] (G G' : L →+ Cube)
    (i : Fin 3) (F F' : Set OrientedReferenceFace) : Prop :=
  let j (f : ↥F) := cylLiftFirstFaceIndex G i (cylOrientedFace G f.val)
  let j' (f : ↥F') := cylLiftFirstFaceIndex G' i (cylOrientedFace G' f.val)
  let tile (f : OrientedReferenceFace) := plaquetteEdge f.1.1 f.1.2
  ∃ E : Set.range j ≃ Set.range j', ∀ k : Set.range j,
    {z | ∃ f : ↥F, j f = k.val ∧ tile f.val = z} =
      {z | ∃ f : ↥F', j' f = (E k).val ∧ tile f.val = z}

private theorem slotSlices_of_shift {L : Type} [AddCommGroup L] (G G' : L →+ Cube)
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

/-- A copied outer owner has the same directional row slices of plane
lozenges, including on a winding collar. The copy identifies occupied
slots through the common lift and keeps their complete projected slices. -/
theorem auxiliaryLiftFirst_historyCopy_outerSlotSlices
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
    let t := A - B
    ∃ (Y : AuxiliaryInterfaceHistory S') (e : ↥X.history.lower.outerDefects ≃ ↥Y.history.lower.outerDefects),
      ∀ d, ∃ (r : Square) (_ : r ∈ cylAxisSupportLift G 0 d.val.support),
        let F := cylLiftFirstComponentFaces G 0 (auxiliaryReference S) d.val.support r
        let F' := cylLiftFirstComponentFaces G' 0 (auxiliaryReference S')
          (e d).val.support (r + axisPlanePoint 0 t)
        AuxiliaryLiftFirstSlotSlices G G' 0 F F' := by
  intro S' G' a b A B t
  let W := P.liftComponent root
  let φ := auxiliaryReference S
  let ψ := auxiliaryReference S'
  obtain ⟨Y, _, _, _, ⟨e, he⟩, _⟩ :=
    auxiliaryLiftFirst_historyCopy_lowerOwnerMasks X P hP root hM hW N hN h₃M h₃N height
  have hA : diagProj A = 0 := by simp [A, a, diagProj]
  have ht : diagProj t = 0 := by simp [t, A, B, a, b, diagProj, Prod.sub_def]
  have refCopy (c : Cube) (hc : MeetsW W c) : ψ (c + t) = φ c := by
    have hca : MeetsW W (c + A) := by
      obtain ⟨j, hj⟩ := hc
      exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
    have hh := auxiliaryRootedReference_spin_eq_of_meets S.planeMatching S'.planeMatching
      P hM hN root height (c + A) hca
    change φ (c + A - A) = ψ (c + A - B) at hh
    rw [add_sub_cancel_right, add_sub_assoc] at hh
    exact hh.symm
  have hψ := (auxiliaryReference_isMonotone S').1
  have ha := (auxiliaryLiftFirst_lowerOwners_haveRoot_on_lift X P hP root hW h₃M).1
  refine ⟨Y, e, fun d => ?_⟩
  obtain ⟨r, hr, hf, hc⟩ := ha d
  refine ⟨r, hr, ?_⟩
  intro F F'
  obtain ⟨_, hm⟩ := he d r hr hf hc 0
  change cylLiftFirstComponentFaces G' 0 ψ (e d).val.support
    (r + axisPlanePoint 0 (t + G' 0)) = orientedFaceShift (t + G' 0) '' F at hm
  rw [map_zero, add_zero] at hm
  have hm' : F' = orientedFaceShift t '' F := hm
  have hactive : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0 :=
    fun h => (Finset.ne_empty_of_mem d.property) ((auxiliaryHistory_inactiveDefects X).1 h)
  let h := fun z => charge (axisDefectSupport.axisFiber 0 φ z)
  have hg : AxisHeightGraph 0 φ h := axisHeightGraph_of_antitone 0 φ (auxiliaryReference_isMonotone S).1
    (auxiliaryReference_hasFiberEnds S 0 hactive)
  apply slotSlices_of_shift G G' 0 F F' t ht hm'
  intro x hx y hy
  exact liftFirstAnchoredSlots_eq_iff P hP root S.planeMatching S'.planeMatching hM hN
    0 hg (auxiliaryReference_periodic S) (auxiliaryReference_periodic S') hψ t
    refCopy _ hf x y hx hy

/-- A copied inner owner has the same row slices on the actual physical
intermediate graph. Slice agreement is computed before filtering common
faces of the original reference, so a fold does not identify physical walls. -/
theorem auxiliaryLiftFirst_historyCopy_innerSlotSlices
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
    let t := A - B
    ∃ (Y : AuxiliaryInterfaceHistory S') (e : ↥X.history.lower.innerDefects ≃ ↥Y.history.lower.innerDefects),
      ∀ d, ∃ (r : Square) (_ : r ∈ cylAxisSupportLift G 1 d.val.support),
        let F := cylLiftFirstComponentFaces G 1 X.history.lower.intermediate d.val.support r
        let F' := cylLiftFirstComponentFaces G' 1 Y.history.lower.intermediate
          (e d).val.support (r + axisPlanePoint 1 t)
        AuxiliaryLiftFirstSlotSlices G G' 1 F F' ∧
          AuxiliaryLiftFirstSlotSlices G G' 1 (F ∩ orientedReferenceFaces (auxiliaryReference S))
            (F' ∩ orientedReferenceFaces (auxiliaryReference S')) := by
  intro S' G' a b A B t
  let W := P.liftComponent root
  let φ := auxiliaryReference S
  let ψ := auxiliaryReference S'
  let H := X.history.lower.intermediate
  obtain ⟨Y, hY, _, _, _, ⟨e, he⟩⟩ :=
    auxiliaryLiftFirst_historyCopy_lowerOwnerMasks X P hP root hM hW N hN h₃M h₃N height
  let H' := Y.history.lower.intermediate
  obtain ⟨T', _, _, _, _, _, _, _, _, hcopy, hT, _⟩ :=
    auxiliaryLiftFirst_stagesCopy X P hP root hM hW S'.planeMatching hN height
  have heq : T' = H' :=
    auxiliaryStageCopy_eq_of_support S'.planeMatching W A B φ H T' H' hT hY
  rw [heq] at hcopy
  have hA : diagProj A = 0 := by simp [A, a, diagProj]
  have ht : diagProj t = 0 := by simp [t, A, B, a, b, diagProj, Prod.sub_def]
  have copy (c : Cube) (hc : MeetsW W c) : H' (c + t) = H c := by
    have hca : MeetsW W (c + A) := by
      obtain ⟨j, hj⟩ := hc
      exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
    have hh := (hcopy (c + A) hca).1
    change H' (c + A - B) = H (c + A - A) at hh
    rwa [add_sub_cancel_right, add_sub_assoc] at hh
  have refCopy (c : Cube) (hc : MeetsW W c) : ψ (c + t) = φ c := by
    have hca : MeetsW W (c + A) := by
      obtain ⟨j, hj⟩ := hc
      exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
    have hh := auxiliaryRootedReference_spin_eq_of_meets S.planeMatching S'.planeMatching
      P hM hN root height (c + A) hca
    change φ (c + A - A) = ψ (c + A - B) at hh
    rw [add_sub_cancel_right, add_sub_assoc] at hh
    exact hh.symm
  have hanti := antitoneIn1_of_hmsosSurface Y.history.lower.intermediateHmsos
  have ha := (auxiliaryLiftFirst_lowerOwners_haveRoot_on_lift X P hP root hW h₃M).2
  refine ⟨Y, e, fun d => ?_⟩
  obtain ⟨r, hr, hf, hc⟩ := ha d
  refine ⟨r, hr, ?_⟩
  intro F F'
  obtain ⟨_, hm⟩ := he d r hr hf hc 0
  change cylLiftFirstComponentFaces G' 1 H' (e d).val.support
    (r + axisPlanePoint 1 (t + G' 0)) = orientedFaceShift (t + G' 0) '' F at hm
  rw [map_zero, add_zero] at hm
  have hm' : F' = orientedFaceShift t '' F := hm
  have hactive : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0 :=
    fun h => (Finset.ne_empty_of_mem d.property) ((auxiliaryHistory_inactiveDefects X).2 h)
  let h := fun z => charge (axisDefectSupport.axisFiber 1 H z)
  have hg : AxisHeightGraph 1 H h := axisHeightGraph_of_antitone 1 H
    (antitoneIn1_of_hmsosSurface X.history.lower.intermediateHmsos) (X.innerStep.2 hactive).2.1
  have hindex (x : OrientedReferenceFace) (hx : x ∈ F) (y : OrientedReferenceFace) (hy : y ∈ F) :
      cylLiftFirstFaceIndex G 1 (cylOrientedFace G x) =
        cylLiftFirstFaceIndex G 1 (cylOrientedFace G y) ↔
      cylLiftFirstFaceIndex G' 1 (cylOrientedFace G' (orientedFaceShift t x)) =
        cylLiftFirstFaceIndex G' 1 (cylOrientedFace G' (orientedFaceShift t y)) :=
    liftFirstAnchoredSlots_eq_iff P hP root S.planeMatching S'.planeMatching hM hN
      1 hg X.history.lower.intermediatePeriodic.1 Y.history.lower.intermediatePeriodic.1 hanti t
      copy _ hf x y hx hy
  refine ⟨slotSlices_of_shift G G' 1 F F' t ht hm' hindex, ?_⟩
  have hret : F' ∩ orientedReferenceFaces ψ =
      orientedFaceShift t '' (F ∩ orientedReferenceFaces φ) := by
    rw [hm']
    ext q
    constructor
    · rintro ⟨⟨f, hfF, rfl⟩, hψ⟩
      exact ⟨f, ⟨hfF, (liftFirst_orientedFace_mem_iff_of_copy φ ψ t refCopy f (hf f hfF)).mpr hψ⟩, rfl⟩
    · rintro ⟨f, ⟨hfF, hφ⟩, rfl⟩
      exact ⟨⟨f, hfF, rfl⟩, (liftFirst_orientedFace_mem_iff_of_copy φ ψ t refCopy f (hf f hfF)).mp hφ⟩
  exact slotSlices_of_shift G G' 1 _ _ t ht hret (fun x hx y hy => hindex x hx.1 y hy.1)

end TiltedIsing.Impl.RG
