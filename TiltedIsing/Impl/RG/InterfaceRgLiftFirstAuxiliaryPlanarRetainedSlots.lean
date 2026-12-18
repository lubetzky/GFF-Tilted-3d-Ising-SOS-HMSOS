-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarReverseWindow
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarMasks
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryRowIndices
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRetainedOwnerMasks
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliarySlotReadout

/-! # Physical planar slots for the retained lift-first masks -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector}
local notation "Λ" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S
local notation "ρ" => auxiliaryReference S

/-- A planar slot distinguishes the starting transverse square and the
face normal. Its fiber is the actual dot or wall slice of a retained mask. -/
def auxiliaryLiftFirstPlanarFaceIndex (i : Fin 3) (f : OrientedReferenceFace) : Square × Fin 3 :=
  (axisProjection i f.1.1, f.1.2)

private theorem retainedSlot_of_collar (i : Fin 3) {E K : Set Square} (hK : K ⊆ E)
    (hinj : Set.InjOn (QuotientAddGroup.mk : Square → CylAxisSquareTorus G i) (nbhd2 E))
    (ψ : Cube → Bool) (D : Set OrientedReferenceFace)
    (hD : D ⊆ axisReferenceFootprint i ψ (nbhd2 K)) :
    ∀ f ∈ D, ∀ g ∈ D,
      (cylLiftFirstFaceIndex G i (cylOrientedFace G f) = cylLiftFirstFaceIndex G i (cylOrientedFace G g) ↔
        auxiliaryLiftFirstPlanarFaceIndex i f = auxiliaryLiftFirstPlanarFaceIndex i g) := by
  intro f hf g hg
  let q : Square → CylAxisSquareTorus G i := QuotientAddGroup.mk
  let slot (f : OrientedReferenceFace) := auxiliaryLiftFirstPlanarFaceIndex i f
  change (q (slot f).1, (slot f).2) = (q (slot g).1, (slot g).2) ↔ slot f = slot g
  constructor
  · intro he
    have hn := congrArg (fun a : CylAxisSquareTorus G i × Fin 3 => a.2) he
    exact Prod.ext (hinj (nbhd2_mono_of_subset hK (hD hf).2.1)
      (nbhd2_mono_of_subset hK (hD hg).2.1) (congrArg Prod.fst he)) hn
  · exact congrArg (fun j : Square × Fin 3 => (q j.1, j.2))

private theorem retainedSlice (i : Fin 3) (D : Set OrientedReferenceFace)
    (hD : ∀ f ∈ D, ∀ g ∈ D,
      (cylLiftFirstFaceIndex G i (cylOrientedFace G f) = cylLiftFirstFaceIndex G i (cylOrientedFace G g) ↔
        auxiliaryLiftFirstPlanarFaceIndex i f = auxiliaryLiftFirstPlanarFaceIndex i g))
    (f : OrientedReferenceFace) (hf : f ∈ D) :
    {q ∈ cylOrientedFace G '' D | cylLiftFirstFaceIndex G i q =
      cylLiftFirstFaceIndex G i (cylOrientedFace G f)} =
        cylOrientedFace G '' {g ∈ D | auxiliaryLiftFirstPlanarFaceIndex i g = auxiliaryLiftFirstPlanarFaceIndex i f} := by
  ext q
  constructor
  · rintro ⟨⟨g, hg, rfl⟩, he⟩
    exact ⟨g, ⟨hg, (hD g hg f hf).mp he⟩, rfl⟩
  · rintro ⟨g, ⟨hg, he⟩, rfl⟩
    exact ⟨⟨g, hg, rfl⟩, (hD g hg f hf).mpr he⟩

private theorem planarCommonFace_iff {W : Set HexVertex} {φ τ : Cube → Bool}
    (hφ : ∀ c, MeetsW W c → φ c = τ c) (f : OrientedReferenceFace)
    (h : ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) :
    f ∈ orientedReferenceFaces φ ↔ f ∈ orientedReferenceFaces τ := by
  obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty f.1
  obtain ⟨j, hj⟩ := face_mem_hexTri f.1.1 f.1.2 v hv
  obtain ⟨k, hk⟩ := face_mem_hexTri_succ f.1.1 f.1.2 v hv
  exact orientedReferenceFaces_mem_congr φ τ f
    (hφ _ ⟨j, hj ▸ h v hv⟩) (hφ _ ⟨k, hk ▸ h v hv⟩)

-- Statement (Definition 3.14 [`def:history-footprint`]; the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- Every retained inner slice is the quotient of the actual common planar
-- wall or dot slice. The two indices agree exactly on the embedded collar.
theorem auxiliaryLiftFirst_periodizedHistory_innerRetainedSlices
    (P : TorusPartialMatching Λ) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (hM : P.ContainedIn S.planeMatching) (root : P.liftSupport)
    (ht : P.componentStabilizer root = ⊥)
    {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = ρ c)
    (hW : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆
      P.liftComponent root)
    (X : AuxiliaryInterfaceHistory S)
    (hT : X.history.lower.intermediate = auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.intermediate)
    (hF : X.history.lower.finalSurface = auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.finalState)
    (hI : X.history.interface = auxiliaryLiftFirstPeriodizeStage G ρ φ.spin
      ⟨H.interface.val, H.interface_relative_finite⟩)
    (a : ↥X.history.lower.innerDefects) :
    let E := axisDefectSupport 1 H.lower.finalState.val H.lower.intermediate.val
    let V := (cylOrientedFace G '' cylLiftFirstHistoryInnerFootprint X.history.lower a) ∩
      (cylOrientedFace G '' orientedReferenceFaces ρ)
    ∃ r ∈ E,
      let D := liftFirstComponentFaces 1 H.lower.intermediate.val E r ∩ orientedReferenceFaces φ.spin
      V = cylOrientedFace G '' D ∧
        ∀ f ∈ D, {q ∈ V | cylLiftFirstFaceIndex G 1 q = cylLiftFirstFaceIndex G 1 (cylOrientedFace G f)} =
          cylOrientedFace G '' {g ∈ D |
            auxiliaryLiftFirstPlanarFaceIndex 1 g = auxiliaryLiftFirstPlanarFaceIndex 1 f} := by
  intro E V
  obtain ⟨_, R, _⟩ := auxiliaryLiftFirst_planarHistory_periodized_ownerMasks P hP hM root ht H hφ hW X hT hF hI
  obtain ⟨r, hr, _, _, _, hR⟩ := R a
  obtain ⟨_, hraw, _⟩ := auxiliaryLiftFirst_planarHistory_rawMasks_in_expanded H hW
  have hinj := (auxiliaryLiftFirst_planarHistory_periodized_supports P hP hM root ht H hφ hW).2.1.1
  let F := liftFirstComponentFaces 1 H.lower.intermediate.val E r
  let D := F ∩ orientedReferenceFaces φ.spin
  have he : V = cylOrientedFace G '' D := by
    change (cylOrientedFace G '' cylLiftFirstFaces G 1 X.history.lower.intermediate a.val.support) ∩
      (cylOrientedFace G '' orientedReferenceFaces ρ) = _
    rw [hR, liftFirst_cylFace_image_inter_reference (auxiliaryReference_periodic S)]
    congr 1
    ext f
    exact and_congr_right (fun hf => (planarCommonFace_iff hφ f (hraw r hr f hf)).symm)
  refine ⟨r, hr, he, ?_⟩
  intro f hf
  change {q ∈ V | cylLiftFirstFaceIndex G 1 q = cylLiftFirstFaceIndex G 1 (cylOrientedFace G f)} = _
  rw [he]
  exact retainedSlice 1 D
    (retainedSlot_of_collar 1 (K := liftFirstSupportComponent E r) (fun _ h => h.1)
      hinj H.lower.intermediate.val D Set.inter_subset_left) f hf

/-- The retained orbit mask and every indexed fiber are read on one planar collar. -/
def AuxiliaryLiftFirstPlanarSlotReadout (i : Fin 3)
    (D : Set OrientedReferenceFace) (V : Set (CylOrientedFace G)) : Prop :=
  V = cylOrientedFace G '' D ∧
    ∀ f ∈ D, {q ∈ V | cylLiftFirstFaceIndex G i q =
      cylLiftFirstFaceIndex G i (cylOrientedFace G f)} =
        cylOrientedFace G '' {g ∈ D |
          auxiliaryLiftFirstPlanarFaceIndex i g = auxiliaryLiftFirstPlanarFaceIndex i f}

private theorem planarSlotReadout_of_mask (i : Fin 3) {E : Set Square} (r : Square)
    (ψ : Cube → Bool) {V : Set (CylOrientedFace G)}
    (hinj : Set.InjOn (QuotientAddGroup.mk : Square → CylAxisSquareTorus G i) (nbhd2 E))
    (he : V = cylOrientedFace G '' liftFirstComponentFaces i ψ E r) :
    AuxiliaryLiftFirstPlanarSlotReadout i (liftFirstComponentFaces i ψ E r) V := by
  refine ⟨he, fun f hf => ?_⟩
  rw [he]
  exact retainedSlice i _ (retainedSlot_of_collar i
    (K := liftFirstSupportComponent E r) (fun _ h => h.1) hinj ψ _ Set.Subset.rfl) f hf

private theorem image_inter_reference_eq_of_subset {D : Set OrientedReferenceFace}
    (hD : D ⊆ orientedReferenceFaces ρ) :
    (cylOrientedFace G '' D) ∩ (cylOrientedFace G '' orientedReferenceFaces ρ) =
      cylOrientedFace G '' D :=
  Set.inter_eq_left.mpr (Set.image_mono hD)

private theorem liftFirstReferenceFaces_subset (i : Fin 3) (D : Set (CylAxisSquareTorus G i)) :
    cylLiftFirstFaces G i ρ D ⊆ orientedReferenceFaces ρ := by
  intro q hq
  obtain ⟨a, ha, hf⟩ := Set.mem_iUnion₂.mp hq
  exact hf.1

-- Statement (§3.2 [`sec:sos`]; §3.3.3 [`sec:interface-components`]; the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]).
-- The outer and assigned third-stage slots on the original matching are
-- exactly the quotients of the corresponding complete planar collar slices.
theorem auxiliaryLiftFirst_periodizedHistory_outerThirdRetainedSlices
    (P : TorusPartialMatching Λ) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (hM : P.ContainedIn S.planeMatching) (root : P.liftSupport)
    (ht : P.componentStabilizer root = ⊥)
    {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = ρ c)
    (hW : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆
      P.liftComponent root)
    (X : AuxiliaryInterfaceHistory S)
    (hT : X.history.lower.intermediate = auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.intermediate)
    (hF : X.history.lower.finalSurface = auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.finalState)
    (hI : X.history.interface = auxiliaryLiftFirstPeriodizeStage G ρ φ.spin
      ⟨H.interface.val, H.interface_relative_finite⟩) :
    (∀ d : ↥X.history.lower.outerDefects,
      let E := axisDefectSupport 0 H.lower.intermediate.val φ.spin
      ∃ r ∈ E, AuxiliaryLiftFirstPlanarSlotReadout 0 (liftFirstComponentFaces 0 φ.spin E r)
        (auxiliaryLiftFirstRetainedOwnerFaces X (.inl (.inl d)))) ∧
    (∀ d : ↥X.history.verticalDefects,
      let E := axisDefectSupport 2 H.interface.val H.lower.finalState.val
      ∃ r ∈ E, AuxiliaryLiftFirstPlanarSlotReadout 2 (liftFirstComponentFaces 2 φ.spin E r)
        (auxiliaryLiftFirstRetainedOwnerFaces X (.inr d))) := by
  obtain ⟨O, _, V⟩ := auxiliaryLiftFirst_planarHistory_periodized_ownerMasks P hP hM root ht H hφ hW X hT hF hI
  have hs := auxiliaryLiftFirst_planarHistory_periodized_supports P hP hM root ht H hφ hW
  obtain ⟨⟨ho, _⟩, _, ⟨hv, _⟩⟩ := hs
  obtain ⟨_, _, raw⟩ := auxiliaryLiftFirst_planarHistory_rawMasks_in_expanded H hW
  constructor
  · intro d E
    obtain ⟨r, hr, _, _, _, hm⟩ := O d
    refine ⟨r, hr, planarSlotReadout_of_mask (S := S) 0 r φ.spin ho ?_⟩
    change (cylOrientedFace G '' cylLiftFirstFaces G 0 ρ d.val.support) ∩
      (cylOrientedFace G '' orientedReferenceFaces ρ) = _
    exact (image_inter_reference_eq_of_subset (liftFirstReferenceFaces_subset (S := S) 0 d.val.support)).trans hm
  · intro d E
    obtain ⟨r, hr, hd, hk, _, _⟩ := V d
    refine ⟨r, hr, planarSlotReadout_of_mask (S := S) 2 r φ.spin hv ?_⟩
    change (cylOrientedFace G '' cylLiftFirstFaces G 2 ρ d.val.support) ∩
      (cylOrientedFace G '' orientedReferenceFaces ρ) = _
    rw [image_inter_reference_eq_of_subset (liftFirstReferenceFaces_subset (S := S) 2 d.val.support),
      cylLiftFirstFaces_image_eq G 2 ρ (auxiliaryReference_periodic S) d.val.connected hd]
    change cylOrientedFace G '' axisReferenceFootprint 2 ρ
      (nbhd2 (cylLiftedSupportComponent G 2 d.val.support r)) = _
    rw [hk]
    apply congrArg (fun D : Set OrientedReferenceFace => cylOrientedFace G '' D)
    exact auxiliaryLiftFirst_planarCollarMask_eq_of_agreement 2 (φ.ends 2)
      (antitoneIn_of_isMonotoneSurface (isMonotoneSurface_of_monotone3 φ.monotone) 2)
      (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) 2) _
      (fun c hc => (hφ c hc).symm) (raw r hr)

end
end TiltedIsing.Impl.RG
