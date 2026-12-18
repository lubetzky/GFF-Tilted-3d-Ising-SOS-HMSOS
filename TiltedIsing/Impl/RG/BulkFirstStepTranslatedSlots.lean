-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepPairedTranslation
import Mathlib.Tactic

/-! # Physical occurrence transport under translation

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The occurrence map is constructed by matching physical
vertices in the translated supports, independently of canonical patch
choices and their local enumerations.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

/-- The displacement in the reflected Fourier coordinates of the
actual original covariance and slow convolution. -/
def firstBulkFourierShift (z : HexCoord) : HexCoord := selectedPatchFourierCoord (-z)

theorem firstBulkPatchVertex_translate (z : HexCoord) (x : HexVertex) :
    firstTreePatchVertexEquiv (translateHex z x) =
      translateHex (firstBulkFourierShift z) (firstTreePatchVertexEquiv x) := by
  ext <;> simp [firstTreePatchVertexEquiv,translateHex,firstBulkFourierShift,
    selectedPatchFourierCoord] <;> ring

/-- Translation acts on the whole physical support of the input. -/
theorem firstBulkPlanarSupport_translate (P P' : RGPlanarPattern) (z : HexCoord)
    (h : P'.1.1 = rgTranslatePlanarEdge z '' P.1.1) :
    rgPlanarPatternSupportFinset P' =
      (rgPlanarPatternSupportFinset P).image (translateHex z) := by
  unfold rgPlanarPatternSupportFinset
  rw [firstBulkPlanarEdges_translate P P' z h,Finset.image_biUnion,Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro e _
  simp only [rgTranslatePlanarEdge,Finset.image_insert,Finset.image_singleton]

/-- The canonical original support translates even though the selected
patch and its row/column enumeration may change. -/
theorem firstBulkCanonicalSupport_translate
    (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching)
    (P P' : RGPlanarPattern) (b b' : Bool) (z : HexCoord)
    (h : P'.1.1 = rgTranslatePlanarEdge z '' P.1.1) :
    firstTreePatchSupport (firstTreeCanonicalInputData L' T' (P',b')).2.2 =
      (firstTreePatchSupport (firstTreeCanonicalInputData L T (P,b)).2.2).image
        (translateHex (firstBulkFourierShift z)) := by
  rw [firstTreeCanonicalInputData_support,firstTreeCanonicalInputData_support,
    firstBulkPlanarSupport_translate P P' z h]
  simp only [Finset.image_image,Function.comp_def,firstBulkPatchVertex_translate]

/-- Actual original slots matched by translated physical positions. -/
noncomputable def firstBulkTranslatedSlotMap {n t n' t' : ℕ}
    (S : SelectedPatchSupport n t) (S' : SelectedPatchSupport n' t') (z : HexCoord)
    (h : firstTreePatchSupport S' = (firstTreePatchSupport S).image (translateHex z))
    (x : Fin n × Bool) : Fin n' × Bool :=
  (firstTreeOriginalSlotEquiv S').symm
    ⟨translateHex z (firstTreeOriginalSlotPosition S x),by
      rw [h]
      exact Finset.mem_image.mpr ⟨_,firstTreeOriginalSlotPosition_mem S x,rfl⟩⟩

theorem firstBulkTranslatedSlotMap_position {n t n' t' : ℕ}
    (S : SelectedPatchSupport n t) (S' : SelectedPatchSupport n' t') (z : HexCoord)
    (h : firstTreePatchSupport S' = (firstTreePatchSupport S).image (translateHex z))
    (x : Fin n × Bool) :
    firstTreeOriginalSlotPosition S' (firstBulkTranslatedSlotMap S S' z h x) =
      translateHex z (firstTreeOriginalSlotPosition S x) :=
  congrArg Subtype.val ((firstTreeOriginalSlotEquiv S').apply_symm_apply _)

theorem firstBulkTranslatedSlotMap_color {n t n' t' : ℕ}
    (S : SelectedPatchSupport n t) (S' : SelectedPatchSupport n' t') (z : HexCoord)
    (h : firstTreePatchSupport S' = (firstTreePatchSupport S).image (translateHex z))
    (x : Fin n × Bool) :
    (firstBulkTranslatedSlotMap S S' z h x).2 = x.2 := by
  have he := congrArg Prod.snd (firstBulkTranslatedSlotMap_position S S' z h x)
  cases hx : x.2 <;>
    cases hy : (firstBulkTranslatedSlotMap S S' z h x).2 <;>
    simp_all [firstTreeOriginalSlotPosition,translateHex]

theorem firstBulkTranslatedSlotMap_endpoints {n t n' t' : ℕ}
    (S : SelectedPatchSupport n t) (S' : SelectedPatchSupport n' t') (z : HexCoord)
    (h : firstTreePatchSupport S' = (firstTreePatchSupport S).image (translateHex z)) :
    (∀ i, selectedPatchFourierCoord (-S'.black (firstBulkTranslatedSlotMap S S' z h (i,false)).1) =
      selectedPatchFourierCoord (-S.black i) + z) ∧
    (∀ i, selectedPatchFourierCoord (-S'.white (firstBulkTranslatedSlotMap S S' z h (i,true)).1) =
      selectedPatchFourierCoord (-S.white i) + z) := by
  constructor
  · intro i
    have he := congrArg Prod.fst (firstBulkTranslatedSlotMap_position S S' z h (i,false))
    simpa only [firstTreeOriginalSlotPosition,firstBulkTranslatedSlotMap_color,
      Bool.false_eq_true,ite_false,translateHex] using he
  · intro i
    have he := congrArg Prod.fst (firstBulkTranslatedSlotMap_position S S' z h (i,true))
    simpa only [firstTreeOriginalSlotPosition,firstBulkTranslatedSlotMap_color,
      ite_true,translateHex] using he

/-- The canonical slot word reproduces the original physical paired
word exactly. This equality is before taking products or norms. -/
theorem firstBulkCanonicalWord_positions (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (p : FirstTreeCanonicalInput) :
    (firstTreeCanonicalSourceWord L T p).map
      (firstTreeOriginalSlotPosition (firstTreeCanonicalInputData L T p).2.2) =
      (firstTreePlanarSourceWord p.1).map firstTreePatchVertexEquiv := by
  unfold firstTreeCanonicalSourceWord
  rw [List.map_ofFn]
  have he (x : {x // x ∈ firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2}) :
      firstTreeOriginalSlotPosition (firstTreeCanonicalInputData L T p).2.2
        ((firstTreeOriginalSlotEquiv (firstTreeCanonicalInputData L T p).2.2).symm x) = x.val :=
    congrArg Subtype.val ((firstTreeOriginalSlotEquiv _).apply_symm_apply x)
  simp only [Function.comp_def,he]
  change List.ofFn (firstTreePatchVertexEquiv ∘ (firstTreePlanarSourceWord p.1).get) = _
  rw [← List.map_ofFn,List.ofFn_get]

end TiltedIsing.Impl.RG
