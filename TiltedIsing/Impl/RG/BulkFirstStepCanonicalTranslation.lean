-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepTranslatedSlots
import TiltedIsing.Impl.Lozenge.SurfaceToPeriodicMatching
import Mathlib.Tactic

/-! # Translation of actual canonical connected coefficients

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. This module transports the original signed canonical
Berezin cumulants. Neither the selected patch nor its enumeration is
assumed translation covariant.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

private noncomputable def slotField {n t : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (S : SelectedPatchSupport n t)
    (f : Fin n × Bool → Y) (x : HexVertex) : Y :=
  if h : x ∈ firstTreePatchSupport S then
    f ((firstTreeOriginalSlotEquiv S).symm ⟨x,h⟩) else 0

private theorem slotField_position {n t : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (S : SelectedPatchSupport n t)
    (f : Fin n × Bool → Y) (x : Fin n × Bool) :
    slotField S f (firstTreeOriginalSlotPosition S x) = f x := by
  simp only [slotField,dif_pos (firstTreeOriginalSlotPosition_mem S x)]
  congr 1
  exact (firstTreeOriginalSlotEquiv S).symm_apply_apply x

private theorem canonicalWord_field (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (p : FirstTreeCanonicalInput) {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (v : HexVertex → Y) :
    ((firstTreeCanonicalSourceWord L T p).map (fun x => ExteriorAlgebra.ι ℂ
      (v (firstTreeOriginalSlotPosition (firstTreeCanonicalInputData L T p).2.2 x)))).prod =
      ((firstTreePlanarSourceWord p.1).map
        (fun x => ExteriorAlgebra.ι ℂ (v (firstTreePatchVertexEquiv x)))).prod := by
  simpa only [List.map_map,Function.comp_def] using
    congrArg (fun l => (l.map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod)
      (firstBulkCanonicalWord_positions L T p)

/-- The complete canonical paired insertion transports with its exact
complex sign, for every assignment of vectors to the target slots. -/
theorem firstBulkCanonicalWord_prod_translate
    (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching)
    (P P' : RGPlanarPattern) (b b' : Bool) (z : HexCoord)
    (h : P'.1.1 = rgTranslatePlanarEdge z '' P.1.1)
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (f : Fin (firstTreeCanonicalInputData L' T' (P',b')).1 × Bool → Y) :
    ((firstTreeCanonicalSourceWord L' T' (P',b')).map (fun x => ExteriorAlgebra.ι ℂ (f x))).prod =
      ((firstTreeCanonicalSourceWord L T (P,b)).map (fun x => ExteriorAlgebra.ι ℂ
        (f (firstBulkTranslatedSlotMap
          (firstTreeCanonicalInputData L T (P,b)).2.2
          (firstTreeCanonicalInputData L' T' (P',b')).2.2 (firstBulkFourierShift z)
          (firstBulkCanonicalSupport_translate L L' T T' P P' b b' z h) x)))).prod := by
  let S := (firstTreeCanonicalInputData L T (P,b)).2.2
  let S' := (firstTreeCanonicalInputData L' T' (P',b')).2.2
  let hs := firstBulkCanonicalSupport_translate L L' T T' P P' b b' z h
  let e := firstBulkTranslatedSlotMap S S' (firstBulkFourierShift z) hs
  let v := slotField S' f
  have hf (x) : v (firstTreeOriginalSlotPosition S' x) = f x := slotField_position S' f x
  have ht (x) : v (translateHex (firstBulkFourierShift z) (firstTreeOriginalSlotPosition S x)) =
      f (e x) := by
    rw [← firstBulkTranslatedSlotMap_position S S' (firstBulkFourierShift z) hs x]
    exact hf _
  have he := firstBulkPlanarSourceInsertion_translate P P' z h
    (fun x => v (firstTreePatchVertexEquiv x))
  simp only [firstBulkPatchVertex_translate] at he
  have hl := canonicalWord_field L' T' (P',b') v
  have hr := canonicalWord_field L T (P,b)
    (fun x => v (translateHex (firstBulkFourierShift z) x))
  dsimp only [S'] at hf
  dsimp only [S,S',e,hs] at ht
  simp only [hf] at hl
  simp only [ht] at hr
  exact hl.trans (he.trans hr.symm)

/-- The actual input coefficient, including all original complex edge
factors and the signed thin/fat split, is translation invariant. -/
theorem firstBulkCanonicalCoefficient_translate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (twist : Fin 3 → ℂ)
    (P P' : RGPlanarPattern) (b : Bool) (z : HexCoord)
    (h : P'.1.1 = rgTranslatePlanarEdge z '' P.1.1) :
    firstTreeCanonicalInputCoefficient Q w twist (P',b) =
      firstTreeCanonicalInputCoefficient Q w twist (P,b) := by
  obtain ⟨ht,hf⟩ := firstBulkPlanarSplit_eq_of_translation Q P P' ⟨z,h⟩
  have he : (∏ e ∈ rgPlanarPatternEdges P',rgPlanarBerezinEdgeCoefficient w twist e) =
      ∏ e ∈ rgPlanarPatternEdges P,rgPlanarBerezinEdgeCoefficient w twist e := by
    rw [firstBulkPlanarEdges_translate P P' z h,Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro e _
      simp only [rgPlanarBerezinEdgeCoefficient,rgTranslatePlanarEdge,
        edgeOrientation_translateSurfaceEdge]
    · exact fun _ _ _ _ hh => firstBulkTranslatePlanarEdge_injective z hh
  simp only [firstTreeCanonicalInputCoefficient,← ht,← hf,he]

/-- Actual unrestricted zero-source connected coefficients are
translation covariant. The original input weights, all complex signs,
fast covariance and slow convolution are retained. Patch choices may
be changed simultaneously. -/
theorem firstBulkCanonicalSourceCumulant_translate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d r : ℕ} (site : Fin d → HexCoord) (z : HexCoord)
    (p p' : Fin (r+1) → FirstTreeCanonicalInput)
    (hp : ∀ i, (p' i).1.1.1 = rgTranslatePlanarEdge z '' (p i).1.1.1)
    (hb : ∀ i, (p' i).2 = (p i).2) :
    firstTreeCanonicalSourceCumulant Q L' T' D twist ζ radius c
      (fun i => site i + firstBulkFourierShift z) p' =
      firstTreeCanonicalSourceCumulant Q L T D twist ζ radius c site p := by
  let S := fun i => (firstTreeCanonicalInputData L T (p i)).2.2
  let S' := fun i => (firstTreeCanonicalInputData L' T' (p' i)).2.2
  let hs := fun i => firstBulkCanonicalSupport_translate L L' T T'
    (p i).1 (p' i).1 (p i).2 (p' i).2 z (hp i)
  let e := fun i => firstBulkTranslatedSlotMap (S i) (S' i) (firstBulkFourierShift z) (hs i)
  let ew := fun i j => (e i (j,true)).1
  let eb := fun i j => (e i (j,false)).1
  have hc (i) : firstTreeCanonicalInputCoefficient Q D.weights twist (p' i) =
      firstTreeCanonicalInputCoefficient Q D.weights twist (p i) := by
    have he := firstBulkCanonicalCoefficient_translate Q D.weights twist
      (p i).1 (p' i).1 (p i).2 z (hp i)
    change firstTreeCanonicalInputCoefficient Q D.weights twist ((p' i).1,(p' i).2) =
      firstTreeCanonicalInputCoefficient Q D.weights twist ((p i).1,(p i).2)
    rw [hb]
    exact he
  have he := firstBulkOriginalWordCumulant_reindex_translate S S' ew eb D ζ radius c site
    (firstBulkFourierShift z)
    (fun i => (firstBulkTranslatedSlotMap_endpoints (S i) (S' i) _ (hs i)).1)
    (fun i => (firstBulkTranslatedSlotMap_endpoints (S i) (S' i) _ (hs i)).2)
    (fun i => firstTreeCanonicalSourceWord L T (p i))
    (fun i => firstTreeCanonicalInputCoefficient Q D.weights twist (p i))
  have hmap (i x) : firstBulkPatchWordMap ew eb i x = e i x := by
    apply Prod.ext
    · rcases x with ⟨j,b⟩
      cases b <;> rfl
    · exact (firstBulkTranslatedSlotMap_color (S i) (S' i) _ (hs i) x).symm
  simp only [hmap] at he
  unfold firstTreeCanonicalSourceCumulant
  dsimp only
  simp_rw [hc]
  convert he using 1
  congr 1
  funext i
  congr 1
  have hword := firstBulkCanonicalWord_prod_translate L L' T T' (p i).1 (p' i).1
    (p i).2 (p' i).2 z (hp i) (fun x =>
      firstTreePatchFullVector
        (firstTreePatchOriginalExternal S' D ζ radius c (fun j => site j + firstBulkFourierShift z))
        (⟨i,x.1⟩,x.2))
  simpa only [firstBulkTranslatedSlotMap_color] using hword

end TiltedIsing.Impl.RG
