-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedRows
import TiltedIsing.Impl.RG.TorusFirstStepImageSourceWord

/-! # Translating the inputs of the moving ultraviolet logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Simultaneous translation of the black and white quotient sites. -/
@[expose] def lastModeUltravioletVertexShift (T : RGTorusShape) (t : Q[T]) :
    Equiv.Perm (QuotientHexVertex (rgPeriodLattice T.basis)) :=
  Equiv.prodCongr (Equiv.addRight t) (Equiv.refl Bool)

/-- Site translation commutes with the quotient honeycomb neighbor maps. -/
theorem lastModeUltravioletVertexShift_neighbor (T : RGTorusShape) (t : Q[T])
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) (i : Fin 3) :
    lastModeUltravioletVertexShift T t (quotientNeighbor _ v i) =
      quotientNeighbor _ (lastModeUltravioletVertexShift T t v) i := by
  apply Prod.ext
  · change (v.1 + _) + t = (v.1 + t) + _
    simp only [show (lastModeUltravioletVertexShift T t v).2 = v.2 from rfl]
    abel
  · rfl

private def lastModeUltravioletHoneycombShift (T : RGTorusShape) (t : Q[T]) :
    (quotientHoneycomb (rgPeriodLattice T.basis)) ≃g
      (quotientHoneycomb (rgPeriodLattice T.basis)) where
  toEquiv := lastModeUltravioletVertexShift T t
  map_rel_iff' := by
    change ∀ {a b}, (∃ i, lastModeUltravioletVertexShift T t b =
      quotientNeighbor _ (lastModeUltravioletVertexShift T t a) i) ↔
      (∃ i, b = quotientNeighbor _ a i)
    intro a b
    simp only [← lastModeUltravioletVertexShift_neighbor, Equiv.apply_eq_iff_eq]

/-- The edge-orbit labels keep their orientation under translation. -/
@[expose] def lastModeUltravioletEdgeShift (T : RGTorusShape) (t : Q[T]) :
    Equiv.Perm (RGTorusEdgeOrbit T) :=
  Equiv.prodCongr
    { toFun := fun v => ⟨lastModeUltravioletVertexShift T t v.val, v.property⟩
      invFun := fun v => ⟨(lastModeUltravioletVertexShift T t).symm v.val, v.property⟩
      left_inv := fun v => Subtype.ext ((lastModeUltravioletVertexShift T t).symm_apply_apply v.val)
      right_inv := fun v => Subtype.ext ((lastModeUltravioletVertexShift T t).apply_symm_apply v.val) }
    (Equiv.refl (Fin 3))

private theorem lastModeUltravioletEdgeShift_support (T : RGTorusShape) (t : Q[T])
    (e : RGTorusEdgeOrbit T) :
    rgTorusEdgeOrbitSupport (lastModeUltravioletEdgeShift T t e) =
      (rgTorusEdgeOrbitSupport e).map (lastModeUltravioletVertexShift T t).toEmbedding := by
  simp only [rgTorusEdgeOrbitSupport, rgTorusEdgeWhiteEndpoint, Finset.map_insert,
    Finset.map_singleton, Equiv.toEmbedding_apply]
  rw [lastModeUltravioletVertexShift_neighbor]
  rfl

private theorem lastModeUltravioletEdgeShift_familySupport (T : RGTorusShape) (t : Q[T])
    (P : Finset (RGTorusEdgeOrbit T)) :
    rgTorusEdgeFamilySupport (P.map (lastModeUltravioletEdgeShift T t).toEmbedding) =
      (rgTorusEdgeFamilySupport P).map (lastModeUltravioletVertexShift T t).toEmbedding := by
  ext v
  simp only [rgTorusEdgeFamilySupport, Finset.mem_biUnion, Finset.mem_map,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩
    rw [lastModeUltravioletEdgeShift_support] at hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    exact ⟨w, ⟨e, he, hw⟩, rfl⟩
  · rintro ⟨w, ⟨e, he, hw⟩, rfl⟩
    refine ⟨_, ⟨e, he, rfl⟩, ?_⟩
    rw [lastModeUltravioletEdgeShift_support]
    exact Finset.mem_map.mpr ⟨w, hw, rfl⟩

private def lastModeUltravioletTranslatePattern (T : RGTorusShape) (t : Q[T])
    (P : RGTorusPattern T) : RGTorusPattern T := by
  refine ⟨P.val.map (lastModeUltravioletEdgeShift T t).toEmbedding, P.property.1.map, ?_, ?_⟩
  · intro e' he' f' hf' hne
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hf'
    simp only [Equiv.toEmbedding_apply] at hne ⊢
    rw [lastModeUltravioletEdgeShift_support, lastModeUltravioletEdgeShift_support]
    exact (Finset.disjoint_map _).mpr (P.property.2.1 e he f hf (fun h => hne (congrArg _ h)))
  · rw [lastModeUltravioletEdgeShift_familySupport]
    let g := lastModeUltravioletHoneycombShift T t
    have hset : ((rgTorusEdgeFamilySupport P.val).map
        (lastModeUltravioletVertexShift T t).toEmbedding : Set _) =
        g '' (rgTorusEdgeFamilySupport P.val : Set _) := by
      rw [Finset.coe_map]
      rfl
    rw [hset]
    exact (SimpleGraph.Iso.connected_iff (g.induce (g.toEquiv.bijOn_image))).1 P.property.2.2

/-- Pattern translation permutes the actual finite interaction labels. -/
def lastModeUltravioletPatternShift (T : RGTorusShape) (t : Q[T]) :
    Equiv.Perm (RGTorusPattern T) where
  toFun := lastModeUltravioletTranslatePattern T t
  invFun := lastModeUltravioletTranslatePattern T (-t)
  left_inv P := by
    apply Subtype.ext
    change (P.val.map _).map _ = P.val
    rw [Finset.map_map]
    convert (Finset.map_refl (s := P.val)) using 2
    ext e <;> try rfl
    change e.1.val.1 + t + -t = e.1.val.1
    simp
  right_inv P := by
    apply Subtype.ext
    change (P.val.map _).map _ = P.val
    rw [Finset.map_map]
    convert (Finset.map_refl (s := P.val)) using 2
    ext e <;> try rfl
    change e.1.val.1 + -t + t = e.1.val.1
    simp

/-- Translation maps every edge orbit of the pattern. -/
theorem lastModeUltravioletPatternShift_val (T : RGTorusShape) (t : Q[T])
    (P : RGTorusPattern T) :
    (lastModeUltravioletPatternShift T t P).val =
      P.val.map (lastModeUltravioletEdgeShift T t).toEmbedding := by
  unfold lastModeUltravioletPatternShift lastModeUltravioletTranslatePattern
  rfl

/-- Translation preserves the pattern coefficient including each liquid
edge factor. The comparison uses the translation clause of admissibility. -/
theorem lastModeUltravioletPatternShift_coefficient
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {β : ℝ} (hβ : β ∈ D.betaRange) {ξ : Ξ} (hξ : ξ ∈ D.parameterRange)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (t : Q[T]) (P : RGTorusPattern T) :
    rgTorusLabelledCoefficient D β ξ hT w y (lastModeUltravioletPatternShift T t P) =
      rgTorusLabelledCoefficient D β ξ hT w y P := by
  have hrel : rgTorusTranslationRelated T P (lastModeUltravioletPatternShift T t P) := by
    refine ⟨t, ?_⟩
    change P.val.map (lastModeUltravioletEdgeShift T t).toEmbedding = _
    rw [Finset.map_eq_image]
    rfl
  unfold rgTorusLabelledCoefficient
  rw [← D.torus_translation_invariant β hβ ξ hξ T hT P _ hrel]
  congr 1
  change (∏ e ∈ P.val.map (lastModeUltravioletEdgeShift T t).toEmbedding,
    rgBerezinEdgeCoefficient T w y e) = _
  rw [Finset.prod_map]
  rfl

end TiltedIsing.Impl.Transfer
