-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicActivity

/-! # Translating periodic footprint neighborhoods and selected faces

See the proof of Proposition 3.10 [`prop:periodic-witness`]; §4.1.1 [`sec:canonical-extension`]. The selected face data translate in the
quotient itself, without cutting wrapping supports into planar pieces.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance canonicalPeriodicFootprintSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance canonicalPeriodicFootprintTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The radius-two footprint neighborhood commutes with every transverse
translation, even when offsets are identified by the quotient. -/
theorem periodicFootprintNeighborhood_latticeShift {n Θ₁ Θ₂ : ℕ+}
    (v : Cube) (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    periodicFootprintNeighborhood n Θ₁ Θ₂ (canonicalSupportTranslation v D) =
      canonicalSupportTranslation v (periodicFootprintNeighborhood n Θ₁ Θ₂ D) := by
  unfold periodicFootprintNeighborhood canonicalSupportTranslation
  rw [Finset.biUnion_image,Finset.image_biUnion]
  apply Finset.biUnion_congr rfl
  intro q hq
  rw [Finset.image_image]
  apply Finset.image_congr
  intro t ht
  dsimp only [Function.comp_apply]
  abel

/-- Spatial translation of an actual selected surface face. -/
def periodicShiftFace {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (v : Cube) (q : SurfacePlaquette φ.spin) :
    SurfacePlaquette (periodicReferenceSortedShift φ v).spin :=
  ⟨(q.val.1-footprintSortCube v,q.val.2),by
    constructor
    · change φ.spin (q.val.1-footprintSortCube v+footprintSortCube v) = true
      simpa only [sub_add_cancel] using q.property.1
    · change φ.spin (q.val.1-footprintSortCube v+TiltedIsing.unitVec q.val.2+
        footprintSortCube v) = false
      rw [show q.val.1-footprintSortCube v+TiltedIsing.unitVec q.val.2+footprintSortCube v =
        q.val.1+TiltedIsing.unitVec q.val.2 by abel]
      exact q.property.2⟩

/-- The finite face-selection test is spatially covariant. -/
theorem periodicShiftFace_mem_iff {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (q : SurfacePlaquette φ.spin) :
    periodicShiftFace φ v q ∈ periodicFootprintFaces (periodicReferenceSortedShift φ v)
        (canonicalSupportTranslation v D) ↔ q ∈ periodicFootprintFaces φ D := by
  have hm (x : Square) :
      (QuotientAddGroup.mk (x-(v.1,v.2.1)) : TransverseTorus n Θ₁ Θ₂) ∈
        periodicFootprintNeighborhood n Θ₁ Θ₂ (canonicalSupportTranslation v D) ↔
      QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D := by
    rw [periodicFootprintNeighborhood_latticeShift,mem_canonicalSupportTranslation,
      QuotientAddGroup.mk_sub]
    simp
  have ht : transverseProjection (q.val.1-footprintSortCube v) =
      transverseProjection q.val.1-(v.1,v.2.1) := rfl
  have hn (d : Fin 2) : sortingNeighbor (transverseProjection q.val.1-(v.1,v.2.1)) d =
      sortingNeighbor (transverseProjection q.val.1) d-(v.1,v.2.1) := by
    unfold sortingNeighbor
    abel
  change (_ ∧ _) ↔ (_ ∧ _)
  change (QuotientAddGroup.mk (transverseProjection (q.val.1-footprintSortCube v)) ∈ _ ∧ _) ↔ _
  rw [ht,hm]
  apply and_congr_right
  intro _
  rcases q with ⟨⟨c,i⟩,hq⟩
  fin_cases i
  · exact Iff.rfl
  · change (QuotientAddGroup.mk (sortingNeighbor (transverseProjection c-(v.1,v.2.1)) 0) ∈ _) ↔ _
    rw [hn,hm]
  · change (QuotientAddGroup.mk (sortingNeighbor (transverseProjection c-(v.1,v.2.1)) 1) ∈ _) ↔ _
    rw [hn,hm]

/-- Every face of the shifted reference comes from an actual original
face, with its original coordinate orientation. -/
theorem periodicShiftFace_surjective {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube) :
    Function.Surjective (periodicShiftFace φ v) := by
  intro q
  let p : SurfacePlaquette φ.spin :=
    ⟨(q.val.1+footprintSortCube v,q.val.2),by
      constructor
      · exact q.property.1
      · have he : q.val.1+footprintSortCube v+TiltedIsing.unitVec q.val.2 =
            q.val.1+TiltedIsing.unitVec q.val.2+footprintSortCube v := by abel
        rw [he]
        exact q.property.2⟩
  refine ⟨p,?_⟩
  apply Subtype.ext
  change (q.val.1+footprintSortCube v-footprintSortCube v,q.val.2) = q.val
  simp

/-- Projecting the translated face translates its existing quotient tile. -/
theorem periodicShiftFace_projects {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube) (q : SurfacePlaquette φ.spin) :
    projectPeriodicTile n Θ₁ Θ₂
        (surfacePlaquetteEdge (periodicReferenceSortedShift φ v).spin (periodicShiftFace φ v q)) =
      canonicalTileTranslation n Θ₁ Θ₂ (-diagProj v)
        (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q)) := by
  have hd : -diagProj (footprintSortCube v) = sortingTranslation (-diagProj v) := by
    ext <;> simp [diagProj,footprintSortCube,sortingTranslation] <;> ring
  change projectPeriodicTile n Θ₁ Θ₂ (plaquetteEdge (q.val.1-footprintSortCube v) q.val.2) = _
  rw [translatedEdge_plaquette,hd]
  exact physicalProjection_translate (-diagProj v) _

/-- The actual finite footprint pattern commutes with every lattice
translation, with exactly the same quotient identifications. -/
theorem periodicFootprintPattern_latticeShift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    periodicFootprintPattern (periodicReferenceSortedShift φ v) (canonicalSupportTranslation v D) =
      canonicalPatternTranslation (-diagProj v) (periodicFootprintPattern φ D) := by
  classical
  apply Finset.coe_injective
  rw [periodicFootprintPattern_coe]
  simp only [canonicalPatternTranslation,Equiv.finsetCongr_apply,Finset.map_eq_image,
    Finset.coe_image,Equiv.coe_toEmbedding]
  rw [periodicFootprintPattern_coe]
  apply Set.Subset.antisymm
  · intro t ht
    obtain ⟨q,hq,rfl⟩ := ht
    obtain ⟨p,rfl⟩ := periodicShiftFace_surjective φ v q
    exact ⟨_,⟨p,(periodicShiftFace_mem_iff φ v D p).mp hq,rfl⟩,
      (periodicShiftFace_projects φ v p).symm⟩
  · intro t ht
    obtain ⟨_,⟨q,hq,rfl⟩,rfl⟩ := ht
    exact ⟨periodicShiftFace φ v q,(periodicShiftFace_mem_iff φ v D q).mpr hq,
      periodicShiftFace_projects φ v q⟩

end
end TiltedIsing.Impl.RG
