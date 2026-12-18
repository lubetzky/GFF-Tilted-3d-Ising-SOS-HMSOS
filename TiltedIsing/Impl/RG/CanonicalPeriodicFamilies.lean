-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicEnlargement

/-! # Spatial covariance of the actual periodic summand tests

Eq. (3.9) [`eq:mixed-coefficient`]; §4.1.1 [`sec:canonical-extension`]. The overlap graph, exact output union,
support connectedness and compatibility are transported simultaneously.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance canonicalPeriodicFamiliesSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance canonicalPeriodicFamiliesTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The actual family test is preserved by spatial translation. -/
theorem periodicMixedSummand_latticeShift_iff {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube)
    (B L R : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :
    IsPeriodicMixedSummand (periodicReferenceSortedShift φ v) B L R hR
        (canonicalPatternTranslation (-diagProj v) P)
        ((canonicalSupportTranslationEquiv v).finsetCongr F) ↔
      IsPeriodicMixedSummand φ B L R hR P F := by
  let e := canonicalSupportTranslationEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) v
  let a := canonicalTileTranslation n Θ₁ Θ₂ (-diagProj v)
  let ψ := periodicReferenceSortedShift φ v
  let E := e.finsetCongr F
  let I : ↥F ≃ ↥E :=
    { toFun := fun D => ⟨e D,Finset.mem_map.mpr ⟨D,D.property,rfl⟩⟩
      invFun := fun D => ⟨e.symm D,by
        obtain ⟨b,hb,hbD⟩ := Finset.mem_map.mp D.property
        simpa only [← hbD,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using hb⟩
      left_inv D := Subtype.ext (e.symm_apply_apply D)
      right_inv D := Subtype.ext (e.apply_symm_apply D) }
  have hQ (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
      periodicEnlargedFootprint ψ (e D) B L R hR =
        a.finsetCongr (periodicEnlargedFootprint φ D B L R hR) :=
    periodicEnlargedFootprint_latticeShift φ v B L R hR D
  let g : periodicMixedOverlapGraph φ B L R hR F ≃g periodicMixedOverlapGraph ψ B L R hR E :=
    { toEquiv := I
      map_rel_iff' := by
        intro D D'
        change (I D ≠ I D' ∧
          (periodicEnlargedFootprint ψ (e D.val) B L R hR ∩
            periodicEnlargedFootprint ψ (e D'.val) B L R hR).Nonempty) ↔
          (D ≠ D' ∧ _)
        rw [I.injective.ne_iff,hQ,hQ]
        simp only [Equiv.finsetCongr_apply,← Finset.map_inter,Finset.map_nonempty] }
  have hs : (∀ D ∈ E, PeriodicSupportConnected D) ↔
      ∀ D ∈ F, PeriodicSupportConnected D := by
    change (∀ D ∈ F.map e.toEmbedding, PeriodicSupportConnected D) ↔ _
    simp only [Finset.forall_mem_map]
    exact forall₂_congr (fun D _ => periodicSupportConnected_latticeShift_iff v D)
  have hp : (∀ D ∈ E, ∀ D' ∈ E, D ≠ D' → periodicMixedCompatible D D') ↔
      ∀ D ∈ F, ∀ D' ∈ F, D ≠ D' → periodicMixedCompatible D D' := by
    simp only [E,Equiv.finsetCongr_apply,Finset.forall_mem_map]
    apply forall₂_congr
    intro D hD
    apply forall₂_congr
    intro D' hD'
    rw [Equiv.toEmbedding_apply,Equiv.toEmbedding_apply,e.injective.ne_iff]
    exact imp_congr_right (fun _ => periodicMixedCompatible_latticeShift_iff v D D')
  have hu : E.biUnion (fun D => periodicEnlargedFootprint ψ D B L R hR) =
      a.finsetCongr (F.biUnion (fun D => periodicEnlargedFootprint φ D B L R hR)) := by
    change (F.map e.toEmbedding).biUnion _ = _
    simp only [Finset.map_eq_image,Finset.image_biUnion]
    calc
      _ = F.biUnion (fun D => a.finsetCongr (periodicEnlargedFootprint φ D B L R hR)) :=
        Finset.biUnion_congr rfl (fun D _ => hQ D)
      _ = _ := by simp only [Equiv.finsetCongr_apply,Finset.map_eq_image,Finset.biUnion_image]
  change (∀ D ∈ E, _) ∧ _ ∧ _ ∧ a.finsetCongr P = _ ↔ _
  rw [hs,hp,← g.connected_iff,hu,a.finsetCongr.injective.eq_iff]
  rfl

end
end TiltedIsing.Impl.RG
