-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicFamilies

/-! # Translation covariance of all actual periodic coefficient parts

§4.1.1 [`sec:canonical-extension`]. The same family reindexing preserves the full,
thin and fat sums, including the exact good-mass cutoff.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance canonicalPeriodicCoefficientsSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance canonicalPeriodicCoefficientsTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Good mass with multiplicity is preserved by the actual spatial
translation of the complete defect family. -/
theorem periodicMixedGoodMass_latticeShift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube) (B : ℝ)
    (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :
    periodicMixedGoodMass (periodicReferenceSortedShift φ v)
      (fun D : (canonicalSupportTranslationEquiv v).finsetCongr F => D.val) B =
      periodicMixedGoodMass φ (fun D : F => D.val) B := by
  classical
  let e := canonicalSupportTranslationEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) v
  let E := e.finsetCongr F
  let I : ↥F ≃ ↥E :=
    { toFun := fun D => ⟨e D,Finset.mem_map.mpr ⟨D,D.property,rfl⟩⟩
      invFun := fun D => ⟨e.symm D,by
        obtain ⟨b,hb,hbD⟩ := Finset.mem_map.mp D.property
        simpa only [← hbD,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using hb⟩
      left_inv D := Subtype.ext (e.symm_apply_apply D)
      right_inv D := Subtype.ext (e.apply_symm_apply D) }
  unfold periodicMixedGoodMass
  rw [← I.sum_comp (fun D : E =>
    if periodicFootprintBad (periodicReferenceSortedShift φ v) B D.val then 0
      else ((periodicFootprintPattern (periodicReferenceSortedShift φ v) D.val).card : ℝ))]
  apply Finset.sum_congr rfl
  intro D _
  change (if periodicFootprintBad (periodicReferenceSortedShift φ v) B (canonicalSupportTranslation v D.val)
      then 0 else ((periodicFootprintPattern (periodicReferenceSortedShift φ v)
        (canonicalSupportTranslation v D.val)).card : ℝ)) = _
  simp only [periodicFootprintBad_latticeShift_iff,periodicFootprintPattern_latticeShift,
    canonicalPatternTranslation,Equiv.finsetCongr_apply,Finset.card_map]

/-- All actual periodic coefficient parts are spatially covariant;
all wrapping supports and all family decompositions are retained. -/
theorem periodicCoefficientParts_latticeShift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube) (β B L R d : ℝ) (hR : 2 ≤ R)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (periodicMixedCoefficient (periodicReferenceSortedShift φ v)
        (periodicHmsosDefectActivity (periodicReferenceSortedShift φ v) β) B L R hR
        (canonicalPatternTranslation (-diagProj v) P),
      periodicMixedThinCoefficient (periodicReferenceSortedShift φ v)
        (periodicHmsosDefectActivity (periodicReferenceSortedShift φ v) β) B L R d hR
        (canonicalPatternTranslation (-diagProj v) P),
      periodicMixedFatCoefficient (periodicReferenceSortedShift φ v)
        (periodicHmsosDefectActivity (periodicReferenceSortedShift φ v) β) B L R d hR
        (canonicalPatternTranslation (-diagProj v) P)) =
      (periodicMixedCoefficient φ (periodicHmsosDefectActivity φ β) B L R hR P,
        periodicMixedThinCoefficient φ (periodicHmsosDefectActivity φ β) B L R d hR P,
        periodicMixedFatCoefficient φ (periodicHmsosDefectActivity φ β) B L R d hR P) := by
  classical
  let e := canonicalSupportTranslationEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) v
  have hw (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :
      (∏ D ∈ e.finsetCongr F, periodicHmsosDefectActivity (periodicReferenceSortedShift φ v) β D) =
        ∏ D ∈ F, periodicHmsosDefectActivity φ β D := by
    rw [Equiv.finsetCongr_apply,Finset.prod_map]
    exact Finset.prod_congr rfl (fun D _ => periodicHmsosDefectActivity_latticeShift φ β v D)
  have hc : (canonicalPatternTranslation (-diagProj v) P).card = P.card := by
    simp [canonicalPatternTranslation]
  have hf : periodicMixedCoefficient (periodicReferenceSortedShift φ v)
      (periodicHmsosDefectActivity (periodicReferenceSortedShift φ v) β) B L R hR
      (canonicalPatternTranslation (-diagProj v) P) =
      periodicMixedCoefficient φ (periodicHmsosDefectActivity φ β) B L R hR P := by
    unfold periodicMixedCoefficient
    rw [← e.finsetCongr.tsum_eq]
    apply tsum_congr
    intro F
    rw [periodicMixedSummand_latticeShift_iff]
    split_ifs
    · exact hw F
    · rfl
  have ht : periodicMixedThinCoefficient (periodicReferenceSortedShift φ v)
      (periodicHmsosDefectActivity (periodicReferenceSortedShift φ v) β) B L R d hR
      (canonicalPatternTranslation (-diagProj v) P) =
      periodicMixedThinCoefficient φ (periodicHmsosDefectActivity φ β) B L R d hR P := by
    unfold periodicMixedThinCoefficient
    rw [← e.finsetCongr.tsum_eq]
    apply tsum_congr
    intro F
    rw [periodicMixedSummand_latticeShift_iff,periodicMixedGoodMass_latticeShift,hc]
    split_ifs
    · exact hw F
    · rfl
  have hfat : periodicMixedFatCoefficient (periodicReferenceSortedShift φ v)
      (periodicHmsosDefectActivity (periodicReferenceSortedShift φ v) β) B L R d hR
      (canonicalPatternTranslation (-diagProj v) P) =
      periodicMixedFatCoefficient φ (periodicHmsosDefectActivity φ β) B L R d hR P := by
    unfold periodicMixedFatCoefficient
    rw [← e.finsetCongr.tsum_eq]
    apply tsum_congr
    intro F
    rw [periodicMixedSummand_latticeShift_iff,periodicMixedGoodMass_latticeShift,hc]
    split_ifs
    · exact hw F
    · rfl
  exact Prod.ext hf (Prod.ext ht hfat)

end
end TiltedIsing.Impl.RG
