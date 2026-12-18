-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalQuotientActivity

/-! # Spatial covariance of physical periodic HMSOS activities

§4.1.1 [`sec:canonical-extension`]. The generic quotient-fiber translation is instantiated
on the actual sorting reference and the actual transverse-torus supports.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance canonicalPeriodicActivitySiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- Pull back a physical reference by the physical displacement of a
sorting-coordinate lattice vector. -/
def periodicReferenceSortedShift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube) :
    PeriodicFootprintReference n Θ₁ Θ₂ :=
  periodicReferenceLatticeShift φ (footprintSortCube v)

/-- The same translation on finite transverse-torus supports. -/
def canonicalSupportTranslation {n Θ₁ Θ₂ : ℕ+} (v : Cube)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) : Finset (TransverseTorus n Θ₁ Θ₂) :=
  D.image (fun q => q-QuotientAddGroup.mk (v.1,v.2.1))

@[simp] theorem mem_canonicalSupportTranslation {n Θ₁ Θ₂ : ℕ+} (v : Cube)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (q : TransverseTorus n Θ₁ Θ₂) :
    q ∈ canonicalSupportTranslation v D ↔ q+QuotientAddGroup.mk (v.1,v.2.1) ∈ D := by
  simp only [canonicalSupportTranslation,Finset.mem_image]
  constructor
  · rintro ⟨p,hp,he⟩
    rw [← he]
    simpa using hp
  · intro hq
    exact ⟨_,hq,by simp⟩

/-- Physical sorting commutes with the spatial translation of spin data. -/
theorem periodicReferenceSortedShift_spin {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube) :
    (periodicReferenceSortedShift φ v).sortSpin = latticeShiftSpin v φ.sortSpin := by
  funext c
  rfl

/-- The actual charge height is precisely the translated height,
with the same prescribed monodromy. -/
theorem periodicReferenceSortedShift_height {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube) :
    (periodicReferenceSortedShift φ v).quotientHeight = quotientLatticeShiftHeight φ.quotientHeight v := by
  apply Subtype.ext
  funext x
  change TiltedIsing.columnHeight (periodicReferenceSortedShift φ v).sortSpin x =
    latticeShiftHeight v (TiltedIsing.columnHeight φ.sortSpin) x
  rw [periodicReferenceSortedShift_spin]
  exact latticeShiftReference_column v (periodicSortingPlanarReference φ) x

/-- Actual physical HMSOS defect activities are spatially covariant,
with no restriction on the support diameter or its homology. -/
theorem periodicHmsosDefectActivity_latticeShift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) (v : Cube)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    periodicHmsosDefectActivity (periodicReferenceSortedShift φ v) β
        (canonicalSupportTranslation v D) = periodicHmsosDefectActivity φ β D := by
  change quotientHmsosDefectActivity β (periodicFootprintQuotient n Θ₁ Θ₂)
    (periodicReferenceSortedShift φ v).quotientHeight (canonicalSupportTranslation v D : Set (TransverseTorus n Θ₁ Θ₂)) =
    quotientHmsosDefectActivity β (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight (D : Set (TransverseTorus n Θ₁ Θ₂))
  rw [periodicReferenceSortedShift_height]
  have hs : (canonicalSupportTranslation v D : Set (TransverseTorus n Θ₁ Θ₂)) =
      {q | q+QuotientAddGroup.mk (v.1,v.2.1) ∈ D} := by
    ext q
    exact mem_canonicalSupportTranslation v D q
  rw [hs]
  exact quotientHmsosDefectActivity_latticeShift β _ φ.quotientHeight v (D : Set (TransverseTorus n Θ₁ Θ₂))

end
end TiltedIsing.Impl.RG
