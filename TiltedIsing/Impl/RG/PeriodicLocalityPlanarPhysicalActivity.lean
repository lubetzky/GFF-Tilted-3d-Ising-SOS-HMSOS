-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarActivity
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicQuotientActivity

/-! # Physical periodic activities in planar sorting coordinates

See the proof of Lemma 4.10 [`lem:periodic-locality`]: the physical footprint sorts the first coordinate,
while the planar one-step enumeration sorts the last. The existing cyclic
rotation `footprintSortCube` is retained in this bridge.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance g101PlanarPhysicalTransverseEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- The periodic reference viewed as a full-plane reference after the
sorting-coordinate rotation. -/
def periodicSortingPlanarReference {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) : PlanarFootprintReference where
  spin := φ.sortSpin
  monotone := φ.sortSpin_monotone
  ends := by
    intro i c
    fin_cases i
    · change HasEnds (fun z => φ.spin (c.2.2,z,c.2.1))
      exact φ.ends 1 (footprintSortCube c)
    · change HasEnds (fun z => φ.spin (c.2.2,c.1,z))
      exact φ.ends 2 (footprintSortCube c)
    · exact φ.sortSpin_ends c

/-- The physical quotient charge is the planar height after rotation. -/
theorem periodicSortingPlanarReference_height {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    TiltedIsing.columnHeight (periodicSortingPlanarReference φ).spin = φ.quotientHeight.val := by
  funext x
  rw [← charge_column_eq_columnHeight]
  change charge (column φ.sortSpin x) = φ.quotientHeight.val x
  rw [← φ.quotientHeight_spin]
  change charge (fun z => decide (z < φ.quotientHeight.val x)) = φ.quotientHeight.val x
  exact charge_graphColumn (φ.quotientHeight.val x)

/-- The actual physical HMSOS activity equals the actual planar activity
of its finite lifted support, with the sorting rotation explicitly included.
The embedded-chart premise is a proof ingredient, not a source locality premise. -/
theorem periodicHmsosDefectActivity_eq_planar_of_embeddedChart
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (S : Finset Square) (hS : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) S) :
    periodicHmsosDefectActivity φ β
      (S.image (fun x : Square => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂))) =
        hmsosDefectActivity (periodicSortingPlanarReference φ) β S := by
  classical
  let ψ := periodicSortingPlanarReference φ
  have hh : TiltedIsing.columnHeight ψ.spin = φ.quotientHeight.val :=
    periodicSortingPlanarReference_height φ
  have hp : ∀ x : Square, ∀ p : (periodicFootprintQuotient n Θ₁ Θ₂).periods,
      TiltedIsing.columnHeight ψ.spin (x+p.val) =
        TiltedIsing.columnHeight ψ.spin x + (periodicFootprintQuotient n Θ₁ Θ₂).heightOffset p := by
    rw [hh]
    exact φ.quotientHeight.property
  have he : (⟨TiltedIsing.columnHeight ψ.spin, hp⟩ :
      QuotientPeriodicHeight (periodicFootprintQuotient n Θ₁ Θ₂)) = φ.quotientHeight :=
    Subtype.ext hh
  have h := quotientHmsosDefectActivity_eq_planar_of_embeddedChart β
    (periodicFootprintQuotient n Θ₁ Θ₂) ψ hp S hS
  rw [he] at h
  let π : Square → TransverseTorus n Θ₁ Θ₂ := QuotientAddGroup.mk
  have hset : ((S.image π) : Set (TransverseTorus n Θ₁ Θ₂)) = π '' (S : Set Square) :=
    Finset.coe_image
  unfold periodicHmsosDefectActivity
  rw [hset]
  exact h

end
end TiltedIsing.Impl.RG

