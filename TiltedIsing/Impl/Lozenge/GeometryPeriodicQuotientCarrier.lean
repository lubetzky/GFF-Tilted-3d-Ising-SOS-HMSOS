-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprint
public import TiltedIsing.Impl.Tetris.QuotientCarrier

/-! # The transverse torus as a quotient with offsets

See the proof of Proposition 3.10 [`prop:periodic-witness`]; the proof of Proposition 3.12 [`prop:mixed-envelopes`]. The geometric torus is unchanged:
its transverse coordinates are the physical second and third coordinates.
For the generic quotient one-step theorem only, the first physical
coordinate becomes the height coordinate.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section

/-- The transverse period lattice has finite index, with no lower bound
on the periods or radius-to-systole restriction. -/
theorem transverseLattice_finiteIndex (n Θ₁ Θ₂ : ℕ+) :
    (transverseLattice n Θ₁ Θ₂).FiniteIndex := by
  let m : ℕ+ := n * Θ₁
  have hle : tiltedTorusPeriodSubgroup m ≤ transverseLattice n Θ₁ Θ₂ := by
    rintro x ⟨p,rfl⟩
    refine ⟨(-((n : ℕ) : ℤ) * p.2 - (Θ₂ : ℕ) * p.1,
      (Θ₁ : ℕ) * p.1), ?_⟩
    ext <;> simp [transversePeriods_apply,tiltedTorusPeriodMap,m] <;> ring
  letI : (tiltedTorusPeriodSubgroup m).FiniteIndex := tiltedTorusPeriodSubgroup_finiteIndex m
  exact AddSubgroup.finiteIndex_of_le hle

/-- The physical period is recovered uniquely from its transverse
projection because positive windings exclude a sorting-axis period. -/
def transversePeriodEquiv (n Θ₁ Θ₂ : ℕ+) :
    HexCoord ≃+ transverseLattice n Θ₁ Θ₂ :=
  AddMonoidHom.ofInjective (f := transversePeriods n Θ₁ Θ₂)
    (transversePeriods_injective n Θ₁ Θ₂)

/-- The prescribed first-coordinate offset over a transverse period. -/
def transverseHeightOffset (n Θ₁ Θ₂ : ℕ+) :
    transverseLattice n Θ₁ Θ₂ →+ ℤ :=
  ({ toFun := fun p : HexCoord => (physicalPeriods n Θ₁ Θ₂ p).1
     map_zero' := by simp
     map_add' := by intros; simp } : HexCoord →+ ℤ).comp
    (transversePeriodEquiv n Θ₁ Θ₂).symm.toAddMonoidHom

/-- The exact generic-quotient carrier for the periodic footprint
geometry, with the sorting coordinate placed last (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
def periodicFootprintQuotient (n Θ₁ Θ₂ : ℕ+) : FiniteTransverseQuotient where
  periods := transverseLattice n Θ₁ Θ₂
  finiteIndex := transverseLattice_finiteIndex n Θ₁ Θ₂
  heightOffset := transverseHeightOffset n Θ₁ Θ₂

/-- Recover the offset over any actual physical period generator. -/
theorem transverseHeightOffset_apply (n Θ₁ Θ₂ : ℕ+) (p : HexCoord) :
    transverseHeightOffset n Θ₁ Θ₂ (transversePeriodEquiv n Θ₁ Θ₂ p) =
      (physicalPeriods n Θ₁ Θ₂ p).1 := by
  change (physicalPeriods n Θ₁ Θ₂
    ((transversePeriodEquiv n Θ₁ Θ₂).symm (transversePeriodEquiv n Θ₁ Θ₂ p))).1 = _
  rw [AddEquiv.symm_apply_apply]

/-- A change of coordinate order, retaining every physical lattice cube. -/
def footprintSortCube (c : Cube) : Cube := (c.2.2,c.1,c.2.1)

/-- The generic physical periods are precisely the physical periods of
the geometry in the changed coordinate order. -/
theorem footprintSortCube_period (n Θ₁ Θ₂ : ℕ+) (p : HexCoord) :
    footprintSortCube (quotientPhysicalPeriod (periodicFootprintQuotient n Θ₁ Θ₂)
      (transversePeriodEquiv n Θ₁ Θ₂ p)) = physicalPeriods n Θ₁ Θ₂ p := by
  have hoff := transverseHeightOffset_apply n Θ₁ Θ₂ p
  change (transverseHeightOffset n Θ₁ Θ₂ (transversePeriodEquiv n Θ₁ Θ₂ p),
    (transversePeriodEquiv n Θ₁ Θ₂ p).val.1,
    (transversePeriodEquiv n Θ₁ Θ₂ p).val.2) = _
  rw [hoff]
  rfl

end
end TiltedIsing.Impl.Lozenge
