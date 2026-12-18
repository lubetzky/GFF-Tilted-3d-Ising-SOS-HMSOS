-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionOwnerDistance
import Mathlib.Tactic

/-! # The section owner distance is the actual twisted-quotient distance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer PhysicalT3Successor

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Rooted shortest-lift distance agrees with the distance used in the twisted kernel mass. -/
theorem uvSectionOwnerDist_eq_infraredTorusDistance
    (T : RGTorusShape) (root : HexCoord) (x : X[T]) :
    uvSectionOwnerDist T root x =
      infraredTorusDistance Γ[T]
        (torusFirstStepModeQuotientEquiv T (x - (root : X[T]))) := by
  rw [torusFirstStep_modeDistance_eq]
  change momentumNorm (rgIntegerDisplacement (uvSectionOwners T root x - root)) = _
  rw [uvSectionOwners_sub_root]
  let y := finiteVolumeJetShortestLift (rgPeriodLattice T.basis) (x - (root : X[T]))
  have hy : (y : X[T]) = x - (root : X[T]) :=
    (infraredTorus_minimal_lift (rgPeriodLattice T.basis)
      (x - (root : X[T]))).choose_spec.1
  have hle : infraredTorusDistance (rgPeriodLattice T.basis)
      (x - (root : X[T])) ≤ momentumNorm (rgIntegerDisplacement y) := by
    have hle := infraredTorusDistance_le_lift (rgPeriodLattice T.basis) y
    rw [hy] at hle
    simpa [rgIntegerDisplacement] using hle
  obtain ⟨z, hz, hdist⟩ := infraredTorusDistance_attained
    (rgPeriodLattice T.basis) (x - (root : X[T]))
  have hmin : momentumNorm (rgIntegerDisplacement y) ≤
      momentumNorm (rgIntegerDisplacement z) := by
    simpa [y, finiteVolumeJetShortestLift, rgIntegerDisplacement] using
      (infraredTorus_minimal_lift (rgPeriodLattice T.basis)
        (x - (root : X[T]))).choose_spec.2 z hz
  have hmin' : momentumNorm (rgIntegerDisplacement y) ≤
      infraredTorusDistance (rgPeriodLattice T.basis) (x - (root : X[T])) := by
    calc
      momentumNorm (rgIntegerDisplacement y) ≤ momentumNorm (rgIntegerDisplacement z) := hmin
      _ = infraredTorusDistance (rgPeriodLattice T.basis) (x - (root : X[T])) := by
        simpa [rgIntegerDisplacement] using hdist.symm
  exact le_antisymm hmin' hle

/-- The Euclidean quotient distance satisfies the triangle inequality in subtraction form. -/
theorem infraredTorusDistance_sub_le_add
    (Γ : AddSubgroup (ℤ × ℤ)) (q r : (ℤ × ℤ) ⧸ Γ) :
    infraredTorusDistance Γ q ≤ infraredTorusDistance Γ (q - r) +
      infraredTorusDistance Γ r := by
  obtain ⟨x, hx, hxd⟩ := infraredTorusDistance_attained Γ (q - r)
  obtain ⟨y, hy, hyd⟩ := infraredTorusDistance_attained Γ r
  have hq : ((x + y : ℤ × ℤ) : (ℤ × ℤ) ⧸ Γ) = q := by
    rw [QuotientAddGroup.mk_add, hx, hy]
    exact sub_add_cancel q r
  calc
    infraredTorusDistance Γ q = infraredTorusDistance Γ ((x + y : ℤ × ℤ) : (ℤ × ℤ) ⧸ Γ) :=
      congrArg (infraredTorusDistance Γ) hq.symm
    _ ≤ momentumNorm ((x + y).1, (x + y).2) := infraredTorusDistance_le_lift Γ (x + y)
    _ ≤ momentumNorm (x.1, x.2) + momentumNorm (y.1, y.2) :=
      by
        have h := uvMomentumNorm_add_le ((x.1 : ℝ), (x.2 : ℝ))
          ((y.1 : ℝ), (y.2 : ℝ))
        change momentumNorm ((x.1 : ℝ) + (y.1 : ℝ),
          (x.2 : ℝ) + (y.2 : ℝ)) ≤ _ at h
        have hfst : ((x + y).1 : ℝ) = (x.1 : ℝ) + (y.1 : ℝ) := by simp
        have hsnd : ((x + y).2 : ℝ) = (x.2 : ℝ) + (y.2 : ℝ) := by simp
        rw [hfst, hsnd]
        exact h
    _ = infraredTorusDistance Γ (q - r) + infraredTorusDistance Γ r := by
      rw [← hxd, ← hyd]

/-- Owner distances from a fixed root obey the quotient-distance triangle bound. -/
theorem uvSectionOwnerDist_le_add_quotient
    (T : RGTorusShape) (root : HexCoord) (x y : X[T]) :
    uvSectionOwnerDist T root x ≤ uvSectionOwnerDist T root y +
      infraredTorusDistance Γ[T]
        (torusFirstStepModeQuotientEquiv T (x - y)) := by
  rw [uvSectionOwnerDist_eq_infraredTorusDistance]
  have hxy : torusFirstStepModeQuotientEquiv T (x - (root : X[T])) -
      torusFirstStepModeQuotientEquiv T (y - (root : X[T])) =
      torusFirstStepModeQuotientEquiv T (x - y) := by
    simp only [map_sub]
    abel
  have htri := infraredTorusDistance_sub_le_add Γ[T]
    (torusFirstStepModeQuotientEquiv T (x - (root : X[T])))
    (torusFirstStepModeQuotientEquiv T (y - (root : X[T])))
  rw [hxy] at htri
  rw [add_comm] at htri
  simpa only [← uvSectionOwnerDist_eq_infraredTorusDistance] using htri

end TiltedIsing.Impl.RG.Packet3

