-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTreeLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWeightedTuplePatch
public import TiltedIsing.Impl.RG.FirstIntegrationExternalSummation
import Mathlib.Tactic

/-! # Length of the selected lines in an original planar vacuum row -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- The actual bare contraction positions in the reflected Fourier chart.
The weights use these displacements even when the two source labels land
on one vertex or one site. -/
@[expose] noncomputable def vacuumPlanarBareLineLength {r : ℕ}
    (P : Fin (r+1) → TorusFirstTreesPlanarInput) (i : VacuumBarePlanarHistory P) : ℝ :=
  let label := firstTreeInputSlotLabel (vacuumBarePlanarWords P)
  let role := firstTreeChoiceRole (fun l => !(label l).2) i.1.val
  let b := firstTreeRoleBlackSlot role i.1.property
  let w := firstTreeRoleWhiteSlot role i.1.property
  let dist (l k : Fin (firstTreeRoleCount role .fastBlack)) :=
    let z := torusFirstStepModeCoordinates (label (b l)).1 -
      torusFirstStepModeCoordinates (label (w k)).1
    momentumNorm (z.1,z.2)
  vacuumPlanarContractionLength dist i.2.2.1.val

/-- Reserve the spatial weight of the actual selected lines. Only
the line product is reweighted, so the determinant used in the
patch proof still has the original absorbed covariance. -/
theorem vacuumPlanar_bareLineLength_weight_le_weightedBBFMass
    {r : ℕ} (P : Fin (r+1) → TorusFirstTreesPlanarInput) (i : VacuumBarePlanarHistory P)
    (f : HexCoord → ℂ) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let words := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel words
    let disp (l k : Fin (Fintype.card (FirstTreeInputSlot words))) :=
      torusFirstStepModeCoordinates (label l).1 - torusFirstStepModeCoordinates (label k).1
    let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun l k => f (disp l k)
    let Cw : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun l k =>
      (firstIntegrationSpatialWeight (κ * Real.sqrt s) (disp l k) : ℂ) * f (disp l k)
    Real.exp (κ * Real.sqrt (s * vacuumPlanarBareLineLength P i)) *
      ‖torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily words)
        (fun l => !(label l).2) id id (fun _ => 0) ∅ i‖ ≤
      vacuumPlanarWeightedBBFMass C Cw (firstTreeInputWordFamily words) (fun l => !(label l).2) i := by
  intro words label disp C Cw
  let a := firstTreeInputWordFamily words
  let colour := fun l => !(label l).2
  let role := firstTreeChoiceRole colour i.1.val
  let b := firstTreeRoleBlackSlot role i.1.property
  let w := firstTreeRoleWhiteSlot role i.1.property
  let d (l k : Fin (firstTreeRoleCount role .fastBlack)) :=
    momentumNorm ((disp (b l) (w k)).1,(disp (b l) (w k)).2)
  have hd (l k) : 0 ≤ d l k := Real.sqrt_nonneg _
  let h := i.2.2.1.val
  have hLine := vacuumPlanar_contractionLength_weight_le_weightedProduct (C.submatrix b w) d h hd hκ hs
  let W : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ :=
    fun l k => (Real.exp (κ * Real.sqrt (s*d l k)) : ℂ) * (C.submatrix b w) l k
  have he : W = Cw.submatrix b w := by
    ext l k
    change (Real.exp (κ * Real.sqrt (s*d l k)) : ℂ) * f (disp (b l) (w k)) =
      (firstIntegrationSpatialWeight (κ * Real.sqrt s) (disp (b l) (w k)) : ℂ) * f (disp (b l) (w k))
    rw [firstIntegrationSpatialWeight, Real.sqrt_mul hs, mul_assoc]
  change _ ≤ ‖contractionCovarianceProduct W h‖ at hLine
  rw [he] at hLine
  rw [vacuumPlanar_bbfVacuumEntry_norm_eq_history C a colour id id (fun _ => 0) i, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hLine (norm_nonneg _)

end TiltedIsing.Impl.RG.Packet3

