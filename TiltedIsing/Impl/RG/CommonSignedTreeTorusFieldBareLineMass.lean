-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBarePlanar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTreeLength
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTreeLength
import TiltedIsing.Impl.RG.FirstIntegrationExternalSummation
import TiltedIsing.Impl.RG.FirstTreesCumulant
import Mathlib.Tactic

/-! # Put the bare-field spatial weight on the selected lines -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

/-- Selected line length in the original bare field history. All
displacements are on the plane in the reflected chart. -/
@[expose] noncomputable def physicalFieldBarePlanarLineLength {r n : ℕ}
    (P : Fin (r+1) → TorusFirstTreesPlanarInput) (i : PhysicalFieldBarePlanarHistory P n) : ℝ :=
  let label := firstTreeInputSlotLabel (vacuumBarePlanarWords P)
  let role := firstTreeChoiceRole (fun l => !(label l).2) i.1.val
  let b := firstTreeRoleBlackSlot role i.1.property
  let w := firstTreeRoleWhiteSlot role i.1.property
  let dist (l k : Fin (firstTreeRoleCount role .fastBlack)) :=
    let z := torusFirstStepModeCoordinates (label (b l)).1 -
      torusFirstStepModeCoordinates (label (w k)).1
    momentumNorm (z.1,z.2)
  vacuumPlanarContractionLength dist i.2.2.1.val

theorem physicalFieldBarePlanarLineLength_nonneg {r n : ℕ}
    (P : Fin (r+1) → TorusFirstTreesPlanarInput) (i : PhysicalFieldBarePlanarHistory P n) :
    0 ≤ physicalFieldBarePlanarLineLength P i :=
  vacuumPlanarContractionLength_nonneg _ _ (fun _ _ => Real.sqrt_nonneg _)

/-- Only the selected line product uses the weighted pairing. The
residual integral and the outgoing coordinate retain the original
unweighted covariance and the original assignment of mode labels. -/
@[expose] noncomputable def physicalFieldBareWeightedCoordinateMass
    {V : Type*} [Fintype V] [LinearOrder V] {N d : ℕ}
    (C Cw : Matrix (Fin N) (Fin N) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (wave : Fin N → GeneratorSpace d) (out : Finset (Fin (2*d)))
    (i : TorusFirstStepBBFCoordinateIndex a colour (d := d)) : ℝ :=
  let role := firstTreeChoiceRole colour i.1.val
  let b := firstTreeRoleBlackSlot role i.1.property
  let w := firstTreeRoleWhiteSlot role i.1.property
  let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role i.1.property)
  let h := i.2.2.1.val
  let labels := i.2.2.2
  ‖contractionCovarianceProduct (Cw.submatrix b w) h‖ *
    ‖outerResidualIntegral i.2.1.val f.blackVertex f.whiteVertex h (C.submatrix b w)‖ *
    ‖(∏ l, wave (firstTreeRoleExternalSlot role i.1.property l) (labels l)) *
      (monomialBasis d).coord out
        (ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external) (fun l => Pi.single (labels l) 1))‖

/-- The norm of the actual coordinate term factors exactly, since the
Wick and contraction signs have modulus one. -/
theorem physicalFieldBareWeightedCoordinateMass_self_eq_norm
    {V : Type*} [Fintype V] [LinearOrder V] {N d : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (wave : Fin N → GeneratorSpace d) (out : Finset (Fin (2*d)))
    (i : TorusFirstStepBBFCoordinateIndex a colour (d := d)) :
    physicalFieldBareWeightedCoordinateMass C C a colour wave out i =
      ‖torusFirstStepBBFCoordinateEntry C a colour id id wave out i‖ := by
  let f := firstTreeOccurrenceRelabel a
    (firstTreeBalancedRoleEnum (firstTreeChoiceRole colour i.1.val) i.1.property)
  have hSign : ‖f.wickSign‖ = 1 := by
    obtain ⟨ε,hε⟩ := f.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm _
  simp only [torusFirstStepBBFCoordinateEntry, torusFirstStepBBFCoordinateSummand,
    physicalFieldBareWeightedCoordinateMass, Function.comp_apply, Function.id_comp, outerResidualIntegral,
    norm_mul, show ‖(contractionHistorySign i.2.2.1.val : ℂ)‖ = 1 from firstTree_unitSign_norm _]
  change _ = ‖f.wickSign‖ * 1 * _ * _ * _ * _
  rw [hSign, one_mul, one_mul, mul_assoc (_ * _) ]

private theorem physicalFieldBareWeightedCoordinateMass_mul_le
    {V : Type*} [Fintype V] [LinearOrder V] {N d : ℕ}
    (C Cw : Matrix (Fin N) (Fin N) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (wave : Fin N → GeneratorSpace d) (out : Finset (Fin (2*d)))
    (i : TorusFirstStepBBFCoordinateIndex a colour (d := d)) (K : ℝ)
    (h : let role := firstTreeChoiceRole colour i.1.val
         let b := firstTreeRoleBlackSlot role i.1.property
         let w := firstTreeRoleWhiteSlot role i.1.property
         K * ‖contractionCovarianceProduct (C.submatrix b w) i.2.2.1.val‖ ≤
           ‖contractionCovarianceProduct (Cw.submatrix b w) i.2.2.1.val‖) :
    K * physicalFieldBareWeightedCoordinateMass C C a colour wave out i ≤
      physicalFieldBareWeightedCoordinateMass C Cw a colour wave out i := by
  simp only [physicalFieldBareWeightedCoordinateMass, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    (norm_nonneg _)

/-- The stretched exponential in the selected path length multiplies
the norm of the bare coordinate before the BBF determinant estimate. -/
theorem physicalFieldBarePlanar_lineLength_weight_le_weightedCoordinateMass
    {r d : ℕ} (P : Fin (r+1) → TorusFirstTreesPlanarInput)
    (i : PhysicalFieldBarePlanarHistory P d) (f : HexCoord → ℂ) {κ s : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 ≤ s) (wave : HexVertex → GeneratorSpace d) (out : Finset (Fin (2*d))) :
    let words := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel words
    let disp (l k : Fin (Fintype.card (FirstTreeInputSlot words))) :=
      torusFirstStepModeCoordinates (label l).1 - torusFirstStepModeCoordinates (label k).1
    let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun l k => f (disp l k)
    let Cw : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun l k =>
      (firstIntegrationSpatialWeight (κ * Real.sqrt s) (disp l k) : ℂ) * f (disp l k)
    Real.exp (κ * Real.sqrt (s * physicalFieldBarePlanarLineLength P i)) *
      ‖torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily words)
        (fun l => !(label l).2) id id (wave ∘ label) out i‖ ≤
      physicalFieldBareWeightedCoordinateMass C Cw (firstTreeInputWordFamily words)
        (fun l => !(label l).2) (wave ∘ label) out i := by
  intro words label disp C Cw
  let role := firstTreeChoiceRole (fun l => !(label l).2) i.1.val
  let b := firstTreeRoleBlackSlot role i.1.property
  let w := firstTreeRoleWhiteSlot role i.1.property
  let dist (l k : Fin (firstTreeRoleCount role .fastBlack)) :=
    momentumNorm ((disp (b l) (w k)).1,(disp (b l) (w k)).2)
  let h := i.2.2.1.val
  have hLine := vacuumPlanar_contractionLength_weight_le_weightedProduct (C.submatrix b w)
    dist h (fun _ _ => Real.sqrt_nonneg _) hκ hs
  let W : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ :=
    fun l k => (Real.exp (κ * Real.sqrt (s*dist l k)) : ℂ) * (C.submatrix b w) l k
  have hW : W = Cw.submatrix b w := by
    ext l k
    change (Real.exp (κ * Real.sqrt (s*dist l k)) : ℂ) * f (disp (b l) (w k)) =
      (firstIntegrationSpatialWeight (κ * Real.sqrt s) (disp (b l) (w k)) : ℂ) * f (disp (b l) (w k))
    rw [firstIntegrationSpatialWeight, Real.sqrt_mul hs, mul_assoc]
  change _ ≤ ‖contractionCovarianceProduct W h‖ at hLine
  rw [hW] at hLine
  exact (congrArg (fun x => Real.exp (κ * Real.sqrt (s * physicalFieldBarePlanarLineLength P i)) * x)
    (physicalFieldBareWeightedCoordinateMass_self_eq_norm C (firstTreeInputWordFamily words)
      (fun l => !(label l).2) (wave ∘ label) out i)).ge.trans
    (physicalFieldBareWeightedCoordinateMass_mul_le C Cw (firstTreeInputWordFamily words)
      (fun l => !(label l).2) (wave ∘ label) out i _ hLine)

end TiltedIsing.Impl.RG.Packet3

