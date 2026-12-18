-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPlaneRowMass
public import TiltedIsing.Impl.RG.TorusFirstStepImageOutputPhase
import Mathlib.Tactic

/-! # Pinning the independent plane outgoing address -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- Once the first plane output is pinned and the four colours are
fixed by the primitive slots, the other three plane positions determine
the original window address. A finite plane window introduces no
multiplicity in the three free outgoing coordinates. -/
theorem uvUnaryPlaneWindow_pin_injective {d : ℕ}
    (sites : ℕ ≃ HexCoord) (c : Fin 4 → Fin 4) (pin : Pt) :
    let target (a : Fin 4 → Fin (2*d)) (i : Fin 4) := firstTreeWindowOutput sites d (a i)
    Function.Injective (fun a : {a : Fin 4 → Fin (2*d) //
      (∀ i, (target a i).1 = c i) ∧ torusFirstStepModeCoordinates (target a 0).2 = pin} =>
        (fun i : Fin 3 => torusFirstStepModeCoordinates (target a.val i.succ).2)) := by
  intro target a b hab
  apply Subtype.ext
  funext i
  apply firstTreeWindowOutput_injective sites d
  apply Prod.ext
  · exact (a.property.1 i).trans (b.property.1 i).symm
  · apply torusFirstStepModeCoordinates.injective
    refine Fin.cases ?_ (fun j => congrFun hab j) i
    exact a.property.2.trans b.property.2.symm

/-- The four oriented differences in a plane position window, in
survivor-first order at the pin. -/
theorem uvUnaryPlaneWindow_displacement_eq_pinned
    (src : Fin 4 → HexVertex) (dst : Fin 4 → FieldOccurrence)
    (hcolour : ∀ i, (src i).2 = (![false,true,false,true] : Fin 4 → Bool) i)
    (hpin : torusFirstStepModeCoordinates (dst 0).2 = 0) (i : Fin 4) :
    let p j := torusFirstStepModeCoordinates (src j).1
    let x j := torusFirstStepModeCoordinates (dst j).2
    torusFirstStepModeCoordinates
      (if (src i).2 then (dst i).2 - (src i).1 else (src i).1 - (dst i).2) =
      (![p 0, x 1-p 1, p 2-x 2, x 3-p 3] : Fin 4 → Pt) i := by
  intro p x
  rw [hcolour i]
  fin_cases i
  · change torusFirstStepModeCoordinates ((src 0).1 - (dst 0).2) = p 0
    rw [map_sub, hpin, sub_zero]
  · exact map_sub _ _ _
  · exact map_sub _ _ _
  · exact map_sub _ _ _

/-- At the independent plane address the colour-ordered displacements
are exactly those of the pinned convolution. Reindexing keeps the
original UV primitive and residual history. -/
theorem physicalT3_planeUnaryUVLength_eq_pinned
    {d : ℕ} (sites : ℕ ≃ HexCoord) (P : TorusFirstTreesPlanarInput)
    (h : PhysicalFieldBarePlanarHistory (fun _ : Fin 1 => P) d) :
    let label := firstTreeInputSlotLabel (vacuumBarePlanarWords (fun _ : Fin 1 => P))
    let role := firstTreeChoiceRole (fun i => !(label i).2) h.1.val
    ∀ e : Fin 4 ≃ Fin (firstTreeRoleCount role .external),
      let src i := label (firstTreeRoleExternalSlot role h.1.property (e i))
      let dst i := firstTreeWindowOutput sites d (h.2.2.2 (e i))
      let p i := torusFirstStepModeCoordinates (src i).1
      let x i := torusFirstStepModeCoordinates (dst i).2
      (∀ i, (src i).2 = (![false,true,false,true] : Fin 4 → Bool) i) →
      x 0 = 0 →
      physicalT3UnaryPlaneUVLength sites (fun _ => P) h =
        vacuumInputConnectingLength P +
          ∑ i, firstIntegrationLatticeLength
            ((![p 0, x 1-p 1, p 2-x 2, x 3-p 3] : Fin 4 → Pt) i) := by
  intro label role e src dst p x hcolour hpin
  let line (i : Fin (firstTreeRoleCount role .external)) :=
    let a := label (firstTreeRoleExternalSlot role h.1.property i)
    let z := (firstTreeWindowOutput sites d (h.2.2.2 i)).2
    firstIntegrationLatticeLength (torusFirstStepModeCoordinates (if a.2 then z - a.1 else a.1 - z))
  change vacuumInputConnectingLength P + (∑ i, line i) = _
  rw [← e.sum_comp line]
  apply congrArg (vacuumInputConnectingLength P + ·)
  apply Finset.sum_congr rfl
  intro i _
  change firstIntegrationLatticeLength (torusFirstStepModeCoordinates
    (if (src i).2 then (dst i).2 - (src i).1 else (src i).1 - (dst i).2)) = _
  exact congrArg firstIntegrationLatticeLength
    (uvUnaryPlaneWindow_displacement_eq_pinned src dst hcolour hpin i)

/-- The positive field balance on the same four plane slots cancels
exactly, so the long-plane convolution needs the four kernel masses and
no additional powers of the UV scale. -/
theorem uvUnaryPlaneWindow_balance_prod
    {I : Type*} [Fintype I] (e : Fin 4 ≃ I) (colour : I → Bool)
    (hcolour : ∀ i, colour (e i) = (![false,true,false,true] : Fin 4 → Bool) i)
    {u : ℂ} (hu : u ≠ 0) :
    (∏ i, if colour i then ‖u⁻¹‖ else ‖u‖) = 1 := by
  rw [← Equiv.prod_comp e]
  simp only [hcolour, Fin.prod_univ_four]
  change ‖u‖ * ‖u⁻¹‖ * ‖u‖ * ‖u⁻¹‖ = 1
  rw [norm_inv]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu)]

end TiltedIsing.Impl.RG.Packet3
