-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalCircleCoreEquations
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterAllocatedSiteMass

/-! # Dimension-generic allocated BBF equation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

/-- The allocated torus BBF readout equation before specializing the
matrix equivalence. Its source dimension `n` is independent of the torus
quotient cardinality. -/
theorem physicalT3OuterAllocatedBBFFactor_eq_outerBBFProduct_of_reindex
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) {n : ℕ}
    (e : Fin n ≃ Fin (Fintype.card (HexCoord ⧸
      rgPeriodLattice (RGTorusShape.basis T))))
    (C : Matrix (Fin n) (Fin n) ℂ)
    {E : Finset CoefficientRgEdge} {k m d : ℕ} (w : Fin m → E)
    (h : PhysicalTorusOuterHistory
      (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k d)
    (owner : Fin m → Fin k) :
    let word := physicalTorusOuterWords h.1
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role h.2.1.property)
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
    let v := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
    let alloc i := sourceDirectionalDerivative
      (sourceAllocatedDirections owner (fun j => Pi.single (w j) 1) i)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut y
        (torusFirstStepProjectSources T E X) (h.1 i)) 0
    let hist := h.2.2.2.1.val
    physicalT3OuterAllocatedBBFFactor D β ξ hT cut y
        (principalCircleMatrixTransport e C) w h owner =
      outerBBFProduct h.2.2.1.val f.blackVertex f.whiteVertex hist
        ((m.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ * f.wickSign *
          (contractionHistorySign hist : ℂ)) alloc
        (C.submatrix (e.symm ∘ b) (e.symm ∘ v)) := by
  rfl

/-- Identity-index specialization of the allocated BBF equation. -/
theorem physicalT3OuterAllocatedBBFFactor_eq_outerBBFProduct
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸
      rgPeriodLattice (RGTorusShape.basis T))))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)))) ℂ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (w : Fin m → E)
    (h : PhysicalTorusOuterHistory
      (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k n)
    (owner : Fin m → Fin k) :
    let word := physicalTorusOuterWords h.1
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role h.2.1.property)
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
    let v := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
    let alloc i := sourceDirectionalDerivative
      (sourceAllocatedDirections owner (fun j => Pi.single (w j) 1) i)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut y
        (torusFirstStepProjectSources T E X) (h.1 i)) 0
    let hist := h.2.2.2.1.val
    physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C w h owner =
      outerBBFProduct h.2.2.1.val f.blackVertex f.whiteVertex hist
        ((m.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ * f.wickSign *
          (contractionHistorySign hist : ℂ)) alloc (C.submatrix b v) := by
  simpa only [principalCircleMatrixTransport_refl, principalCircleRefl_symm_comp] using
    (physicalT3OuterAllocatedBBFFactor_eq_outerBBFProduct_of_reindex
      D β ξ hT cut y (Equiv.refl _) C w h owner)

end TiltedIsing.Impl.RG.Packet3
