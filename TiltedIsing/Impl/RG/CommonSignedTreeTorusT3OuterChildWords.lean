-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterChildCutoff
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterWinding
import TiltedIsing.Impl.RG.TorusFirstStepImageBBFCoordinates
import Mathlib.Tactic

/-! # Ordered exterior words from the allocated UV histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

/-- The original UV occurrence that emits an output slot, before its
Fourier assignment is read. The address retains the input owner even
when two primitive occurrences project to the same quotient site. -/
@[expose] noncomputable def physicalT3OuterRetainedOccurrence
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ}
    (h : PhysicalTorusOuterHistory J k n) :
    let word := physicalTorusOuterWords h.1
    let role := firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel word j).2 != 0) h.2.1.val
    Fin (firstTreeRoleCount role .external) → FirstTreeInputSlot word :=
  firstTreeInputSlotEnum _ ∘ firstTreeRoleExternalSlot _ h.2.1.property

/-- The original Fourier assignment of a UV history, listed in the
order of the retained occurrences of its balanced choice. -/
@[expose] noncomputable def physicalT3OuterEmittedWord
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ}
    (h : PhysicalTorusOuterHistory J k n) : Algebra n :=
  ExteriorAlgebra.ιMulti ℂ _ fun j => Pi.single (h.2.2.2.2 j) 1

/-- The existing allocated UV multiplier before applying the exterior
coordinate. The original history fixes the assignment, contraction
sign, selected lines and grouped residual determinant. -/
@[expose] noncomputable def physicalT3OuterAllocatedAmplitude
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (w : Fin m → E)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace n)
    (h : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k n)
    (owner : Fin m → Fin k) : ℂ :=
  let word := physicalTorusOuterWords h.1
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role h.2.1.property)
  let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
  let v := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
  let ext := L ∘ physicalTorusOuterWordVector ∘ label ∘ firstTreeRoleExternalSlot role h.2.1.property
  let alloc i := sourceDirectionalDerivative
    (sourceAllocatedDirections owner (fun j => Pi.single (w j) 1) i)
    (fun X => physicalTorusOuterAmplitude D β ξ hT cut y
      (torusFirstStepProjectSources T E X) (h.1 i)) 0
  let hist := h.2.2.2.1.val
  let P := h.2.2.1.val
  outerBBFProduct P f.blackVertex f.whiteVertex hist
    ((m.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ * f.wickSign *
      (contractionHistorySign hist : ℂ) * ∏ j, ext j (h.2.2.2.2 j)) alloc (C.submatrix b v)

/-- This factorization is at a single history and a single allocation.
The monomial coordinate is evaluated after the signed multiplier. -/
theorem physicalT3AllocatedCutoffRow_eq_emittedWord
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (w : Fin m → E)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace n)
    (I : Finset (Fin (2 * n)))
    (h : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k n)
    (owner : Fin m → Fin k) :
    physicalTorusFieldAllocatedCutoffRow D β ξ hT cut y C w L I h owner =
      (monomialBasis n).coord I
        (physicalT3OuterAllocatedAmplitude D β ξ hT cut y C w L h owner •
          physicalT3OuterEmittedWord h) := by
  rw [map_smul, smul_eq_mul, physicalTorusFieldAllocatedCutoffRow_eq_outerBBFProduct]
  unfold physicalTorusFieldOrderSign physicalT3OuterAllocatedAmplitude physicalT3OuterEmittedWord
    outerBBFProduct
  simp only [Function.comp_def]
  ring

/-- The independent UV coefficient at a primitive cutoff is a finite
sum of exterior words with the original history and allocation still
attached. Every quotient patch allowed by the primitive cutoff occurs. -/
theorem physicalT3OuterLogOrderAtInputs_eq_emittedWordSum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {E : Finset CoefficientRgEdge} {m n : ℕ} (w : Fin m → E)
    (inputs : Finset (TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))))
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace n)
    (k : ℕ) (I : Finset (Fin (2 * n))) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let H := {h : PhysicalTorusOuterHistory J (k + 1) n // ∀ v, h.1 v ∈ inputs}
    letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
    physicalT3PreparedInteractionReadout
        (fun X => physicalT3OuterLogOrderAtInputs F β ξ hT cut y X inputs C L (k + 1)) w I =
      (monomialBasis n).coord I (∑ h : H, ∑ owner : Fin m → Fin (k + 1),
        physicalT3OuterAllocatedAmplitude F β ξ hT cut y C w L h.val owner •
          physicalT3OuterEmittedWord h.val) := by
  intro J H
  let _ : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  rw [physicalT3OuterLogOrderAtInputs_eq_allocatedSum F β ξ hT cut y w inputs C L k I]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro owner _
  exact physicalT3AllocatedCutoffRow_eq_emittedWord F β ξ hT cut y C w L I h.val owner

end TiltedIsing.Impl.RG.Packet3

