-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeImageAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterAllocatedSiteMass
import Mathlib.Tactic

/-! # The signed empty-word factor of a joint UV image history -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- At zero source the emission of one mode-assigned history is its
original empty-word BBF factor times the signed joint outgoing test. -/
theorem uvJointEmission_zero_eq_nativeFactor
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) {images : Fin (2 * d) → Finset Γ[T]}
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {E : Finset CoefficientRgEdge} {k : ℕ}
    (h : PhysicalTorusOuterHistory J[T,E] k 1)
    (u : Fin (physicalT3OuterEmittedDegree h) → Fin (2 * G.modes))
    (W : Finset (Fin (physicalT3OuterEmittedDegree h) → UVOutgoingImageAddress images)) :
    uvJointEmission D β ξ hT cut G S O r out o C (h.withModeAssignment u) W 0 =
      physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C (Fin.elim0 : Fin 0 → E) h Fin.elim0 *
        uvJointOutgoingTest G S O cut r out 0 o (uvEmittingLabel h) u W := by
  have hem := uvJointEmission_readout_eq_allocatedSum D β ξ hT cut G S O r out o C
    (h.withModeAssignment u) W (Fin.elim0 : Fin 0 → E)
  simp only [coefficientRgSourceTaylorReadout, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    iteratedFDeriv_zero_apply, Fintype.sum_unique, uvAllocatedImageWeight] at hem
  let B := physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
    (Fin.elim0 : Fin 0 → E) h Fin.elim0
  let f (a : Fin (physicalT3OuterEmittedDegree h) → UVOutgoingImageAddress images) :=
    ∏ i, uvRetainedImageEntry G S O cut r out 0 o (uvEmittingLabel h i) (u i) (a i)
  calc
    _ = ∑ a ∈ W, B * f a := hem
    _ = B * ∑ a ∈ W, f a := (Finset.mul_sum W f B).symm
    _ = _ := congrArg (B * ·)
      (uvJointOutgoingTest_eq_sum_entries G S O cut r out 0 o (uvEmittingLabel h) u W).symm

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
