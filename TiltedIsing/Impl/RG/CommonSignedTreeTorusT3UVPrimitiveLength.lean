-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientUVSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBareLineMass

/-! # The primitive connecting trees on the original T3 UV histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge
open PhysicalT3Successor

local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- A primitive torus atom with a nonzero multiplier has the exact
source incidence needed for the regular lift. This tests the native
allocated slots, including repeated directions with the same orbit. -/
theorem uvPreparedAtomWeightAtOrder_eq_zero_of_not_incident
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (G : CoefficientRgSampledPhysicalGrid T)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin m → E)
    (inputs : Finset (TorusFirstTreesInput T J[T,E]))
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ]
      GeneratorSpace G.modes)
    (k : ℕ) (v : QuotientWord T)
    (b : UVPreparedAtomAtOrder (E := E) G inputs k m v)
    (hi : ¬ VacuumTorusAllocationIncident w b.val.2.1 b.val.1.val.1) :
    uvPreparedAtomWeightAtOrder D β ξ hT cut y G w inputs C L k v b = 0 := by
  let h := b.val.1.val
  let owner := b.val.2.1
  let amp i := sourceDirectionalDerivative
    (sourceAllocatedDirections owner (fun j => Pi.single (w j) 1) i)
    (fun X => physicalTorusOuterAmplitude D β ξ hT cut y (torusFirstStepProjectSources T E X)
      (h.1 i)) 0
  have hzero : (∏ i, amp i) = 0 :=
    physicalVacuumAllocatedAmplitudes_eq_zero_of_not_incident D β ξ hT cut y w owner h.1 hi
  have hfactor (a b c : ℂ) : a * (∏ i, amp i) * b * c = 0 := by
    rw [hzero, mul_zero, zero_mul, zero_mul]
  have houter : physicalT3OuterAllocatedAmplitude D β ξ hT cut y C w L h owner = 0 := by
    unfold physicalT3OuterAllocatedAmplitude outerBBFProduct
    exact hfactor _ _ _
  have hweight (a b : ℂ) : a * (physicalT3OuterAllocatedAmplitude D β ξ hT cut y C w L h owner * b) = 0 := by
    rw [houter, zero_mul, mul_zero]
  exact hweight _ _

/-- The primitive length of an incident torus atom with a pinned source
is computed from the same tuple, allocation and selected Wick history.
Regular tuples contribute the internal connecting trees and their
shortest selected lines. An exceptional tuple retains its native atom
with no regular length. The later receiving geometry is a separate
contribution. -/
@[expose] noncomputable def physicalT3UVAtomPrimitiveLength
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    {E : Finset CoefficientRgEdge} {m k : ℕ} (w : Fin (m + 1) → E)
    {inputs : Finset (TorusFirstTreesInput T J[T,E])} {v : QuotientWord T}
    (b : UVPreparedAtomAtOrder (E := E) G inputs k (m + 1) v)
    (hi : VacuumTorusAllocationIncident w b.val.2.1 b.val.1.val.1) : Option ℝ :=
  if hr : VacuumRegularInputs D b.val.1.val.1 then
    let a : PhysicalFieldRegularAllocatedHistory D T w k G.modes :=
      ⟨b.val.2.1, ⟨b.val.1.val.1, hr, hi⟩, b.val.1.val.2⟩
    some (a.treeLength hT (a.shortestLift hT))
  else none

/-- An incident atom has missing primitive length exactly when its
original tuple has a first exceptional endpoint. -/
theorem physicalT3UVAtomPrimitiveLength_eq_none_iff
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    {E : Finset CoefficientRgEdge} {m k : ℕ} (w : Fin (m + 1) → E)
    {inputs : Finset (TorusFirstTreesInput T J[T,E])} {v : QuotientWord T}
    (b : UVPreparedAtomAtOrder (E := E) G inputs k (m + 1) v)
    (hi : VacuumTorusAllocationIncident w b.val.2.1 b.val.1.val.1) :
    physicalT3UVAtomPrimitiveLength hT G w b hi = none ↔
      Nonempty (VacuumFirstExceptionalEndpoint D b.val.1.val.1) := by
  unfold physicalT3UVAtomPrimitiveLength
  by_cases hr : VacuumRegularInputs D b.val.1.val.1
  · rw [dite_eq_left hr]
    refine iff_of_false (Option.some_ne_none _) ?_
    rintro ⟨⟨j, ⟨P, hP, hLarge⟩, _⟩⟩
    exact not_lt_of_ge hLarge (hr j P hP)
  · rw [dite_eq_right hr]
    exact iff_of_true rfl (vacuumFirstExceptionalEndpoint_nonempty_unique D _ hr).1

/-- The primitive planar tree length on a donor outer occurrence.
This uses the original plane endpoints and the actual selected fast
slots, before any comparison with a quotient lift. -/
@[expose] noncomputable def physicalT3PlaneOuterPrimitiveLength {r n : ℕ}
    (P : Fin (r + 1) → TorusFirstTreesPlanarInput) (h : PhysicalFieldBarePlanarHistory P n) : ℝ :=
  (∑ i, vacuumInputConnectingLength (P i)) + physicalFieldBarePlanarLineLength P h

/-- All primitive contributions to the planar length are nonnegative. -/
theorem physicalT3PlaneOuterPrimitiveLength_nonneg {r n : ℕ}
    (P : Fin (r + 1) → TorusFirstTreesPlanarInput) (h : PhysicalFieldBarePlanarHistory P n) :
    0 ≤ physicalT3PlaneOuterPrimitiveLength P h :=
  add_nonneg (Finset.sum_nonneg fun i _ => vacuumInputConnectingLength_nonneg (P i))
    (physicalFieldBarePlanarLineLength_nonneg P h)

end TiltedIsing.Impl.RG.Packet3

