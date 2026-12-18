-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientUVSeed

/-! # Grouping the original UV atoms by their primitive BBF history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer PhysicalT3Successor

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- Exchange the Fourier assignment of a native outer history. Its
primitive tuple, ordered slots, balanced mask and BBF history are
unchanged. -/
@[expose] noncomputable def PhysicalTorusOuterHistory.withModeAssignment
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k a b : ℕ}
    (h : PhysicalTorusOuterHistory J k a)
    (u : Fin (physicalT3OuterEmittedDegree h) → Fin (2 * b)) :
    PhysicalTorusOuterHistory J k b :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, u⟩

/-- Group the actual finite UV atom by its original BBF history with
the mode assignment collected in the fibre. The primitive history is
represented using its unique zero assignment. The input membership,
ordered source allocation and ordered receiving site assignment are
retained in the inverse map. -/
@[expose] noncomputable def physicalT3UVPreparedAtomModeEquiv
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T)
    (inputs : Finset (TorusFirstTreesInput T J[T,E]))
    (k m : ℕ) (v : QuotientWord T) :
    let H := {h : PhysicalTorusOuterHistory J[T,E] (k + 1) 1 //
      (∀ i, h.1 i ∈ inputs) ∧ h.2.2.2.2 = fun _ => 0}
    let B := Σ h : H, (Fin m → Fin (k + 1)) × (Fin (physicalT3OuterEmittedDegree h.val) → Q[T])
    UVPreparedAtomAtOrder G inputs k m v ≃
      Σ b : B, {u : Fin (physicalT3OuterEmittedDegree b.1.val) → Fin (2 * G.modes) //
        v.1 ≠ 0 ∧ physicalT3OuterSiteWord G (b.1.val.withModeAssignment u) b.2.2 = v} := by
  intro H B
  refine {
    toFun := fun a =>
      ⟨⟨⟨a.val.1.val.withModeAssignment (fun _ => 0), a.val.1.property, rfl⟩, a.val.2⟩,
        ⟨a.val.1.val.2.2.2.2, a.property⟩⟩
    invFun := fun a =>
      ⟨⟨⟨a.1.1.val.withModeAssignment a.2.val, a.1.1.property.1⟩, a.1.2⟩, a.2.property⟩
    left_inv := ?_
    right_inv := ?_ }
  · rintro ⟨⟨⟨⟨p, c, F, b, u⟩, hp⟩, owner, x⟩, hv⟩
    rfl
  · rintro ⟨⟨⟨⟨p, c, F, b, u⟩, hp, hu⟩, owner, x⟩, t, ht⟩
    change u = (fun _ => 0) at hu
    subst u
    rfl

end TiltedIsing.Impl.RG.Packet3

