-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionJointMemberNativeOmissionMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortCarrier

/-! # Read back the joint-member native omission row -/

public section

open Classical TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- At positive order, component four unfolds to the native pin of the selected raw omission
history window. Keeping this single component readback avoids reducing the full row builder. -/
@[simp] theorem uvSectionS8JointMemberRowsAt_nativeOmission_unfold
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) :
    uvSectionS8JointMemberRowsAt d t (k + 1) j 4 =
      uvFieldPinAlternating d.G
        (physicalNativeShellChart (movingNativeChart (P.O d.i d.y)))
        (fun n₀ (α₀ : Fin n₀ → JetLeg) (x₀ : Fin n₀ → Q[d.T]) =>
          ∑ h ∈ Finset.univ.filter (fun h : UVNativeFieldHistory d.T k =>
            (∀ v, h.val.1 v ∈ uvNativeFieldEndpointWindow d.T t.1) ∧
              ∃ v, h.val.1 v ∉ uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)),
            uvNativeFieldHistoryRow F β d.ξ d.hT d.G d.frame (P.O d.i d.y)
              d.nativeIx (P.cut d.i) d.receivingRadius h α₀ x₀) j := by
  rfl

/-- The corrected joint-member component-four row is the native pinned omission word. -/
theorem uvSectionS8JointMemberNativeOmission_rowBridge
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β)
    (keepDec : DecidablePred (fun p : TorusFirstTreesPlanarInput => UVSectionKeep F d.T 0 p))
    (t : Window) (order : ℕ) (j : FiniteVolumeJetIndex Γ[d.T]) (horder : 0 < order) :
    (uvSectionS8JointMemberRowsOfDatum d keepDec).nativeOmission t order j =
      uvFieldPinAlternating d.G
        (physicalNativeShellChart (movingNativeChart (P.O d.i d.y)))
        (uvSectionS8JointMemberNativeOmissionWords d t order) j := by
  cases order with
  | zero => omega
  | succ k =>
    change uvSectionS8JointMemberRowsAt d t (k + 1) j 4 = _
    rw [uvSectionS8JointMemberRowsAt_nativeOmission_unfold]
    congr 1
    funext n α x
    simp only [uvSectionS8JointMemberNativeOmissionWords]
    unfold uvSectionNativeOmissionRawWindow
    unfold uvSectionNativeOmissionSelectedRow
    simp

/-- The component caps give the input directly: supplies eventual ball containment,
and the component-four row bridge is discharged by the readback above. -/
theorem uvSectionS8JointMemberNativeOmissionInput_of_componentCaps
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (F : ℝ → RGAdmissible (ℝ × ℝ)) (Data : ℝ → Type*)
    (datum : ∀ β, Data β → UVSectionS8PhysicalDatum (F β) P β)
    (κ ρ Cd cd rate CLong CExceptional : ℝ) (hρ : 0 < ρ)
    (hLong : ∀ᶠ β : ℝ in Filter.atTop, ∀ entry : Data β,
      PhysicalT3UVSectionS8Mass Γ[(datum β entry).T] κ ρ (s.val / 2)
        (datum β entry).T.scale CLong rate (coefficientRgMovingScale Cd cd β)
        (fun t k j => uvFieldPinAlternating (datum β entry).G
          (physicalNativeShellChart
            (movingNativeChart (P.O (datum β entry).i (datum β entry).y)))
          (uvSectionS8JointMemberNativeOmissionLongWords (datum β entry) t k) j))
    (hExceptional : ∀ᶠ β : ℝ in Filter.atTop, ∀ entry : Data β,
      PhysicalT3UVSectionS8Mass Γ[(datum β entry).T] κ ρ (s.val / 2)
        (datum β entry).T.scale CExceptional rate (coefficientRgMovingScale Cd cd β)
        (fun t k j => uvFieldPinAlternating (datum β entry).G
          (physicalNativeShellChart
            (movingNativeChart (P.O (datum β entry).i (datum β entry).y)))
          (uvSectionS8JointMemberNativeOmissionExceptionalWords (datum β entry) t k) j)) :
    NativeOmissionInput P (fun β entry => (datum β entry).T)
      (fun β entry => uvSectionS8JointMemberRowsOfDatum (datum β entry) (Classical.decPred _))
      κ ρ Cd cd rate (CLong + CExceptional) := by
  exact uvSectionS8JointMemberNativeOmissionInput_of_componentCaps_and_eventualBallPatch
    P F Data datum κ ρ Cd cd rate CLong CExceptional hρ hLong hExceptional
    (Filter.Eventually.of_forall fun _β entry =>
      uvSectionS8WindowPatch_eventually_contains_ball (T := (datum _β entry).T))
    (fun β entry t k j hk _he =>
      uvSectionS8JointMemberNativeOmission_rowBridge (datum β entry)
        (Classical.decPred _) t k j hk)

end TiltedIsing.Impl.RG.Packet3
