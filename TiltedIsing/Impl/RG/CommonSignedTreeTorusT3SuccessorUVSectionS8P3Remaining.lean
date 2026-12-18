-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8P3
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Readback
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalJointMemberInput

/-! # With readback and retained exceptional mass supplied -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal NNReal Topology

local instance s8P3RemainingOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "Pos" => {x : ℝ // 0 < x}
local notation "Rows₈[" sel "," n "]" =>
  (fun β (x : S8ReceiverTuple sel n β) => S8ReceiverTuple.rows sel x)
local notation "T₈[" sel "," n "]" =>
  (fun β (x : S8ReceiverTuple sel n β) => S8SelectorPoint.T (S8ReceiverTuple.p x))

variable {F : Family} {W : CoefficientRgCompactLiquidWeightSet}

/-- On the selected receiver with positive-even readback from the outer inputs
and zero retained exceptional budget on the same receiving tuples. -/
theorem physicalT3_nativeZeroSource_on_s8Selection_of_remainingSectionCaps
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (S : S8Selection F W) (Nseed : ℕ) (principalBudget : ℝ≥0) (principalRate : Pos)
    (C : ℝ) (hC : 0 ≤ C) (hMatch : S8SelectedCausalMatch S C)
    (hComparison : ∃ lo I c₁ cΓ : ℝ, 0 < lo ∧ 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
      S8SelectedNativeComparison S lo I c₁ cΓ)
    (hPrincipal : LongPrincipalInput S.P T₈[S,Nseed] Rows₈[S,Nseed]
      S.κ S.ρ S.Cd S.cd principalRate principalBudget)
    (hReceivers : S8NativeSectionReceiver S Nseed)
    (budgets : Fin 6 → ℝ≥0) (rates : Fin 6 → Pos)
    (Buv : ℝ) :
    let B := s8ComponentBudget S (Function.update budgets 2 principalBudget)
    let rates' := Function.update rates 2 principalRate
    let R := s8ComponentRate S rates'
    ShortInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd (R 0) (B 0) →
    S8LongNativeInputAfterFloor S Nseed (R 1) (B 1) →
    S8NativeOmissionInputAfterFloor S Nseed (R 4) (B 4) →
    (∑ l, B l) < Buv →
    ∃ (lo I c₁ cΓ Cdet A U g Cr Cu Cq K L : ℝ), 0 < lo ∧ 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
      0 < Cdet ∧ 0 ≤ A ∧ 0 < U ∧ 0 < g ∧ U ≤ min (g/2) (g^2/8) ∧
      0 < Cr ∧ 0 < Cu ∧ 0 ≤ Cq ∧ 0 ≤ K ∧ 0 ≤ L ∧
    ∀ᶠ β : ℝ in atTop,
    ∀ (hβ : β ∈ (F.D.slice β).betaRange), ∃ N₀ : ℕ, Nseed ≤ N₀ ∧
    ∀ (ξ : F.K) (i : W.weights) (sites : ℕ ≃ HexCoord),
    ∃ (y : DressedSourceParameter S.s.val S.b) (hw : S8MarkedAt hβ ξ i y sites),
      ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
      S8NativeMatchedAt hβ ξ i y sites hw C criticalHistoryExponent ∧
      S8NativeComparisonAt S hβ ξ i y sites hw lo I c₁ cΓ Cdet A U g Cr Cu Cq K L N₀ := by
  intro B rates' R hShort hLong hOmission hCB
  have hExceptional :
      ExceptionalInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd (R 3) (B 3) := by
    have hB3 : B 3 = 0 := by simp [B, s8ComponentBudget]
    rw [hB3]
    exact physicalT3_uvSectionS8_jointMemberExceptionalInput_zero
      (F := fun β => F.D.slice β) S.P (S8ReceiverTuple S Nseed)
      (fun _ x => (s8DatumOfTuple S x).toPhysicalDatum)
      (fun _ _ => Classical.decPred _) S.κ S.ρ S.Cd S.cd (R 3)
  exact physicalT3_nativeZeroSource_on_s8Selection_of_sectionCaps
    S Nseed principalBudget principalRate C hC hMatch hComparison hPrincipal hReceivers
    budgets rates Buv (s8PositiveEvenReadback_of_outerInputs hL hP S Nseed)
    hShort hLong hExceptional hOmission hCB

end TiltedIsing.Impl.RG.Packet3
