-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeJointInput
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionJointMemberLongNativeAggregate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8P3
import Mathlib.Tactic

/-! # Long-native joint-member mass in the S-8 after-floor form -/

public section

open Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal NNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The joint-member positive-order native row is the same field as the physical row. -/
theorem uvSectionS8JointMemberRowsOfDatum_longNative_eq_physicalRowsOfDatum
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ} {Nseed : ℕ}
    {H floorRate Cd cd Y planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude
      planeBudgetCap : ℝ}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (t : Window) (k : ℕ) (j : FiniteVolumeJetIndex Γ[d.toPhysicalDatum.T]) :
    (uvSectionS8JointMemberRowsOfDatum d.toPhysicalDatum (Classical.decPred _)).longNative
        t (k + 1) j =
      (uvSectionS8PhysicalRowsOfDatum d.toPhysicalDatum).longNative t (k + 1) j := by
  calc
    _ = uvSectionS8PhysicalLongNativeRowAt d.toPhysicalDatum t k j :=
      uvSectionS8JointMemberRowsOfDatum_longNative_eq_historySum
        d (Classical.decPred _) t k j
    _ = uvSectionS8PhysicalRowsAt d.toPhysicalDatum t (k + 1) j 1 :=
      (uvSectionS8PhysicalRowsAt_longNative_eq_historySum d.toPhysicalDatum t k j).symm
    _ = (uvSectionS8PhysicalRowsOfDatum d.toPhysicalDatum).longNative t (k + 1) j := rfl

/-- Component one agrees on the selected joint-member rows and the physical rows. -/
theorem uvSectionS8JointMemberComponent_one_eq_physicalComponent_one
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ} {Nseed : ℕ}
    {H floorRate Cd cd Y planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude
      planeBudgetCap : ℝ}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (t : Window) (k : ℕ) (j : FiniteVolumeJetIndex Γ[d.toPhysicalDatum.T]) :
    uvSectionS8Component
        (uvSectionS8JointMemberRowsOfDatum d.toPhysicalDatum (Classical.decPred _))
        1 t k j =
      uvSectionS8Component (uvSectionS8PhysicalRowsOfDatum d.toPhysicalDatum) 1 t k j := by
  by_cases hk : k = 0
  · simp [uvSectionS8Component, hk]
  by_cases heven : Even (j.1 + 2)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hk0 : n + 1 ≠ 0 := by omega
    simp only [uvSectionS8Component, if_neg hk0, if_pos heven, uvSectionS8RawComponent]
    exact uvSectionS8JointMemberRowsOfDatum_longNative_eq_physicalRowsOfDatum d t n j
  · simp [uvSectionS8Component, hk, heven]

/-- The physical long-native input transfers to component one of the joint-member rows. -/
theorem uvSectionS8LongNativeInput_of_jointMemberPhysicalRows
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (Nseed : ℕ) (rate budget : ℝ)
    (hInput : LongNativeInput S.P
      (fun β (d : UVSectionS8JointMemberDatum F S.P β Nseed S.H.val S.floorRate.val
        S.Cd.val S.cd.val S.Y S.κ.val S.κ.val S.decay.val S.ρ S.radius.val S.amp.val S.cm.val) =>
        d.toPhysicalDatum.T)
      (fun β (d : UVSectionS8JointMemberDatum F S.P β Nseed S.H.val S.floorRate.val
        S.Cd.val S.cd.val S.Y S.κ.val S.κ.val S.decay.val S.ρ S.radius.val S.amp.val S.cm.val) =>
        uvSectionS8PhysicalRowsOfDatum d.toPhysicalDatum)
      S.κ S.ρ S.Cd S.cd rate budget) :
    LongNativeInput S.P
      (fun β (d : UVSectionS8JointMemberDatum F S.P β Nseed S.H.val S.floorRate.val
        S.Cd.val S.cd.val S.Y S.κ.val S.κ.val S.decay.val S.ρ S.radius.val S.amp.val S.cm.val) =>
        d.toPhysicalDatum.T)
      (fun β (d : UVSectionS8JointMemberDatum F S.P β Nseed S.H.val S.floorRate.val
        S.Cd.val S.cd.val S.Y S.κ.val S.κ.val S.decay.val S.ρ S.radius.val S.amp.val S.cm.val) =>
        uvSectionS8JointMemberRowsOfDatum d.toPhysicalDatum (Classical.decPred _))
      S.κ S.ρ S.Cd S.cd rate budget := by
  dsimp only [LongNativeInput, Input, uvSectionS8MassAt] at hInput ⊢
  filter_upwards [hInput] with β hβ
  intro d I
  filter_upwards [hβ d I] with t ht
  simpa only [uvSectionS8JointMemberComponent_one_eq_physicalComponent_one] using ht

/-- Component one's fixed-seed input is a special case of the after-floor input. -/
theorem uvSectionS8LongNativeInputAfterFloor_of_input
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (N : ℕ) (rate budget : ℝ)
    (hInput : Input S.P (fun β (x : S8ReceiverTuple S N β) => x.p.T)
      (fun β (x : S8ReceiverTuple S N β) => x.rows S) S.κ S.ρ S.Cd S.cd rate 1 budget) :
    S8LongNativeInputAfterFloor S N rate budget := by
  unfold S8LongNativeInputAfterFloor
  filter_upwards [hInput] with β hCap
  intro _hβ
  refine ⟨N, ?_⟩
  rw [max_self]
  exact hCap

/-- The all-orders carrier mass on the base seed gives component one of the
selected joint-member rows, in the after-floor form consumed by the S-8 entry. -/
theorem uvSectionS8LongNativeInputAfterFloor_of_jointMember_allOrdersCarrierMass
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (N : ℕ) (a : ℝ) (budget : ℝ≥0)
    (hCarrierMass : ∀ᶠ β : ℝ in Filter.atTop,
      ∀ d : UVSectionS8JointMemberDatum F S.P β N S.H.val S.floorRate.val
        S.Cd.val S.cd.val S.Y S.κ.val S.κ.val S.decay.val S.ρ S.radius.val
        S.amp.val S.cm.val,
      ∀ᶠ t in 𝓕,
        (∑' k : ℕ, ∑' j : FiniteVolumeJetIndex Γ[d.toPhysicalDatum.T],
          ENNReal.ofReal
            (finiteVolumeJetChartWeight Γ[d.toPhysicalDatum.T] S.κ.val S.ρ
              (S.s.val / 2) j *
              ‖uvSectionS8AllOrdersCarrierAt d.toPhysicalDatum t k j‖)) ≤
          ENNReal.ofReal ((budget : ℝ) * coefficientRgMovingScale S.Cd.val S.cd.val β *
            Real.exp (-(a / (2 * Real.sqrt (24 * S.H.val))) *
              Real.sqrt (d.toPhysicalDatum.T.scale * (S.s.val / 2))))) :
    S8LongNativeInputAfterFloor S N
      (a / (2 * Real.sqrt (24 * S.H.val))) budget := by
  have hJoint := uvSectionS8LongNativeInput_of_jointMember_allOrdersCarrierMass
    (F := F) (P := S.P) (Nseed := N) (H := S.H.val)
    (floorRate := S.floorRate.val) (Cd := S.Cd.val) (cd := S.cd.val) (Y := S.Y)
    (planeExponent := S.κ.val) (planeSpace := S.κ.val) (planeDecay := S.decay.val)
    (planeρ := S.ρ) (planeRadius := S.radius.val) (planeAmplitude := S.amp.val)
    (planeBudgetCap := S.cm.val) (κ := S.κ.val) (ρ := S.ρ) (a := a)
    (budget := (budget : ℝ)) (hρ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) S.rho)
    (hCd := S.Cd.property.le) (hbudget := budget.property) hCarrierMass
  have hJointRows := uvSectionS8LongNativeInput_of_jointMemberPhysicalRows S N
    (a / (2 * Real.sqrt (24 * S.H.val))) (budget : ℝ) hJoint
  have hCap := s8Input_of_jointMember S N (component := (1 : Fin 6)) hJointRows
  exact uvSectionS8LongNativeInputAfterFloor_of_input S N
    (a / (2 * Real.sqrt (24 * S.H.val))) (budget : ℝ) hCap

end TiltedIsing.Impl.RG.Packet3
