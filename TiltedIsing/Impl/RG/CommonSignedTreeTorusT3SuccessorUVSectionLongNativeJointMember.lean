-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyJointMember
import Mathlib.Tactic

/-! # All-orders long-native mass on the selected joint-member domain -/

public section

open Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

/-- The permutation and gauge expression on the all-orders carrier for one selected physical
datum. -/
@[expose] noncomputable def uvSectionS8AllOrdersCarrierAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) : ℂ :=
  (∑ σ : Equiv.Perm (Fin (j.1 + 2)), (σ.sign : ℂ) *
    uvLongWindowGen F β d.ξ d.hT d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
      d.receivingRadius k (uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t))
      (fun h => uvSectionFieldLength F d.hT 0 σ h) (vacuumTreeSystole d.T / 4)
      (j.1 + 2) (j.2.1 ∘ σ)
      (((Fin.cons (0 : Q[d.T]) j.2.2 : Fin (j.1 + 2) → Q[d.T]) ∘ σ))) *
    (∏ i : Fin (j.1 + 1), finiteVolumeBBFLegGauge Γ[d.T]
      (d.G.flavorTwist (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))))
      (j.2.1 i.succ).1 (j.2.2 i))⁻¹

/-- The physical section row is the all-orders permutation carrier, including the nonroot gauge
product and the `σ.symm 0` length cut. -/
theorem uvSectionS8PhysicalLongNativeRowAt_eq_allOrdersCarrierAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) :
    uvSectionS8PhysicalLongNativeRowAt d t k j =
      uvSectionS8AllOrdersCarrierAt d t k j := by
  simpa only [uvSectionS8AllOrdersCarrierAt] using
    uvSectionS8PhysicalLongNativeRowAt_eq_allOrdersCarrier d t k j

/-- The all-orders carrier estimate transfers to the physical long-native row mass on each datum
of the fixed pressure and scale domain. This is the `hMass` consumed by
`uvSectionS8LongNativeInput_of_uniform_carrierMass`. -/
theorem uvSectionS8PhysicalLongNativeMass_of_jointMember_allOrdersCarrierMass
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (F : Family) (P : VacuumPacketOneMember W support s b)
    (Nseed : ℕ) (H floorRate Cd cd Y planeExponent planeSpace planeDecay planeρ planeRadius
      planeAmplitude planeBudgetCap κ ρ a budget : ℝ)
    (hCarrierMass : ∀ᶠ β : ℝ in Filter.atTop,
      ∀ d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent
        planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap,
      ∀ᶠ t in 𝓕,
        (∑' k : ℕ, ∑' j : FiniteVolumeJetIndex Γ[d.toPhysicalDatum.T],
          ENNReal.ofReal
            (finiteVolumeJetChartWeight Γ[d.toPhysicalDatum.T] κ ρ (s.val / 2) j *
              ‖uvSectionS8AllOrdersCarrierAt d.toPhysicalDatum t k j‖)) ≤
          ENNReal.ofReal (budget * coefficientRgMovingScale Cd cd β *
            Real.exp (-(a / (2 * Real.sqrt (24 * H))) *
              Real.sqrt (d.toPhysicalDatum.T.scale * (s.val / 2))))) :
    ∀ᶠ β : ℝ in Filter.atTop,
      ∀ d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent
        planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap,
      ∀ᶠ t in 𝓕,
        (∑' p : ℕ × FiniteVolumeJetIndex Γ[d.toPhysicalDatum.T],
          ENNReal.ofReal
            (finiteVolumeJetChartWeight Γ[d.toPhysicalDatum.T] κ ρ (s.val / 2) p.2 *
              ‖uvSectionS8PhysicalLongNativeRowAt d.toPhysicalDatum t p.1 p.2‖)) ≤
          ENNReal.ofReal (budget * coefficientRgMovingScale Cd cd β *
            Real.exp (-(a / (2 * Real.sqrt (24 * H))) *
              Real.sqrt (d.toPhysicalDatum.T.scale * (s.val / 2)))) := by
  filter_upwards [hCarrierMass] with β hβ
  intro d
  filter_upwards [hβ d] with t ht
  rw [ENNReal.tsum_prod']
  simpa only [uvSectionS8PhysicalLongNativeRowAt_eq_allOrdersCarrierAt] using ht

end TiltedIsing.Impl.RG.Packet3
