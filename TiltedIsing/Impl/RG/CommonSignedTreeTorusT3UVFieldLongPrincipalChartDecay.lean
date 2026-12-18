-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalChart
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTorusChartAbsorb
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalColdAssembly
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalDiameter
import Mathlib.Tactic

/-! # Chart absorption for the long principal image sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51 Filter PhysicalT3Successor

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Pay the diameter weight from the systole decay, retaining the full jet-degree
weight. The sum can use any joint window of connected orders and chart indices. -/
theorem uvLongPrincipal_chartSum_le_of_systoleMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    {κ ρ sc a H B : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hsc : 0 < sc) (ha : 0 ≤ a)
    (hH : F.shapeConstant ≤ H) (hshape : rgTorusShapeNorm T ≤ H)
    (hrate : κ * Real.sqrt (48 * H ^ 2) ≤ a / 2)
    (hB : 0 ≤ B) (A : Finset (ℕ × FiniteVolumeJetIndex Γ[T]))
    (mass : ℕ × FiniteVolumeJetIndex Γ[T] → ℝ) (hm : ∀ p ∈ A, 0 ≤ mass p)
    (hMass : ∑ p ∈ A, finiteVolumeJetChartWeight Γ[T] 0 ρ sc p.2 * mass p ≤
      B * Real.exp (-a * Real.sqrt (sc * (vacuumTreeSystole T / 4)))) :
    ∑ p ∈ A, finiteVolumeJetChartWeight Γ[T] κ ρ sc p.2 * mass p ≤
      B * Real.exp (-((a / 2) * Real.sqrt (1 / (24 * H))) * Real.sqrt ((T.scale : ℝ) * sc)) := by
  let e := Real.exp (κ * Real.sqrt (sc * (2 * H * (T.scale : ℝ))))
  have he : 0 ≤ e := Real.exp_nonneg _
  have hsum : ∑ p ∈ A, finiteVolumeJetChartWeight Γ[T] κ ρ sc p.2 * mass p ≤
      e * ∑ p ∈ A, finiteVolumeJetChartWeight Γ[T] 0 ρ sc p.2 * mass p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hw : finiteVolumeJetChartWeight Γ[T] κ ρ sc p.2 =
        finiteVolumeJetChartWeight Γ[T] 0 ρ sc p.2 *
          Real.exp (κ * Real.sqrt (sc * finiteVolumeJetDiameter Γ[T]
            (Fin.cons 0 p.2.2.2))) := by
      simp only [finiteVolumeJetChartWeight, zero_mul, Real.exp_zero, mul_one, mul_assoc]
    rw [hw]
    calc
      _ ≤ (finiteVolumeJetChartWeight Γ[T] 0 ρ sc p.2 * e) * mass p := by
        gcongr
        · exact hm p hp
        · exact (finiteVolumeJetChartWeight_pos Γ[T] 0 ρ sc hρ hsc p.2).le
        · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
            (uvPlaneTorusDiameterBound_two H hshape _) hsc.le)) hκ)
      _ = _ := by ring
  have habsorb : e * Real.exp (-a * Real.sqrt (sc * (vacuumTreeSystole T / 4))) ≤
      Real.exp (-(a / 2) * Real.sqrt (sc * (vacuumTreeSystole T / 4))) := by
    simpa only [e, neg_mul] using uvChartExponent_absorb_torus (lt_of_lt_of_le F.shapeConstant_pos hH)
      hκ hsc.le le_rfl (vacuumTreeSystole_quarter_ge F hT hH) hrate
  calc
    _ ≤ e * (B * Real.exp (-a * Real.sqrt (sc * (vacuumTreeSystole T / 4)))) :=
      hsum.trans (mul_le_mul_of_nonneg_left hMass he)
    _ = B * (e * Real.exp (-a * Real.sqrt (sc * (vacuumTreeSystole T / 4)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (habsorb.trans (uvPlaneExit_exp_le_rate F hT hH hsc.le ha)) hB

end TiltedIsing.Impl.RG.Packet3
