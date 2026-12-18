-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedReceiverMark
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedCosetSum
import Mathlib.Tactic

/-! # The selected white receiver at the emitter rate -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge Transfer Weak51
open TiltedIsing.Impl.RG

local notation "Pt" => ℤ × ℤ

/-- A product-norm weighted plane kernel mass transfers to its twisted quotient periodization.
The Euclidean quotient distance costs the factor `2^(1/4)` in the rate conversion. -/
theorem uvKernelCosetSum_twist_weightedMass_le_of_jetWeight
    {T : RGTorusShape} (τ : AddChar Pt ℂ) (hτ : ∀ z, ‖τ z‖ = 1)
    {a κ sc : ℝ} (ha : 0 ≤ a) (hsc : 0 ≤ sc)
    (hrate : a * Real.sqrt (Real.sqrt 2) ≤ κ) (f : Pt → ℂ)
    (hf : Summable (fun z : Pt => jetKernelOneStepLineWeight κ sc z * ‖f z‖)) :
    (∑ q : Pt ⧸ torusFirstStepModePeriodLattice T,
      Real.exp ((a * Real.sqrt sc) * Real.sqrt
        (infraredTorusDistance (torusFirstStepModePeriodLattice T) q)) *
        ‖uvKernelCosetSum (torusFirstStepModePeriodLattice T)
          (uvKernelTwist τ f) q‖) ≤
      ∑' z : Pt, jetKernelOneStepLineWeight κ sc z * ‖f z‖ := by
  have hweight (z : Pt) : firstIntegrationSpatialWeight (a * Real.sqrt sc) z ≤
      jetKernelOneStepLineWeight κ sc z := by
    unfold firstIntegrationSpatialWeight jetKernelOneStepLineWeight
    rw [Real.sqrt_mul hsc]
    apply Real.exp_le_exp.mpr
    have hdist := momentumNorm_le_sqrt_two_mul_productNorm (rgIntegerDisplacement z)
    have hdist0 : 0 ≤ ‖rgIntegerDisplacement z‖ := norm_nonneg _
    have hroot : Real.sqrt (momentumNorm (rgIntegerDisplacement z)) ≤
        Real.sqrt (Real.sqrt 2) * Real.sqrt ‖rgIntegerDisplacement z‖ := by
      calc
        _ ≤ Real.sqrt (Real.sqrt 2 * ‖rgIntegerDisplacement z‖) := Real.sqrt_le_sqrt hdist
        _ = _ := by rw [Real.sqrt_mul (Real.sqrt_nonneg 2)]
    calc
      a * Real.sqrt sc * Real.sqrt (momentumNorm (rgIntegerDisplacement z)) ≤
          a * Real.sqrt sc * (Real.sqrt (Real.sqrt 2) *
            Real.sqrt ‖rgIntegerDisplacement z‖) :=
        mul_le_mul_of_nonneg_left hroot (mul_nonneg ha (Real.sqrt_nonneg sc))
      _ = (a * Real.sqrt (Real.sqrt 2)) *
          (Real.sqrt sc * Real.sqrt ‖rgIntegerDisplacement z‖) := by ring
      _ ≤ κ * (Real.sqrt sc * Real.sqrt ‖rgIntegerDisplacement z‖) :=
        mul_le_mul_of_nonneg_right hrate (mul_nonneg (Real.sqrt_nonneg sc)
          (Real.sqrt_nonneg _))
  have hsum : Summable (fun z : Pt =>
      firstIntegrationSpatialWeight (a * Real.sqrt sc) z * ‖f z‖) := by
    apply hf.of_nonneg_of_le (fun z => by
      unfold firstIntegrationSpatialWeight
      positivity)
    intro z
    exact mul_le_mul_of_nonneg_right (hweight z) (norm_nonneg _)
  have hmass := uvKernelCosetSum_twist_weightedMass_le
    (torusFirstStepModePeriodLattice T) τ hτ f
    (mul_nonneg ha (Real.sqrt_nonneg sc)) hsum
  have hpoint (z : Pt) :
      firstIntegrationSpatialWeight (a * Real.sqrt sc) z * ‖f z‖ ≤
        jetKernelOneStepLineWeight κ sc z * ‖f z‖ :=
    mul_le_mul_of_nonneg_right (hweight z) (norm_nonneg _)
  exact hmass.trans (hsum.tsum_le_tsum hpoint hf)

/-- The same weighted coset estimate holds in a column pinned at any quotient site. -/
theorem uvKernelCosetSum_twist_weightedColumn_le_of_jetWeight
    {T : RGTorusShape} (τ : AddChar Pt ℂ) (hτ : ∀ z, ‖τ z‖ = 1)
    {a κ sc : ℝ} (ha : 0 ≤ a) (hsc : 0 ≤ sc)
    (hrate : a * Real.sqrt (Real.sqrt 2) ≤ κ) (f : Pt → ℂ)
    (hf : Summable (fun z : Pt => jetKernelOneStepLineWeight κ sc z * ‖f z‖))
    (q₀ : Pt ⧸ torusFirstStepModePeriodLattice T) :
    (∑ q : Pt ⧸ torusFirstStepModePeriodLattice T,
      Real.exp ((a * Real.sqrt sc) * Real.sqrt
        (infraredTorusDistance (torusFirstStepModePeriodLattice T) (q - q₀))) *
        ‖uvKernelCosetSum (torusFirstStepModePeriodLattice T)
          (uvKernelTwist τ f) (q - q₀)‖) ≤
      ∑' z : Pt, jetKernelOneStepLineWeight κ sc z * ‖f z‖ := by
  let g (q : Pt ⧸ torusFirstStepModePeriodLattice T) :=
    Real.exp ((a * Real.sqrt sc) * Real.sqrt
      (infraredTorusDistance (torusFirstStepModePeriodLattice T) q)) *
      ‖uvKernelCosetSum (torusFirstStepModePeriodLattice T) (uvKernelTwist τ f) q‖
  have hshift : (∑ q : Pt ⧸ torusFirstStepModePeriodLattice T, g (q - q₀)) =
      ∑ q : Pt ⧸ torusFirstStepModePeriodLattice T, g q := by
    simpa only [Equiv.subRight_apply] using
      (Fintype.sum_equiv (Equiv.subRight q₀) _ _ (fun _ => rfl))
  rw [show (∑ q : Pt ⧸ torusFirstStepModePeriodLattice T,
      Real.exp ((a * Real.sqrt sc) * Real.sqrt
        (infraredTorusDistance (torusFirstStepModePeriodLattice T) (q - q₀))) *
        ‖uvKernelCosetSum (torusFirstStepModePeriodLattice T)
          (uvKernelTwist τ f) (q - q₀)‖) =
      ∑ q : Pt ⧸ torusFirstStepModePeriodLattice T, g (q - q₀) by rfl]
  rw [hshift]
  exact uvKernelCosetSum_twist_weightedMass_le_of_jetWeight τ hτ ha hsc hrate f hf

/-- The white plane receiver convolution keeps its mass bound at any weaker emitter rate. -/
theorem uvSection_memberWhiteResolventConvolution_weighted_l1_atRate
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {κ s Cint Cgram : ℝ}
    (Gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {ε : ConditionalRGDegreeParameter} {b ρ δ Cg Ci' Cg' Cp' : ℝ}
    (hCaps : VacuumPlanarMemberScaleCaps ε s b ρ δ Cint Cg Ci' Cg' Cp')
    (hCi' : 0 ≤ Ci') (hscale : (sourceFastSetup S.family S.member).s0.val = s)
    (hy : ‖(sourceFastSetup S.family S.member).y‖ ≤ s)
    {a sc : ℝ} (hsc : 0 ≤ sc)
    (hrate : a * Real.sqrt sc ≤ κ * Real.sqrt (s / 2)) (f : Fin 2) :
    Summable (fun z : Pt => jetKernelOneStepLineWeight a sc z *
      ‖uvKernelConv
        (uvKernelRes (fun z => -uvSectionReducedKernel
          (sourceFastSetup S.family S.member) O f z))
        (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero) z‖) ∧
      (∑' z : Pt, jetKernelOneStepLineWeight a sc z *
        ‖uvKernelConv
          (uvKernelRes (fun z => -uvSectionReducedKernel
            (sourceFastSetup S.family S.member) O f z))
          (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero) z‖) ≤
        2 * (Cint / s) := by
  obtain ⟨hold, hmass⟩ := uvSection_memberWhiteResolventConvolution_weighted_l1
    G S O Gc hCaps hCi' hscale hy f
  have hs : 0 ≤ s := by
    rw [← hscale]
    exact (sourceFastSetup S.family S.member).s0.property.le
  have hs2 : 0 ≤ s / 2 := div_nonneg hs (by norm_num)
  have hpoint (z : Pt) : jetKernelOneStepLineWeight a sc z ≤
      jetKernelOneStepLineWeight κ (s / 2) z := by
    unfold jetKernelOneStepLineWeight
    apply Real.exp_le_exp.mpr
    rw [Real.sqrt_mul hsc, Real.sqrt_mul hs2]
    have hn : 0 ≤ Real.sqrt ‖rgIntegerDisplacement z‖ := Real.sqrt_nonneg _
    calc
      a * (Real.sqrt sc * Real.sqrt ‖rgIntegerDisplacement z‖) =
          (a * Real.sqrt sc) * Real.sqrt ‖rgIntegerDisplacement z‖ := by ring
      _ ≤ (κ * Real.sqrt (s / 2)) * Real.sqrt ‖rgIntegerDisplacement z‖ :=
        mul_le_mul_of_nonneg_right hrate hn
      _ = κ * (Real.sqrt (s / 2) * Real.sqrt ‖rgIntegerDisplacement z‖) := by ring
  have hle (z : Pt) :
      jetKernelOneStepLineWeight a sc z *
        ‖uvKernelConv
          (uvKernelRes (fun z => -uvSectionReducedKernel
            (sourceFastSetup S.family S.member) O f z))
          (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero) z‖ ≤
      jetKernelOneStepLineWeight κ (s / 2) z *
        ‖uvKernelConv
          (uvKernelRes (fun z => -uvSectionReducedKernel
            (sourceFastSetup S.family S.member) O f z))
          (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero) z‖ :=
    mul_le_mul_of_nonneg_right (hpoint z) (norm_nonneg _)
  have hnew := hold.of_nonneg_of_le
    (fun z => mul_nonneg (jetKernelOneStepLineWeight_nonneg a sc z) (norm_nonneg _)) hle
  exact ⟨hnew, (hnew.tsum_le_tsum hle hold).trans hmass⟩

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
