-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowChartPackage
import Mathlib.Tactic

/-! # Monotonicity of the packaged chart mass in the chart exponent

The chart weight `finiteVolumeJetChartWeight Γ κ ρ s` is nondecreasing in `κ`, and the right-hand side of
`UVPlaneChartMassAt` does not involve `κ`; hence `UVPlaneChartMassAt F P κ …` implies
`UVPlaneChartMassAt F P κ' …` for `κ' ≤ κ`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51 Filter Dimers
open scoped ENNReal Topology

attribute [local instance] nativeUVPlanarOuterImagesOrder

/-- The chart weight is nondecreasing in the exponent `κ`. -/
theorem finiteVolumeJetChartWeight_mono_kappa (Γ : AddSubgroup (ℤ × ℤ)) {κ κ' : ℝ} (ρ s : ℝ)
    (hκ : κ' ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (i : FiniteVolumeJetIndex Γ) :
    finiteVolumeJetChartWeight Γ κ' ρ s i ≤ finiteVolumeJetChartWeight Γ κ ρ s i := by
  unfold finiteVolumeJetChartWeight
  have hd : 0 ≤ Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2)) := Real.sqrt_nonneg _
  have h1 : Real.exp (κ' * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2))) ≤
      Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ hd)
  gcongr

/-- The packaged chart mass at the exponent `κ` implies it at every smaller exponent `κ'`. -/
theorem UVPlaneChartMassAt.mono_kappa {Ξ : Type} [TopologicalSpace Ξ] {F : TemperatureIndexedFamily Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {κ κ' c ρ t aE Cd cd Y : ℝ} (hκ : κ' ≤ κ)
    (hρ : 0 ≤ ρ) (h : UVPlaneChartMassAt F P κ c ρ t aE Cd cd Y) :
    UVPlaneChartMassAt F P κ' c ρ t aE Cd cd Y := by
  filter_upwards [h] with β hβ
  intro D hβ' ξ hξ Q i y e sites patch keep _ n d' loc x hsite V hV K T hT H hH root hkeep ρ₀ hρ₀0 hρ₀
    Gr I hI hy
  refine le_trans (Finset.sum_le_sum fun q _ => ?_)
    (hβ hβ' ξ hξ Q i y e sites patch keep loc x hsite V hV K hT hH root hkeep ρ₀ hρ₀0 hρ₀ Gr I hI hy)
  exact mul_le_mul_of_nonneg_right
    (finiteVolumeJetChartWeight_mono_kappa _ ρ s.val hκ hρ s.property.le q.2) (norm_nonneg _)

end TiltedIsing.Impl.RG.Packet3
