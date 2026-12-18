-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVCoordinateWindows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVCoordinateWindows
import TiltedIsing.Impl.RG.CriticalFlowPeriodizedSeries

/-! # Signed planar receiving limits on the original retained grid -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Weak51
open scoped ENNReal FirstSourceGaussianBanach Topology

local instance nativeUVPlanarWindowReadoutUniform (n : ℕ) : IsUniformAddGroup (Algebra n) :=
  SeminormedAddCommGroup.to_isUniformAddGroup

noncomputable local instance nativeUVPlanarWindowReadoutSMul (n : ℕ) :
    ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- On the original retained grid, a pointwise limit to the signed planar
image sums gives the projected canonical planar order. The deterministic
residual can be subtracted at this order before taking the limit. -/
theorem physicalT3_nativeUVPlanarReceivingPolynomial_tendsto_of_kernelSeries
    {L : Type} {I : Type*} {l : Filter L} {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (D : AdaptedInfraredCutoffData)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (K : I → JetKernel D.shell.p)
    (window : L → FiniteVolumeJetIndex (torusFirstStepModePeriodLattice T) → ℂ)
    (jet : Algebra G.modes) :
    let s := infraredScale D.shell 0
    let Γ := torusFirstStepModePeriodLattice T
    let phase := finiteVolumeBBFGridRowPhase Γ (G.flavorTwist D)
    let proj := ExteriorAlgebra.map (G.projection D 0)
    ∀ hMass : (∑' j, (K j).normAt κ ρ s) < ⊤,
    (∀ n a q, Tendsto (fun t => window t ⟨n,a,q⟩) l
      (𝓝 (∑' j, (K j).periodizedRelativeRow Γ (n+1) a (fun i => phase (a i.succ).1) q))) →
    Tendsto (fun t => proj (physicalT3NativeUVReceivingRowPolynomial G D (window t) - jet)) l
      (𝓝 (proj ((∑' j, G.read D κ ρ 0
        (G.periodize D hκ hρ 0 (K j) ((ENNReal.le_tsum j).trans_lt hMass))) - jet))) := by
  intro s Γ phase proj hMass hLimit
  let τ (n : ℕ) (a : Fin (n+2) → JetLeg) (i : Fin (n+1)) := phase (a i.succ).1
  have hτ n a i γ : ‖τ n a i γ‖ = 1 :=
    finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p
      (torusFirstStepOrientationCharacter G.twist)⁻¹
      (fun x => by simp [torusFirstStepOrientationCharacter_norm]) (a i.succ).1 γ
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let Ksum := JetKernel.tsum K
  have hFin : Ksum.FiniteAt κ ρ s := (JetKernel.tsum_normAt_le K κ ρ s).trans_lt hMass
  let P := G.periodize D hκ hρ 0 Ksum hFin
  let row (i : FiniteVolumeJetIndex Γ) := ∑' j,
    (K j).periodizedRelativeRow Γ (i.1+1) i.2.1 (τ i.1 i.2.1) i.2.2
  have hDecode : finiteVolumeJetChartDecode Γ κ ρ s P = fun n a q => row ⟨n,a,q⟩ := by
    change finiteVolumeJetChartDecode Γ κ ρ s
      (Ksum.periodizedChart Γ τ hτ κ ρ s hκ hρ hs hFin) = _
    rw [(Ksum.periodizedChart_norm_le Γ τ hτ κ ρ s hκ hρ hs hFin).1]
    funext n a q
    exact JetKernel.periodizedRelativeRow_tsum K Γ κ ρ s hκ hρ hs hMass n a q
      (τ n a) (hτ n a)
  have hRead : physicalT3NativeUVReceivingRowPolynomial G D row = G.read D κ ρ 0 P := by
    change _ = finiteVolumeBBFGridChartPolynomial Γ D.shell.p (G.flavorTwist D) G.grid κ ρ s P
    unfold finiteVolumeBBFGridChartPolynomial
    rw [hDecode]
    rfl
  have hSeries := physicalT3_nativeUVPlanarProjected_hasSum_of_kernelSeries
    G D K LinearMap.id hκ hρ hMass
  simp only [ExteriorAlgebra.map_id, AlgHom.id_apply] at hSeries
  rw [hSeries.tsum_eq, ← hRead]
  have hPoint := nativeUVReceivingRowPolynomial_tendsto (l := l) G D
    (row := row) (window := window) (fun ⟨n,a,q⟩ => hLimit n a q)
  exact proj.toLinearMap.continuous_of_finiteDimensional.continuousAt.tendsto.comp
    (hPoint.sub tendsto_const_nhds)

end TiltedIsing.Impl.RG.Packet3
