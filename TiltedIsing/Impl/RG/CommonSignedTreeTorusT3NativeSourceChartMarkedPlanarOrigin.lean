-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridTwoSlot
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridPhase
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartQuotientInput
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPhysicalChild
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridSiteWords

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer

/-- The gauged chart of the positive-source field reads the based
two-slot input on the actual retained modes. The ordinary polynomial
cancels before taking the finite-chart readout. -/
theorem physicalT3_twoSlot_centeredRead_eq_of_gaugedDecode
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ)
    (V : JetKernel (physicalNativeShellChart A).shell.p) (δ : Raw)
    (hOdd : ∀ n (a : Fin (2*n+3) → JetLeg) x, δ (2*n+3) a x = 0)
    (κ ρ : ℝ) {m : ℕ} (e : Fin m → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T)
    (v : SourcedJetChart (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let D := physicalNativeShellChart A
    let s := infraredScale D.shell k
    let τ := G.flavorTwist D
    let χ := canonicalLegCharacter τ
    let P := ExteriorAlgebra.map (G.projection D k)
    let wave a x := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) a.1 a.2 x
    (∀ n (a : Fin (n+2) → JetLeg) x, ¬Even (n+2) →
      sourcedJetChartDecode Γ e 2 κ ρ s v n a x = 0) →
    sourcedJetChartDecode Γ e 2 κ ρ s v =
      (fun n a x => (∏ j, χ (a j) (infraredTorusImageEquiv Γ (x j, 0))) *
        planarSourcedPeriodization Γ (fun _ b j => (χ (b j)).compAddMonoidHom Γ.subtype)
          (fun n => δ (n+2)) n a x) →
    physicalT3HybridPreparedTwoSlot G A k V δ - physicalT3HybridPreparedTwoSlot G A k V 0 =
      P (sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) wave v) := by
  intro Γ D s τ χ P wave hEven hDecode
  let F := physicalKernelGrid G A
  have hCoeff := F.sourcedChild_siteWordCoefficient_eq_extend δ e κ ρ s v hOdd hDecode
  have hWords : (SourcedBBFChild.sourced m e v).siteWordCoefficient (d := G.modes) τ κ ρ s ∘
      finiteVolumeBBFAbsoluteWordEmbedding Γ G.modes = F.sourceWordRow δ := by
    funext w
    change (SourcedBBFChild.sourced m e v).siteWordCoefficient (d := G.modes) τ κ ρ s
      (finiteVolumeBBFAbsoluteWordEmbedding Γ G.modes w) = _
    change (SourcedBBFChild.sourced m e v).siteWordCoefficient (d := G.modes) τ κ ρ s =
      Function.extend (finiteVolumeBBFAbsoluteWordEmbedding Γ G.modes) (F.sourceWordRow δ) 0 at hCoeff
    rw [hCoeff]
    exact (finiteVolumeBBFAbsoluteWordEmbedding F.period G.modes).injective.extend_apply
      (F.sourceWordRow δ) 0 w
  have hPoly := (sourcedJetChartPolynomial_eq_absoluteWord_of_even Γ τ e κ ρ s v hEven).2
    (fun l => wave l.1 l.2)
  rw [hWords] at hPoly
  have hSource := F.periodizedSource_eq_absoluteWords k δ hOdd
  have hZero : F.periodizedSource k 0 = 0 := by
    simp [GridModes.periodizedSource, finiteVolumeRelativePeriodization]
  change P (F.bulk k V + F.periodizedSource k δ) - P (F.bulk k V + F.periodizedSource k 0) = _
  rw [hZero, add_zero, map_add, add_sub_cancel_left, hSource]
  change (P.comp (ExteriorAlgebra.map (finiteVolumeActiveModeProjection (F.slow k)))) _ = _
  rw [show P.comp (ExteriorAlgebra.map (finiteVolumeActiveModeProjection (F.slow k))) = P from
    (ExteriorAlgebra.map_comp_map _ _).trans (congrArg ExteriorAlgebra.map
      (physicalT3_projection_comp_slow G A k))]
  exact congrArg P hPoly

end TiltedIsing.Impl.RG.Packet3
