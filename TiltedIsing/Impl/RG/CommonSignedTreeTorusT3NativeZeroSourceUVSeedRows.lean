-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceProvider
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPrepared
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellOrdinaryHistory
import all TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridBalance
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
import Mathlib.Tactic

/-! # Signed receiving rows for the zero-source ultraviolet seed -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

attribute [local instance] siteVacuumRing siteVacuumExternalSMul

local instance nativeUVSeedRowsTopologicalAdd (n : ℕ) : IsTopologicalAddGroup (Algebra n) :=
  @IsTopologicalRing.isTopologicalAddGroup _ _ _ (siteVacuumRing n)

/-- A balanced, summable family of signed UV differences yields the
prepared seed. Each order is compared with the corresponding independently
evaluated planar order in the projected readout. The compensating jet is
carried by its own chart difference. The weighted estimate needs only the
joint mass of the differences. -/
theorem physicalT3_nativePreparedUVSeed_of_signedRows
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff)
    (V : JetKernel (movingNativeChart O).shell.p)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (Bseed rate δ r : ℝ) (hr : r ≠ 0) :
    let A := movingNativeChart O
    let D := physicalNativeShellChart A
    let s := infraredScale D.shell 0
    let input := PhysicalT2BulkHistory.input A V 0
    let proj : Algebra G.modes →ₐ[ℂ] Algebra G.modes := ExteriorAlgebra.map (G.projection D 0)
    let read := G.read D κ ρ 0
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    let vac := physicalTorusUVSiteLogOrder F β ξ hT G frame O cut r G.sites X 0
    let field := physicalTorusUVSiteFieldLogOrder F β ξ hT G frame O cut r G.sites X 0
    let jet := physicalT3NativeUVResidualForm G frame O
    (∀ i, physicalTorusUVJetFactor G frame O 0 i ≠ 0) →
    Summable (fun k => ‖vac k‖) →
    ∀ (h₀ : input.FiniteAt κ ρ s)
      (plane : ℕ → Algebra G.modes) (planeJet : Algebra G.modes)
      (diff : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
      (diffJet : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)),
    HasSum (fun k => proj (plane k)) (proj (read (G.periodize D hκ hρ 0 input h₀) - planeJet)) →
    (∀ k, proj (read (diff k)) = proj (field k - vac k • 1 - plane k)) →
    proj (read diffJet) = proj (jet - planeJet) →
    (∀ k, WitnessGridChartBalanced (diff k)) → WitnessGridChartBalanced diffJet →
    Summable (fun k => ‖diff k‖) →
    ‖diffJet‖ + (∑' k, ‖diff k‖) ≤ Bseed * δ * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s)) →
    PhysicalT3NativePreparedUVSeed F β ξ hT G frame O cut V u hκ hρ Bseed rate δ := by
  classical
  intro A D s input proj read X vac field jet hFactor hVac h₀ plane planeJet
    diff diffJet hPlane hRead hJet hBal hJetBal hSum hMass
  let Γ := torusFirstStepModePeriodLattice T
  let P := G.periodize D hκ hρ 0 input h₀
  let U := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut r G.sites ∅ X
  let prepared := physicalT3NativeRegularPrepared G A u U 0
  let readCLM := sampledOrdinaryChartReadout Γ D.shell.p (G.flavorTwist D) G.grid κ ρ s
  let f := proj.toLinearMap.toContinuousLinearMap.comp readCLM
  have hf (K : FiniteVolumeJetChart Γ) : f K = proj (read K) := by
    exact congrArg proj
      (sampledOrdinaryChartReadout_apply Γ D.shell.p (G.flavorTwist D) G.grid κ ρ s K)
  have hField := (physicalT3_nativeUVPrepared_hasSum_of_scalarOrders F β ξ hT G frame
    O cut r u hFactor hVac).2
  have hAnalytic : HasSum (fun k => proj (field k - vac k • 1)) (proj (prepared - jet)) :=
    hField.map proj.toLinearMap proj.toLinearMap.continuous_of_finiteDimensional
  have hSigned : HasSum (fun k => f (diff k)) (proj (prepared - jet) - proj (read P - planeJet)) :=
    (hAnalytic.sub hPlane).congr_fun fun k => by
      rw [hf, hRead, map_sub]
  have hDiff := hSigned.unique (hSum.of_norm.hasSum.map f f.continuous)
  let θ := (torusFirstStepOrientationCharacter G.twist)⁻¹
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, torusFirstStepOrientationCharacter_norm]
  have hPBal : WitnessGridChartBalanced P :=
    witnessGridChart_periodizedChart_balanced input Γ
      (fun _ a i => finiteVolumeBBFGridRowPhase Γ (G.flavorTwist D) (a i.succ).1)
      (fun _ a i x =>
        finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p θ hθ (a i.succ).1 x)
      κ ρ s hκ hρ (div_pos D.shell.dStar.property (by positivity)) h₀
  let U₀ := P + (diffJet + ∑' k, diff k)
  refine ⟨r, h₀, U₀, hr, hPBal.add (hJetBal.add (FiniteVolumeJetChart.balanced_tsum diff hBal)), ?_, ?_⟩
  · change proj prepared = proj (read U₀)
    rw [← hf, show U₀ = P + (diffJet + ∑' k, diff k) from rfl,
      map_add, map_add, hf P, hf diffJet, hJet, ← hDiff, map_sub, map_sub, map_sub]
    abel
  · change ‖U₀ - P‖ ≤ _
    rw [show U₀ - P = diffJet + ∑' k, diff k by dsimp only [U₀]; abel]
    exact (norm_add_le _ _).trans ((add_le_add le_rfl (norm_tsum_le_tsum_norm hSum)).trans hMass)

end

end TiltedIsing.Impl.RG.Packet3
