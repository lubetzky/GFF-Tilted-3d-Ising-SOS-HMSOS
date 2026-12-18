-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedSeedReplacement
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybrid

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Weak51

/-- A projected zero-image match gives the stopped induction's initial
readout, parity and error on the actual planar representative. -/
theorem physicalT3_stoppedProjectedRestart_of_zeroImageRead
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (UV₀ UV₁ : Algebra G.modes) (κ ρ price rate : ℝ)
    {m : ℕ} (e : Fin m → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T)
    (seed zeroImage initial : SourcedJetChart (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let D := physicalNativeShellChart A
    let s := infraredScale D.shell 0
    let τ := G.flavorTwist D
    let proj := ExteriorAlgebra.map (G.projection D 0)
    let wave a z := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) a.1 a.2 z
    let read := proj.toLinearMap.comp (sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) wave)
    let even (v : SourcedJetChart Γ) :=
      ∀ n a z, ¬Even (n + 2) → sourcedJetChartDecode Γ e 2 κ ρ s v n a z = 0
    let prep UV := physicalT3NativeRegularPrepared G A u UV 0
    let replacement := initial + (seed - zeroImage)
    read zeroImage = read initial →
    even seed → even zeroImage → even initial →
    proj (prep UV₁ - prep UV₀) = read seed →
    ‖seed - zeroImage‖ ≤ price * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s)) →
    even replacement ∧ proj (prep UV₁ - prep UV₀) = read replacement ∧
      ‖replacement - initial‖ ≤ price * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s)) := by
  intro Γ D s τ proj wave read even prep replacement hRead hSeed hZero hInitial hPrep hWind
  obtain ⟨hEq, hEven, hSub⟩ := sourcedStopped_seed_replacement_of_projected_readout
    Γ e κ ρ s wave proj.toLinearMap seed zeroImage initial hRead hSeed hZero hInitial
  exact ⟨hEven, hPrep.trans hEq.symm, hSub.symm ▸ hWind⟩

end TiltedIsing.Impl.RG.Packet3
