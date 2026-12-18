-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceProvider

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

/-- Read the ordinary initializer on the same support as the sourced UV
polynomial, retaining the radius and weighted periodization of the seed. -/
theorem physicalT3_nativeOrdinaryInitializer_of_preparedUVSeed
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (ξ : ℝ × ℝ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (V : JetKernel (movingNativeChart O).shell.p)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (Bseed rate δ : ℝ)
    (hSeed : PhysicalT3NativePreparedUVSeed F β ξ hT G frame O cut V u hκ hρ Bseed rate δ)
    (E : Finset CoefficientRgEdge) :
    let A := movingNativeChart O
    let D := physicalNativeShellChart A
    let s := infraredScale D.shell 0
    let input := PhysicalT2BulkHistory.input A V 0
    let proj := ExteriorAlgebra.map (G.projection D 0)
    ∃ (r : ℝ) (h₀ : input.FiniteAt κ ρ s)
      (U₀ : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)),
      r ≠ 0 ∧ WitnessGridChartBalanced U₀ ∧
      proj (physicalT3NativeRegularPrepared G A u
        (physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut r G.sites E 0) 0) =
        proj (G.read D κ ρ 0 U₀) ∧
      ‖U₀ - G.periodize D hκ hρ 0 input h₀‖ ≤
        Bseed * δ * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s)) := by
  intro A D s input proj
  obtain ⟨r, h₀, U₀, hr, hBal, hRead, hMass⟩ := hSeed
  refine ⟨r, h₀, U₀, hr, hBal, ?_, hMass⟩
  rw [physicalT3_compensatedUV_zero_support F β ξ hT G frame O cut r E ∅]
  exact hRead

end TiltedIsing.Impl.RG.Packet3
