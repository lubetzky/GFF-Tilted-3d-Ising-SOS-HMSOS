-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedOrdinarySeed
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVInitialVacuum

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

/-- Complete the ordinary shell-zero input for regular propagation on the
literal comparison support. The vacuum orders are evaluated at the radius
of the same prepared seed. -/
theorem physicalT3_nativeOrdinaryInitializer_of_seed_and_vacuumOrders
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (ξ : ℝ × ℝ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (V : JetKernel (movingNativeChart O).shell.p)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (Bseed rate δ : ℝ)
    (hSeed : PhysicalT3NativePreparedUVSeed F β ξ hT G frame O cut V u hκ hρ Bseed rate δ)
    (hFactor : ∀ i, physicalTorusUVJetFactor G frame O 0 i ≠ 0)
    (hVacuum : ∀ r : ℝ, r ≠ 0 → Summable (fun k => ‖physicalTorusUVSiteLogOrder F β ξ hT G
      frame O cut r G.sites (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0 k‖))
    (E : Finset CoefficientRgEdge) :
    let A := movingNativeChart O
    let D := physicalNativeShellChart A
    let s := infraredScale D.shell 0
    let input := PhysicalT2BulkHistory.input A V 0
    let proj := ExteriorAlgebra.map (G.projection D 0)
    ∃ (r : ℝ) (h₀ : input.FiniteAt κ ρ s)
      (U₀ : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)),
      let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut r G.sites E 0
      r ≠ 0 ∧ GrassmannEven UV ∧ (∃ uv, grassmannScalarPart G.modes UV = Complex.exp uv) ∧
      WitnessGridChartBalanced U₀ ∧
      proj (physicalT3NativeRegularPrepared G A u UV 0) = proj (G.read D κ ρ 0 U₀) ∧
      ‖U₀ - G.periodize D hκ hρ 0 input h₀‖ ≤
        Bseed * δ * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s)) := by
  intro A D s input proj
  obtain ⟨r, h₀, U₀, hr, hBal, hRead, hMass⟩ :=
    physicalT3_nativeOrdinaryInitializer_of_preparedUVSeed F β ξ hT G frame O cut V u
      hκ hρ Bseed rate δ hSeed E
  refine ⟨r, h₀, U₀, hr, physicalTorusCompensatedUVPolynomial_even F β ξ hT G frame O cut r
    G.sites E 0, ?_, hBal, hRead, hMass⟩
  let vac k := physicalTorusUVSiteLogOrder F β ξ hT G frame O cut r G.sites
    (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0 k
  let jet := ∑ i, Complex.log (physicalTorusUVJetFactor G frame O 0 i)
  refine ⟨jet + ∑' k, vac k, ?_⟩
  rw [physicalT3_compensatedUV_zero_support F β ξ hT G frame O cut r E ∅]
  have h := physicalTorusUVVacuum_eq_exp_siteOrders_of_summable F β ξ hT G frame O cut r
    G.sites 0 (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0 hFactor (hVacuum r hr)
  simp only [ite_true] at h
  rw [show grassmannScalarPart G.modes _ = (∏ i, physicalTorusUVJetFactor G frame O 0 i) *
    Complex.exp (∑' k, vac k) from h, Complex.exp_add]
  congr 1
  rw [show Complex.exp jet = ∏ i, physicalTorusUVJetFactor G frame O 0 i from by
    rw [show jet = ∑ i, Complex.log (physicalTorusUVJetFactor G frame O 0 i) from rfl,
      Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ => Complex.exp_log (hFactor i)]

end TiltedIsing.Impl.RG.Packet3
