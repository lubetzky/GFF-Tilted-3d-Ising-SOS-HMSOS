-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticInversion
public import TiltedIsing.Impl.Reference.C3QuarticSampledSeed
public import TiltedIsing.Impl.RG.O4ReferenceEndpointJets
import TiltedIsing.Impl.RG.JetKernelClassOperations
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSampling
import Mathlib.Tactic

/-! # Transport of the vanishing native mass to the sampled seed -/

public section

namespace TiltedIsing.Impl.Reference

open Filter MeasureTheory GMT20Parameters TiltedIsing.Impl.RG
open scoped Topology

/-- Matching the four antiperiodic probes to the same zero-momentum
symbol transports the exact native inversion cancellation to the
normalized pretrim. The limits are limits of the actual native UV
restart on the physical periods. -/
theorem packet7C3Pretrim_normalizedNu_eq_zero_of_twoPointLimits
    (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ γ > 0, ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
      let V := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g
      let ζ := 1 + P.scalarRatio (limitLocalValues c V)
      ∀ (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (w : Fin 2),
        let N := packet7C3OrdinaryPhysicalCoefficients G ν
        let J := o4PretrimEndpoint G N
        let α := jetQuadraticLabels w
        let ω := packet7C3Chirality (referenceLatticeOrientedFlavor G w)
        (∀ b, IsFiniteMeasure (referencePlanar_endpointMarks N 1 b).variation) →
        (∀ b, ∀ᵐ x ∂(referencePlanar_endpointMarks N 1 b).variation, x 0 = 0) →
        (∀ n ∈ ({(0,0),(-1,0),(0,-1),(-1,-1)} : Finset (ℤ × ℤ)),
          Tendsto (fun L : ℝ => twoPointKernel c L (V L) n ω) atTop
            (𝓝 (-o4ContinuumEndpointSymbol N 1 α (fun _ => 0)))) →
        ((J.normalize ζ).localReadout (infraredScale G.shell 0)).nu w = 0 := by
  intro P c
  obtain ⟨γ, hγ, H⟩ := packet7C3NativePotential_finiteLocalValues_nu_eq_zero G
  have hs : 0 < c/2 := packet7C3PositionScale_pos G
  refine ⟨γ, hγ, ?_⟩
  intro g hg V ζ ν w N J α ω hFinite hPin hLimit
  let F := o4ContinuumEndpointSymbol N 1 α (fun _ => 0)
  have hNative : ∀ᶠ L : ℝ in atTop, (finiteLocalValues c L (V L)).nu ω = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_id.const_mul_atTop hs).eventually_ge_atTop (1 : ℝ)] with L hL hSide
    exact H g hg L hL hSide 0 ω
  have hSum := (((hLimit (0,0) (by simp)).add (hLimit (-1,0) (by simp))).add
    (hLimit (0,-1) (by simp))).add (hLimit (-1,-1) (by simp))
  have hMass : Tendsto (fun L : ℝ => (finiteLocalValues c L (V L)).nu ω) atTop (𝓝 (-F)) := by
    have h := hSum.div_const (4 : ℂ)
    have he : (-F + -F + -F + -F) / (4 : ℂ) = -F := by ring
    change Tendsto (fun L : ℝ => (finiteLocalValues c L (V L)).nu ω)
      atTop (𝓝 ((-F + -F + -F + -F) / (4 : ℂ))) at h
    rwa [he] at h
  have hZero : Tendsto (fun L : ℝ => (finiteLocalValues c L (V L)).nu ω) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hNative] with L hL
    exact hL.symm
  have hF : F = 0 := neg_eq_zero.mp (tendsto_nhds_unique hMass hZero)
  have hSymbol : J.symbol 1 α (fun _ => 0) = F := by
    apply o4PretrimEndpoint_quadratic_of_finitePinned G N w 0 _ hFinite hPin
    simpa using (jetEnlargedSamplingRadius_valid_of_adaptedCutoff G 0).1.le
  change (J.normalize ζ).symbol 1 α (fun _ => 0) / (infraredScale G.shell 0 : ℂ) = 0
  rw [JetKernel.symbol_normalize, hSymbol, hF, mul_zero, zero_div]

end TiltedIsing.Impl.Reference
