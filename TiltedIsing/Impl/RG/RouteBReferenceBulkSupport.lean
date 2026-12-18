-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4BulkOneSupport
import TiltedIsing.Impl.Reference.C3SeededShellSupport

/-! # The compact sampled bulk has exact momentum support at every receiving depth -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The sampled seed and the common shell controls give the exact momentum
support of each bulk input and untrimmed output in its entering band. -/
theorem routeB_bulk_exactMomentumSupport_of_shellBounds
    (D : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint) (g : ℂ)
    {κ ρ c₁ cΓ x : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hx : 0 ≤ x) (hSmall : c₁ / cΓ * x ≤ 1)
    (hSeed : (packet7C3SampledOrdinarySeed D (ν g)
      (1 + packet7C3SelectedNativeRatios D g 0)).ExactMomentumSupport (jetEnlargedSamplingRadius D 0))
    (hz : ∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201)
    (hReserve : ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1/96 →
      (2 * ‖ζ‖) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hS : ∀ j, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j))
      κ (infraredScale D.shell j) c₁ cΓ))
    (hNorm : ∀ j, (bulk D ν g j).normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x)
    (j : ℕ) :
    (bulk D ν g j).ExactMomentumSupport (jetEnlargedSamplingRadius D j) ∧
      (sourceRGGaussianStep D (criticalComplexShells D (nativeStepRatio D g) true) j
        (bulk D ν g j)).ExactMomentumSupport (jetEnlargedSamplingRadius D j) := by
  letI : JetSamplingKernel := coefficientRgReferenceSampler
  let z := packet7C3SelectedNativeRatios D g
  let V₀ := packet7C3SampledOrdinarySeed D (ν g) (1 + z 0)
  have hI : (V₀.trim D.shell 0).ExactMomentumSupport (jetEnlargedSamplingRadius D 0) := by
    rw [JetKernel.IsIrrelevant.trim_eq (packet7C3SampledOrdinarySeed_isIrrelevant D (ν g) (1 + z 0))]
    exact hSeed
  have hRat (k : ℕ) : ‖z k‖ ≤ 1/201 := hz k
  have hNext (k : ℕ) : ‖(1 + z (k+1)) - 1‖ ≤ 1/96 := by
    rw [add_sub_cancel_left]
    exact (hRat (k+1)).trans (by norm_num)
  have h := packet7C3Seeded_exactMomentumSupport_of_shellBounds D
    (fun k => packet7C3ComplexQuartic D k g) z (V₀.trim D.shell 0) j
    hκ hρ hx hSmall hI (fun k _ => (hRat k).trans_lt (by norm_num))
    (fun k _ => hNext k) hReserve (fun k _ => hS k) (fun k _ => by
      have hk := hNorm k
      rw [bulk_eq_localize_add_jetFlowFromWithSampling] at hk
      exact hk) j le_rfl
  rw [bulk_eq_localize_add_jetFlowFromWithSampling]
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
