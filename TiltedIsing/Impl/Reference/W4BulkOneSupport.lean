-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4OrdinarySeedCap
public import TiltedIsing.Impl.Reference.C3SeededShellSupport
import Mathlib.Tactic

/-! # Exact momentum support of the physical bulk input at shell one

The sampled recursion with prescribed history of `packet7C3Seeded_exactMomentumSupport_of_shellBounds`
is the actual input `bulk` of the selected endpoint. Hence exact momentum support of the sampled
seed at shell zero, the shell controls at shells zero and one, the smallness of the first two
native ratios, and the norm cap of `bulk` at shells zero and one give exact momentum support of
`bulk` at shell one. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal Topology

/-- The actual input `bulk` is the prescribed local part plus the sampled recursion of the
canonical integration started at the sampled seed, in the presentation of the exact-support
propagation lemma. -/
theorem bulk_eq_localize_add_jetFlowFromWithSampling
    (G : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint) (g : ℂ) (k : ℕ) :
    bulk G ν g k =
      (JetKernel.localize G.shell.p (infraredScale G.shell k)
        ((packet7C3NativeOrdinaryHistory G g).localCoefficients k)).add
      (@jetFlowFromWithSampling coefficientRgReferenceSampler _
        (sourceRGIntegration G (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true))
        G.shell (packet7C3NativeOrdinaryHistory G g)
        (@JetKernel.trim coefficientRgReferenceSampler _
          (packet7C3SampledOrdinarySeed G (ν g) (1 + packet7C3SelectedNativeRatios G g 0))
          G.shell 0) k) := by
  letI : JetSamplingKernel := coefficientRgReferenceSampler
  unfold bulk
  simp only [JetKernelIntegration.flowInput]
  congr 1
  rw [jetFlowFrom_eq_irrelevantFlowWithSampling]
  exact (coefficientRgReferenceSampler_flow G _ _ _ k).symm

/-- Exact momentum support of `bulk` at shell one, from exact momentum support of the sampled
seed at shell zero, shell controls at shells zero and one, the smallness of the native ratios at
shells zero and one, and a common norm cap of `bulk` at shells zero and one. -/
theorem bulk_exactMomentumSupport_one_of_shellBounds
    (G : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint) (g : ℂ)
    {κ ρ c₁ cΓ x : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hI : (packet7C3SampledOrdinarySeed G (ν g)
      (1 + packet7C3SelectedNativeRatios G g 0)).ExactMomentumSupport
        (jetEnlargedSamplingRadius G 0))
    (hz : ∀ k ≤ 1, ‖packet7C3SelectedNativeRatios G g k‖ < 1)
    (hζ : ‖packet7C3SelectedNativeRatios G g 1‖ ≤ 1 / 96)
    (hreserve : ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hS : ∀ k ≤ 1, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing G (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true k))
      κ (infraredScale G.shell k) c₁ cΓ))
    (hV : ∀ k ≤ 1, (bulk G ν g k).normAt κ ρ (infraredScale G.shell k) ≤ ENNReal.ofReal x) :
    (bulk G ν g 1).ExactMomentumSupport (jetEnlargedSamplingRadius G 1) := by
  classical
  let z := packet7C3SelectedNativeRatios G g
  have hirr := packet7C3SampledOrdinarySeed_isIrrelevant G (ν g) (1 + z 0)
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  have hI' : (JetKernel.trim (packet7C3SampledOrdinarySeed G (ν g) (1 + z 0)) G.shell 0
      ).ExactMomentumSupport (jetEnlargedSamplingRadius G 0) := by
    rw [JetKernel.IsIrrelevant.trim_eq hirr]
    exact hI
  have hζ' : ∀ k < 1, ‖(1 + z (k + 1)) - 1‖ ≤ 1 / 96 := by
    intro k hk
    have : k = 0 := by omega
    subst this
    simpa [z] using hζ
  have key := packet7C3Seeded_exactMomentumSupport_of_shellBounds G
    (fun k => packet7C3ComplexQuartic G k g) z
    (JetKernel.trim (packet7C3SampledOrdinarySeed G (ν g) (1 + z 0)) G.shell 0) 1
    hκ hρ hx hsmall hI' hz hζ' hreserve hS
  have h1 := (key (fun k hk => by
    have h := hV k hk
    rw [bulk_eq_localize_add_jetFlowFromWithSampling] at h
    exact h) 1 le_rfl).1
  rw [bulk_eq_localize_add_jetFlowFromWithSampling]
  exact h1

end TiltedIsing.Impl.Reference.Packet7R1
