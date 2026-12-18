-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioLimit
public import TiltedIsing.Impl.RG.FiniteWindowEventualViaUV
import all TiltedIsing.Impl.RG.ReferenceTerminalTail

/-! # Transport of the signed finite-window shell limit -/

public section

open Filter TiltedIsing.Impl.Reference
open GMT20Parameters Packet7R1
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The inner limit at the period-dependent ratios and the uniform ratio
ball compose with the native plane-shell limit to give the finite-window
UV-first limit. -/
theorem packet9SignedShell_viaUVEventually_of_ratioBall_and_plane
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (Z : ℕ → ℝ → ℂ)
    (hZ : ∀ k ≤ j, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k)))
    {δ B : ℝ} (hBall : Packet9SignedShellUniformRatioBall D g J j δ B)
    (hPlane : Packet9PlaneShellLimits D g J) :
    let c := packet7InitialRadius D
    let Q := packet7C3Parameters D
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    (∀ᶠ L : ℝ in atTop, ∀ h : 0 < L,
      Tendsto (fun M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ g F j))
        atTop (𝓝 (gmt20MixedDerivative
          (gmt20SignedShellScalar Q packet7C3UVProfile c packet7Gaussian g
            (fun k => Z k L) F j L)))) →
    ViaUVEventually (fun L h M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ g F j))
      (packet9PlaneShell D g J j) := by
  intro c Q F hM
  refine viaUVEventually_of_eventualShell hM ?_
  have hOuter := packet9SignedShell_ratioDifference_tendsto_of_uniformBall D g J j Z hZ hBall
  simpa only [sub_zero, sub_sub_cancel] using (hPlane j).sub hOuter

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
