-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioLimit
public import TiltedIsing.Impl.RG.FiniteWindowEventualViaUV

/-! # Successive limits of the physical to native shell scalar difference -/

public section

open Filter TiltedIsing.Impl.Reference Packet7R1
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The difference between the native-ratio scalar and the physical
finite-cutoff shell tends to zero in the UV-first order of limits. At fixed
period its cutoff limit is the difference of the two signed scalar reads. -/
theorem routeB_physicalShell_nativeRatioDefect_viaUVEventually_of_signedPrefix
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (Z : ℕ → ℝ → ℂ)
    (hZ : ∀ k ≤ j, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k)))
    {δ B : ℝ} (hBall : Packet9SignedShellUniformRatioBall D g J j δ B) :
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let physical (L : ℝ) (hL : 0 < L) (N : ℕ) :=
      gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)
    let read (L : ℝ) := gmt20MixedDerivative (gmt20SignedShellScalar
      (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
      packet7Gaussian (g : ℂ) (fun k => Z k L) F j L)
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, Tendsto (physical L hL) atTop (𝓝 (read L))) →
    ViaUVEventually (fun L hL N => packet9ShellScalarAt D g J j L - physical L hL N) 0 := by
  intro F physical read hCut
  apply viaUVEventually_of_eventualShell
    (a := fun L => packet9ShellScalarAt D g J j L - read L)
  · exact hCut.mono fun L hL hp => tendsto_const_nhds.sub (hL hp)
  · exact packet9SignedShell_ratioDifference_tendsto_of_uniformBall D g J j Z hZ hBall

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
