-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowUVValueFromPhysicalBall
import TiltedIsing.Impl.RG.FiniteWindowFixedPrefixUVSubjets

/-! # Native scalar comparison at fixed physical period -/

public section

open Filter
open scoped NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 TwoBlock GMT20Parameters Grassmann

/-- The physical UV ball supplies the constant and ordered derivative
coordinates of the UV seed for the cutoff limit at a fixed physical
period, using the limiting incoming ratios at that period. -/
theorem packet9ShellReadout_tendsto_of_physicalBall_and_signedPrefix
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L) (j : ℕ)
    {R : ℝ≥0} (hBall : ∀ {L' : ℝ}, 0 < L' → 1 ≤ (packet7InitialRadius D / 2) * L' →
      ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ),
        Packet9UVPhysicalRescaledBallAt D L' w p R)
    (hSide : 1 ≤ (packet7InitialRadius D / 2) * L) (hg : ‖(g : ℂ)‖₊ < R)
    {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)}
    (hJ : Packet9FourierSupportedIn r J)
    (z : ℕ → ℂ) (hRatio : ∀ k ≤ j, ‖z k‖ ≤ 1/2)
    (hz : ∀ k ≤ j, Tendsto (fun M => zAt (⟨D,L,hL,M⟩ : Window) g k) atTop (𝓝 (z k))) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    (∀ k ≤ j, scalarPart (integrate (P.shellCovariance c L k (z k))
      (gmt20NativeShellInput P c L (z k)
        (gmt20SignedPotential P packet7C3UVProfile c packet7Gaussian g z F k L 0))) ≠ 0) →
    Tendsto (fun M : ℕ => gmt20MixedDerivative (shell ⟨D,L,hL,M⟩ g F j))
      atTop (𝓝 (gmt20MixedDerivative
        (gmt20SignedShellScalar P packet7C3UVProfile c packet7Gaussian g z F j L))) := by
  intro c P F hVac
  have hValue := selectedFiniteWindow_uvValue_tendsto_of_physicalBall D g L hL
    (hBall hL hSide Fin.elim0 Fin.elim0) hg (packet9BareProfileFourier J (packet9InitialDensity D g))
  have hFacts := packet9UV_supportedBallFacts D hL hJ (fun {n} w p => hBall hL hSide w p)
    (packet9InitialDensity D g) (g : ℂ) hg
  have hJets := packet9_finiteWindow_fixedPeriodUVJets_tendsto_of_fourierSupported D
    (fun {L'} hL' hSide' {n} w p => hBall hL' hSide' w p) hL hSide hJ g hg
  exact shell_tendsto_of_uvJets_and_signedVacua D g L hL j F z hRatio hVac
    hz hValue.1 (analyticAt_pi_iff.mpr hFacts.2.1) hValue.2 hJets

/-- The physical UV ball supplies the constant and ordered derivative
coordinates of the UV seed for the signed shell comparison. Only the
incoming ratio prefix converges as an additional cutoff input. -/
theorem packet9ShellReadout_tendsto_of_physicalBall_and_nativePrefix
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L) (j : ℕ)
    {R : ℝ≥0} (hBall : ∀ {L' : ℝ}, 0 < L' → 1 ≤ (packet7InitialRadius D / 2) * L' →
      ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ),
        Packet9UVPhysicalRescaledBallAt D L' w p R)
    (hSide : 1 ≤ (packet7InitialRadius D / 2) * L) (hg : ‖(g : ℂ)‖₊ < R)
    {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)}
    (hJ : Packet9FourierSupportedIn r J)
    (hRatio : ∀ k ≤ j, ‖nativeStepRatio D (g : ℂ) k‖ ≤ 1/2)
    (hVac : ∀ k ≤ j, nativeReceivingVacuum D (g : ℂ) L k ≠ 0)
    (hz : ∀ k ≤ j, Tendsto (fun M => zAt (⟨D,L,hL,M⟩ : Window) g k) atTop
      (𝓝 (nativeStepRatio D (g : ℂ) k))) :
    Tendsto (fun M : ℕ => gmt20MixedDerivative
      (shell ⟨D,L,hL,M⟩ g (packet9BareProfileFourier J (packet9InitialDensity D g)) j))
      atTop (𝓝 (packet9ShellScalarAt D g J j L)) := by
  have hValue := selectedFiniteWindow_uvValue_tendsto_of_physicalBall D g L hL
    (hBall hL hSide Fin.elim0 Fin.elim0) hg (packet9BareProfileFourier J (packet9InitialDensity D g))
  have hFacts := packet9UV_supportedBallFacts D hL hJ (fun {n} w p => hBall hL hSide w p)
    (packet9InitialDensity D g) (g : ℂ) hg
  have hJets := packet9_finiteWindow_fixedPeriodUVJets_tendsto_of_fourierSupported D
    (fun {L'} hL' hSide' {n} w p => hBall hL' hSide' w p) hL hSide hJ g hg
  exact packet9ShellReadout_tendsto_of_uvJets_and_nativeVacua D g L hL j J hRatio hVac
    hz hValue.1 (analyticAt_pi_iff.mpr hFacts.2.1) hValue.2 hJets

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
