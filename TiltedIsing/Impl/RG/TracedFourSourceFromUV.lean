-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TracedPlaneShellOnly
public import TiltedIsing.Impl.RG.ReferenceTerminalTailRepaired
public import TiltedIsing.Impl.RG.SignedShellScalarAnalytic
public import TiltedIsing.Impl.Reference.ReceivingInteraction
import TiltedIsing.Impl.Reference.SelectedSharpReceivingRows
import Mathlib.Order.Filter.Finite

/-! # Four-source shell regularity from the retained ultraviolet potential -/

public section

open Filter
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open scoped ContDiff SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open TwoBlock GMT20Parameters Packet7R1

/-- At fixed shell depth, eventual nonvanishing of each ordinary vacuum suffices to
propagate the retained ultraviolet source germ through the finite prefix. -/
theorem packet9ShellScalarFun_eventually_analyticAt_of_uvCoords_and_vacua
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ)
    (hUV : ∀ᶠ L : ℝ in atTop, ∀ S,
      AnalyticAt ℂ (fun t => (basis (irDim (packet7InitialRadius D) L)).coord S
        (gmt20SignedUVPotential (packet7C3Parameters D) packet7C3UVProfile
          (packet7InitialRadius D) packet7Gaussian (g : ℂ)
          (packet9BareProfileFourier J (packet9InitialDensity D g)) L t)) 0)
    (hVac : ∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) :
    ∀ᶠ L : ℝ in atTop, AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0 := by
  have hPrefix : ∀ᶠ L : ℝ in atTop, ∀ k ∈ Finset.range (j + 1),
      nativeReceivingVacuum D (g : ℂ) L k ≠ 0 :=
    (Finset.eventually_all (Finset.range (j + 1))).2 fun k _ => hVac k
  filter_upwards [hUV, hPrefix] with L hUVL hVacL
  unfold packet9ShellScalarFun
  apply gmt20SignedShellScalar_analyticAt_of_uvCoords_and_vacua
  · exact hUVL
  · intro k hk
    rw [gmt20SignedPotential_zero]
    exact hVacL k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- The GMT17 Proposition 10 input supplies the eventual vacuum guards on the native chart of the 
trajectory once the chosen scale fits the selected receiving bound. -/
theorem packet8_nativeTrajectory_eventualVacua_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d), T.support = support → T.scale.val ≤ S →
      ∃ r > 0, ∀ k, ∀ᶠ L : ℝ in atTop, ∀ g ∈ Metric.ball (0 : ℂ) r,
        nativeReceivingVacuum T.native g L k ≠ 0 := by
  obtain ⟨S, hS, hRows⟩ :=
    selectedNativeSharpReceivingRows_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro F β x y hb hx w d T hSupport hScale
  rw [← hSupport] at hRows
  obtain ⟨r, κ, ρ, e, B, hr, _, _, _, _, _, _, _, _, _, hCharts⟩ :=
    hRows T.packetOne hScale 1 1 1 zero_lt_one le_rfl zero_lt_one
  exact ⟨r, hr, (hCharts (T.weight, T.parameter)).2.1⟩

/-- The stopped readout uses the ultraviolet germ only for its four labelled
profiles and the ordinary vacuum guard only eventually at each fixed depth. -/
theorem packet8_traced_fourSourceShell_of_uvCoords_and_eventualVacua
    {F : Family} {P : Packet10SectorLawStoppedProducerInputs F}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {A : Packet10SectorLawTraceAt P hb hx} {m C ρ σ r : ℝ}
    (M : Packet8TracedCovarianceMember A m C ρ σ)
    (hUV : ∀ J₁ J₂, (J₁, J₂) ∈ packet8TestPairs r →
      ∀ᶠ L : ℝ in atTop, ∀ S,
        let D := A.trajectory.native
        AnalyticAt ℂ (fun t => (basis (irDim (packet7InitialRadius D) L)).coord S
          (gmt20SignedUVPotential (packet7C3Parameters D) packet7C3UVProfile
            (packet7InitialRadius D) packet7Gaussian (M.coupling : ℂ)
            (packet9BareProfileFourier (packet8FourProfiles J₁ J₂)
              (packet9InitialDensity D M.coupling)) L t)) 0)
    (hVac : ∀ k, ∀ᶠ L : ℝ in atTop,
      nativeReceivingVacuum A.trajectory.native (M.coupling : ℂ) L k ≠ 0) :
    ∀ j J₁ J₂, (J₁, J₂) ∈ packet8TestPairs r →
      ∀ᶠ L : ℝ in atTop, ContDiffAt ℂ 2 (fun t : Fin 4 → ℂ =>
        packet8SignedShellScalar A.trajectory.native M.coupling
          (packet8FourProfiles J₁ J₂) j L t) 0 := by
  intro j J₁ J₂ hPair
  exact (packet9ShellScalarFun_eventually_analyticAt_of_uvCoords_and_vacua
    A.trajectory.native M.coupling (packet8FourProfiles J₁ J₂) j
    (hUV J₁ J₂ hPair) hVac).mono fun _ hL => hL.contDiffAt

end TiltedIsing.Impl.RG.Weak51
