-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TracedFourSourceFromUV
public import TiltedIsing.Impl.RG.UVSupportedProfilePeriod
public import TiltedIsing.Impl.RG.ReferenceTerminalTailClause
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout

/-! # Eventual shell and labelled pairing consumers of the uniform UV germ -/

public section

open Filter
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open scoped ContDiff SchwartzMap NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open TwoBlock GMT20Parameters Packet7R1

private theorem eventual_admissible_period (D : AdaptedInfraredCutoffData) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ (packet7InitialRadius D/2)*L := by
  obtain ⟨hs, _, _, _, _⟩ := packet7C3_selectedTopCarrier D
  let s := packet7InitialRadius D / 2
  filter_upwards [eventually_ge_atTop (max 1 s⁻¹)] with L hL
  refine ⟨zero_lt_one.trans_le ((le_max_left _ _).trans hL), ?_⟩
  change 1 ≤ s*L
  calc
    1 = s*s⁻¹ := (mul_inv_cancel₀ hs.ne').symm
    _ ≤ s*L := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hL) hs.le

/-- On the common coupling ball, supported lists have the eventual shell germ
whenever the ordinary receiving vacua are eventually nonzero at each fixed depth. -/
theorem packet9ShellScalarFun_eventually_analyticAt_of_supportedProfiles
    (D : AdaptedInfraredCutoffData) (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R : ℝ≥0, 0 < R ∧
      (∀ (g : ℝ), ‖(g : ℂ)‖₊ < R →
        (∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) →
        ∀ {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)},
          Packet9FourierSupportedIn r J → ∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
            AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0) := by
  obtain ⟨R, hR, H⟩ := packet9UV_supportedProfile_periodUniform D ε hε hsmall
  refine ⟨R, hR, fun g hg hVac m r J hJ j => ?_⟩
  apply packet9ShellScalarFun_eventually_analyticAt_of_uvCoords_and_vacua D g J j _ hVac
  exact (eventual_admissible_period D).mono fun _ hL =>
    (H hL.1 hL.2 hJ (packet9InitialDensity D g) (g : ℂ) hg).2.2

/-- The stopped four-source readout uses the supported UV germ and the
eventual receiving vacuum guards on the reference trajectory. -/
theorem packet8_traced_fourSourceShell_of_supportedProfiles_and_eventualVacua
    {F : Family} {P : Packet10SectorLawStoppedProducerInputs F}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {A : Packet10SectorLawTraceAt P hb hx} {m C ρ σ r : ℝ}
    (M : Packet8TracedCovarianceMember A m C ρ σ)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R : ℝ≥0, 0 < R ∧ (‖(M.coupling : ℂ)‖₊ < R →
      (∀ k, ∀ᶠ L : ℝ in atTop,
        nativeReceivingVacuum A.trajectory.native (M.coupling : ℂ) L k ≠ 0) →
      (∀ J₁ J₂, (J₁, J₂) ∈ packet8TestPairs r → ∃ r',
        Packet9FourierSupportedIn r' (packet8FourProfiles J₁ J₂)) →
      ∀ j J₁ J₂, (J₁, J₂) ∈ packet8TestPairs r →
        ∀ᶠ L : ℝ in atTop, ContDiffAt ℂ 2 (fun t : Fin 4 → ℂ =>
          packet8SignedShellScalar A.trajectory.native M.coupling
            (packet8FourProfiles J₁ J₂) j L t) 0) := by
  obtain ⟨R, hR, H⟩ :=
    packet9UV_supportedProfile_periodUniform A.trajectory.native ε hε hsmall
  refine ⟨R, hR, fun hg hVac hSupport => ?_⟩
  apply packet8_traced_fourSourceShell_of_uvCoords_and_eventualVacua M _ hVac
  intro J₁ J₂ hPair
  obtain ⟨_, hJ⟩ := hSupport J₁ J₂ hPair
  exact (eventual_admissible_period A.trajectory.native).mono fun _ hL =>
    (H hL.1 hL.2 hJ (packet9InitialDensity A.trajectory.native M.coupling)
      (M.coupling : ℂ) hg).2.2

/-- Fourier support of the Ward tests gives the labelled derivative interchange
on the uniform coupling ball, with the test function and both labels in the binders. -/
theorem packet8UV_interchange_of_supportedTestPairs
    (D : AdaptedInfraredCutoffData) (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R : ℝ≥0, 0 < R ∧ (∀ (g r : ℝ), ‖(g : ℂ)‖₊ < R →
      packet8TestPairs r ⊆ packet9FourierSupportedPairs r →
      ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
        Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
        ∀ᶠ L : ℝ in atTop,
          let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
          Tendsto (fun N : ℤ => gmt20MixedDerivative (packet8UVScalarN D (g : ℂ)
            (packet9BareProfileFourier J (packet9InitialDensity D g)) L N)) atTop
            (𝓝 (gmt20MixedDerivative (packet8SignedUVScalar D g J L)))) := by
  obtain ⟨R, hR, H⟩ := packet9UV_supportedProfile_periodUniform D ε hε hsmall
  refine ⟨R, hR, fun g r hg hSupport a b ψ J₁ J₂ hPair => ?_⟩
  have hJ := packet9FourierSupportedIn_labelled (hSupport ⟨ψ, hPair⟩) a b
  exact (eventual_admissible_period D).mono fun _ hL =>
    (H hL.1 hL.2 hJ (packet9InitialDensity D g) (g : ℂ) hg).2.1

end TiltedIsing.Impl.RG.Weak51
