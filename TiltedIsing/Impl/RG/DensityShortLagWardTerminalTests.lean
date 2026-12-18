-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagChecklist
import TiltedIsing.Impl.RG.DensityWardComplexShellFromTerminals
import TiltedIsing.Impl.RG.DensityWardTestedTerminalVolumeFromReal
import TiltedIsing.Impl.Reference.C3WardPuncturedTest

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1 GMT20Parameters TwoBlock

/-- On the half disc the continued fixed-stop limits telescope to the
holomorphic sum of the same signed plane shell tests. -/
theorem packet8_shortLagTerminalTests_of_signedVolumeLimits {ι : Type*}
    (D : ι → AdaptedInfraredCutoffData) {r R s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (S : ι → ℤˣ → ℂ → ℕ → (ℝ × ℝ) → ℂ)
    (hData : ∀ i w (φ : (ℝ × ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball (0 : ℝ × ℝ) R \ {0} →
      ∀ (J₁ J₂ : (ℝ × ℝ) → ℂ), ContDiff ℝ ∞ J₁ → ContDiff ℝ ∞ J₂ →
        HasCompactSupport J₁ → HasCompactSupport J₂ → tsupport J₂ ⊆ ball 0 R \ {0} →
        (∀ p, J₁ (-p) * J₂ p = (φ p : ℂ)) →
        let G := packet7C3Parameters (D i)
        let c := packet7InitialRadius (D i)
        let V g := gmt20NativePotential G packet7C3UVProfile c packet7Gaussian g
        let a₁ L := packet7C3WardPeriodizedFourier (D i) L (J₁ ∘ G.chartInv)
        let a₂ L := packet7C3WardPeriodizedFourier (D i) L (J₂ ∘ G.chartInv)
        let A g L := packet7C3WardAbsorbedMarks (D i) g L w w (a₁ L) (a₂ L)
        let T L j g := packet7C3WardTestedTerminalScalar (D i) g L w w (a₁ L) (a₂ L) j
        let SL L j g := packet7C3WardTestedShellScalar (D i) g L w w (a₁ L) (a₂ L) j
        ∃ M ≥ 0, ∃ realTerminal : ℕ → ℝ → ℂ,
          (∀ j, ∀ᶠ L : ℝ in atTop, AnalyticOnNhd ℂ (T L j) (ball 0 (2*r)) ∧
            ∀ g ∈ ball (0 : ℂ) (2*r), ‖T L j g‖ ≤ M * decay (1/2)^j) ∧
          (∀ j (t : ℝ), |t| < s → Tendsto (fun L => T L j t) atTop (𝓝 (realTerminal j t))) ∧
          (∀ g ∈ ball (0 : ℂ) r, ∀ j, ∀ᶠ L : ℝ in atTop,
            ‖G.scalarRatio (limitLocalValues c (V g j))‖ < 1 ∧ scalarPart (V g j L) = 0 ∧
            scalarPart (packet7C3WardAbsorbedWeight (D i) g L j (A g L j)).ordinary ≠ 0 ∧
            scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance (D i) L j)
              (V g j L) (A g L j)).ordinary ≠ 0) ∧
          (∀ g ∈ ball (0 : ℂ) r, ∀ j, Integrable (fun p => φ p • S i w g j p) ∧
            Tendsto (fun L => SL L j g) atTop (𝓝 (∫ p, φ p • S i w g j p)))) :
    Packet8ShortLagTerminalTests r R S := by
  intro i w φ hφ hc hSupport
  let ψ : (ℝ × ℝ) → ℂ := fun p => φ p
  have hSupp : Function.support ψ = Function.support φ := by
    ext p
    simp [ψ, Function.mem_support]
  have hTop : tsupport ψ = tsupport φ := congrArg closure hSupp
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hc₁, hc₂, hSupp₂, _, _, hRead⟩ :=
    packet7C3WardFourierProfiles_of_puncturedTest isOpen_ball ψ
      (Complex.ofRealCLM.contDiff.comp hφ) (by simpa only [HasCompactSupport, hTop] using hc)
      (hTop.symm ▸ hSupport)
  obtain ⟨M, hM, realTerminal, hFinite, hReal, hGuard, hShell⟩ :=
    hData i w φ hφ hc hSupport J₁ J₂ hJ₁ hJ₂ hc₁ hc₂ hSupp₂ hRead
  have hHalf : 2 * r / 2 = r := by ring
  have hL := testedWardTerminalVolume_halfDisc_of_realLimits (D i) w w J₁ J₂
    (show 0 < 2*r by positivity) hs hM realTerminal hFinite hReal
  rw [hHalf] at hL
  obtain ⟨terminal, hLimit, hBound, hAnalytic⟩ := hL
  let G := packet7C3Parameters (D i)
  obtain ⟨hSL, _, _, _, hSum⟩ := testedWardComplexShellSum_of_adjacentHalfRateTerminals
    (D i) w w (J₁ ∘ G.chartInv) (J₂ ∘ G.chartInv) r M hM terminal hGuard hLimit hBound hAnalytic
  refine ⟨terminal 0, hAnalytic 0, fun g hg => ((hSum g hg).2.2).congr_fun ?_⟩
  intro j
  exact tendsto_nhds_unique (hShell g hg j).2 (hSL g hg j)

end TiltedIsing.Impl.RG.Weak51
