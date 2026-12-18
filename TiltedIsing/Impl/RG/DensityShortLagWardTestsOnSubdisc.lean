-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagWardFromShellLimits
public import TiltedIsing.Impl.RG.DensityShortLagWardMovingColumns
public import TiltedIsing.Impl.RG.DensityWardSelectedAnchoredShellLimit
import TiltedIsing.Impl.RG.DensityWardAnchoredCalibratedLimit
import Mathlib.Tactic

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT17Printed GMT20Parameters Packet7R1
open FiniteWindow FiniteWindow.TwoRun FiniteWindow.TwoRun.PlaneContract

/-- Derive the Ward tests on any subdisc inside the endpoint and shell bounds. -/
theorem packet8_shortLagWardTests_of_selectedAnchoredRows_onSubdisc
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (hPrinted : GMT17Proposition10Input)
    (hVacCap : s.val ≤ (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose)
    (hCarryCap : s.val ≤ (selectedNativeAllDepthComparison_of_proposition10 support hsupport hPrinted).choose)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P))
    (i₀ : W.weights × DressedSourceParameter s.val b) (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64) {rNative : ℝ} (hrNative : 0 < rNative) (R : ℝ) :
    let I := W.weights × DressedSourceParameter s.val b
    let D := packet7C3SelectedChart P
    let c i := packet7InitialRadius (D i) / 2
    let endpoints := packet8_shortLagWardEndpointTests_of_selectedMember P
      (fun i => (packet7C3Parameters (D i)).toWard 0) hrNative R
    let uv := endpoints.choose_spec.2.2.choose
    let A := endpoints.choose_spec.2.2.choose_spec.choose
    ∃ r₀ > 0, r₀ ≤ endpoints.choose ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (μ : I → ℤˣ → ℂ → ℕ → ℝ → VectorMeasure (Pos 0 2) ℂ)
        (ν : I → ℤˣ → ℂ → ℕ → VectorMeasure (Pos 0 2) ℂ)
        [∀ i w g j L, IsFiniteMeasure (μ i w g j L).variation]
        [∀ i w g j, IsFiniteMeasure (ν i w g j).variation],
        (∀ i w g, g ∈ ball (0 : ℂ) r → ∀ j,
          Tendsto (fun L => (μ i w g j L).etvDist (ν i w g j)) atTop (𝓝 0) ∧
          ∀ᶠ L : ℝ in atTop, ∀ n : ℤ × ℤ,
            let p := packet7C3WardPeriodicMode (c i * L) n
            ((L : ℂ)^2)⁻¹ * packet7C3WardTestedShellScalar (D i) g L w w
              (Pi.single (-n) 1) (Pi.single n 1) j =
              p8IndexedFourierChildReadout (μ i w g j L)
                (Sum.elim Fin.elim0 fun l => if l = 0 then -p else p)) →
        let S i w g j := packet8AnchoredWardShellProfile (c i) (ν i w g j)
        (∀ i w g j, Continuous (S i w g j)) ∧
          Packet8ShortLagTerminalTests r R S ∧ Packet8ShortLagRealWard R r uv A S := by
  intro I D c endpoints uv A
  obtain ⟨d, hd, hTests⟩ := packet8_shortLagWardTests_of_selectedShellLimits P hsupport hPrinted
    hVacCap hCarryCap hRate i₀ ε hε hsmall
  obtain ⟨e, he, hShell⟩ := packet8_selectedShortLagShellLimit_of_singletonRead P
  let r₀ := min endpoints.choose (min d e)
  have hr₀ : 0 < r₀ := lt_min endpoints.choose_spec.1 (lt_min hd he)
  refine ⟨r₀, hr₀, min_le_left .., ?_⟩
  intro r hr hrr₀ μ ν hμ hν hRows S
  have hrEnd : r ≤ endpoints.choose := hrr₀.trans (min_le_left ..)
  have hSub : ball (0 : ℂ) r ⊆ ball 0 endpoints.choose := ball_subset_ball hrEnd
  refine ⟨fun i w g j => continuous_packet8AnchoredWardShellProfile (c i) (ν i w g j), ?_⟩
  obtain ⟨_, _, hWard, _, hUV⟩ := endpoints.choose_spec.2.2.choose_spec.choose_spec
  apply hTests hr (hrr₀.trans ((min_le_right ..).trans (min_le_left d e))) uv A S hWard
  · intro i w J₁ J₂ hc₁ hc₂ φ hφ hc g hg
    let J : Fin 2 → (ℝ × ℝ) → ℂ := ![J₁, J₂]
    have hJ (k : Fin 2) : HasCompactSupport (J k) := by
      fin_cases k <;> assumption
    exact hUV i w J hJ hφ hc g (hSub hg)
  · intro i w φ hφ hc _ J₁ J₂ _ _ hc₁ hc₂ _ hPair a₁ a₂ g hg j
    obtain ⟨hLimit, hRead⟩ := hRows i w g hg j
    exact hShell i g (ball_subset_ball
      (hrr₀.trans ((min_le_right ..).trans (min_le_right d e))) hg) w j
      φ hφ.continuous hc J₁ J₂ hc₁ hc₂ hPair (μ i w g j) (ν i w g j) hLimit
      (hRead.mono fun L h n _ => h n)

end TiltedIsing.Impl.RG.Weak51
