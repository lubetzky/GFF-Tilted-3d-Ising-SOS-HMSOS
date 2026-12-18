-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardUVMixedRestart
public import TiltedIsing.Impl.RG.WardUVSingletonRestart
public import TiltedIsing.Impl.RG.WardUVSingletonCompact
import TiltedIsing.Impl.RG.UVPhysicalCompactBall
import all TiltedIsing.Impl.RG.TracedFourSourceFromUniformUV
import all TiltedIsing.Impl.RG.FiniteWindowJointAnalytic
import TiltedIsing.Impl.RG.WardMixedDerivative
import TiltedIsing.Impl.RG.ReferenceTerminalTailSmall

import all TiltedIsing.Impl.RG.WardUVRestartCompact

/-! # The retained normalized Ward mark cutoff limits on one disc -/

public section

open Filter Set
open scoped NNReal ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

/-- The mixed normalized mark has a fixed-period cutoff limit on one
coupling disc before the chart and the two source profiles. -/
theorem packet8WardUV_normalizedMixed_tendsto_on_compact
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ (D : AdaptedInfraredCutoffData),
      packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
      ∀ (g r : ℝ), ‖(g : ℂ)‖₊ < R →
      ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
        Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
        ∀ᶠ L : ℝ in atTop,
          let P := packet7C3Parameters D
          let c := packet7InitialRadius D
          let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
          let F := packet9BareProfileFourier J (packet9InitialDensity D g)
          let f₁ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
          let f₂ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
          let W N := packet7C3WardUVWeight D (g : ℂ) L N
            (packet8ChiralitySign a) (packet8ChiralitySign b) f₁ f₂
          ∀ S : Finset (Fin (4 * irDim c L)), S.Nonempty →
            ∃ z, Tendsto (fun N : ℤ => (basis _).coord S (W N).normalizedMarks.2.2)
              atTop (𝓝 z) := by
  obtain ⟨Ru, hRu, hCutoff⟩ :=
    packet8WardUV_coord_mixedDerivative_tendsto_on_compact (hi := hi) hlo hd₀ ε hε hsmall
  obtain ⟨Rv, hRv, hGuard⟩ := wardUVVacuum_eventually_ne_zero_on_compact (hi := hi)
    hlo hd₀ ε hε hsmall
  refine ⟨min Ru Rv, lt_min hRu hRv, ?_⟩
  intro D hWidth hDisc g r hg a b ψ J₁ J₂ hTests
  let c := packet7InitialRadius D
  have hu := hg.trans_le (min_le_left _ _)
  have hv := hg.trans_le (min_le_right _ _)
  filter_upwards [eventual_admissible_period D] with L hPeriod
  intro c' f₁ f₂ W' S hS
  let P := packet7C3Parameters D
  let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
  let F := packet9BareProfileFourier J (packet9InitialDensity D g)
  obtain ⟨hPos, hSide⟩ := hPeriod
  let X (N : ℤ) := gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
    (g : ℂ) F L N
  let W (N : ℤ) := packet7C3WardUVWeight D (g : ℂ) L N
    (packet8ChiralitySign a) (packet8ChiralitySign b) f₁ f₂
  let E := (basis (irDim c L)).coord S
  have hEq : (fun N => gmt20MixedDerivative (fun t => E (logNormalized (X N t)))) =ᶠ[atTop]
      (fun N => E (W N).normalizedMarks.2.2) := by
    filter_upwards [hGuard D hWidth hDisc hPos hSide (g : ℂ) hv] with N hN
    have hW : scalarPart (W N).ordinary ≠ 0 := hN
    have hX : scalarPart (X N 0) ≠ 0 := by
      change scalarPart (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
        (g : ℂ) F L N 0) ≠ 0
      rw [gmt20SignedUVWeight_zero]
      exact hW
    have hLog := FiniteWindow.packet9FiniteWindowCoordsAnalyticLogNormalized
      (FiniteWindow.gmt20SignedUVWeight_algCoordsAnalytic P packet7C3UVProfile c packet7Gaussian (g : ℂ) F L N) hX S
    rw [packet8WardMixedDerivative_eq_of_contDiffAt hLog.contDiffAt]
    exact (packet8WardSignedUVLog_normalizedDerivatives D g L hPos N a b J₁ J₂ E hW).2.2
  have hSupp : Packet9FourierSupportedIn r J :=
    packet9FourierSupportedIn_labelled (packet8TestPairs_subset_fourierSupportedPairs r ⟨ψ, hTests⟩) a b
  have hLimit := (hCutoff D hWidth hDisc hPos hSide hSupp (packet9InitialDensity D g) (g : ℂ) hu S hS.ne_empty).congr' hEq
  exact ⟨_, hLimit⟩

/-- Each of the two singleton normalized marks has a fixed-period
cutoff limit on a shared coupling disc. -/
theorem packet8WardUV_normalizedSingleton_tendsto_on_compact
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ (D : AdaptedInfraredCutoffData),
      packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
      ∀ (g r : ℝ), ‖(g : ℂ)‖₊ < R →
      ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
        Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
        ∀ᶠ L : ℝ in atTop,
          let P := packet7C3Parameters D
          let c := packet7InitialRadius D
          let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
          let F := packet9BareProfileFourier J (packet9InitialDensity D g)
          let f₁ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
          let f₂ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
          let W N := packet7C3WardUVWeight D (g : ℂ) L N
            (packet8ChiralitySign a) (packet8ChiralitySign b) f₁ f₂
          ∀ (i : Fin 2) (S : Finset (Fin (4 * irDim c L))), S.Nonempty →
            ∃ z, Tendsto (fun N : ℤ => (basis _).coord S
              (if i = 0 then (W N).normalizedMarks.1 else (W N).normalizedMarks.2.1))
              atTop (𝓝 z) := by
  obtain ⟨Ru, hRu, hCutoff⟩ :=
    packet8WardUV_coord_singletonDerivative_tendsto_on_compact (hi := hi) hlo hd₀ ε hε hsmall
  obtain ⟨Rv, hRv, hGuard⟩ := wardUVVacuum_eventually_ne_zero_on_compact (hi := hi)
    hlo hd₀ ε hε hsmall
  refine ⟨min Ru Rv, lt_min hRu hRv, ?_⟩
  intro D hWidth hDisc g r hg a b ψ J₁ J₂ hTests
  let c := packet7InitialRadius D
  have hu := hg.trans_le (min_le_left _ _)
  have hv := hg.trans_le (min_le_right _ _)
  filter_upwards [eventual_admissible_period D] with L hPeriod
  intro c' f₁ f₂ W' i S hS
  let P := packet7C3Parameters D
  let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
  let F := packet9BareProfileFourier J (packet9InitialDensity D g)
  obtain ⟨hPos, hSide⟩ := hPeriod
  let X (N : ℤ) := gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
    (g : ℂ) F L N
  let W (N : ℤ) := packet7C3WardUVWeight D (g : ℂ) L N
    (packet8ChiralitySign a) (packet8ChiralitySign b) f₁ f₂
  let E := (basis (irDim c L)).coord S
  let mark (N : ℤ) := if i = 0 then (W N).normalizedMarks.1 else (W N).normalizedMarks.2.1
  have hEq : (fun N => deriv (fun s => E (logNormalized (X N (Pi.single i s)))) 0) =ᶠ[atTop]
      (fun N => E (mark N)) := by
    filter_upwards [hGuard D hWidth hDisc hPos hSide (g : ℂ) hv] with N hN
    have hW : scalarPart (W N).ordinary ≠ 0 := hN
    have hMarks := packet8WardSignedUVLog_normalizedDerivatives D g L hPos N a b J₁ J₂ E hW
    change deriv (fun s => E (logNormalized (X N (Pi.single i s)))) 0 =
      E (if i = 0 then (W N).normalizedMarks.1 else (W N).normalizedMarks.2.1)
    by_cases hi : i = 0
    · have hs (s : ℂ) : Pi.single (0 : Fin 2) s = ![s, 0] := by
        ext k
        fin_cases k <;> simp
      rw [ite_eq_left hi, hi]
      simp only [hs]
      exact hMarks.1
    · have hi' : i = 1 := by omega
      have hs (s : ℂ) : Pi.single (1 : Fin 2) s = ![0, s] := by
        ext k
        fin_cases k <;> simp
      rw [ite_eq_right hi, hi']
      simp only [hs]
      exact hMarks.2.1
  have hSupp : Packet9FourierSupportedIn r J :=
    packet9FourierSupportedIn_labelled (packet8TestPairs_subset_fourierSupportedPairs r ⟨ψ, hTests⟩) a b
  have hLimit := (hCutoff D hWidth hDisc hPos hSide hSupp (packet9InitialDensity D g)
    (g : ℂ) hu i S hS.ne_empty).congr' hEq
  exact ⟨_, hLimit⟩

end TiltedIsing.Impl.RG.Weak51
