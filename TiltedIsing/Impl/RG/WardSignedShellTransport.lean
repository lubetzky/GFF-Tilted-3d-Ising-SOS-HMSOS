-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardSignedPrefixDerivative
public import TiltedIsing.Impl.RG.WardUVRestartGerm
public import TiltedIsing.Impl.RG.WardUVSingletonRestart
import TiltedIsing.Impl.RG.WardUVMixedRestart
import TiltedIsing.Impl.RG.UVCompactSmoothedPairBound
import all TiltedIsing.Impl.RG.TracedFourSourceFromUniformUV
import TiltedIsing.Impl.RG.ReferenceTerminalTailSmall
import TiltedIsing.Impl.Reference.PositionTargetSupport
import all TiltedIsing.Impl.Reference.SelectedCenteredResponse

/-! # Eventual transport of the signed Ward shell scalar -/

public section

open Filter Set
open scoped NNReal Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock Packet7R1 GMT20Parameters

attribute [local instance] responseFinite responseRing responseAlgebra responseAddGroup
  responseContinuousSMul

private theorem uvMarkLimit_scalar_zero {m : ℕ} (A : ℤ → Alg m)
    (hA : ∀ N, scalarPart (A N) = 0) : scalarPart (packet7C3UVMarkLimit A) = 0 := by
  classical
  unfold packet7C3UVMarkLimit
  rw [map_sum, Finset.sum_eq_single ∅]
  · simp only [map_smul, smul_eq_mul]
    have hlim : limUnder atTop (fun N : ℤ => (basis m).coord ∅ (A N)) = 0 :=
      ((tendsto_const_nhds (x := (0 : ℂ))).congr' (Eventually.of_forall fun N => (hA N).symm)).limUnder_eq
    rw [hlim, zero_mul]
  · intro S _ hS
    have hzero : scalarPart (basis m S) = 0 := by
      simp [scalarPart, Module.Basis.coord_apply, hS]
    rw [map_smul, hzero, smul_zero]
  · simp

private theorem uvAbsorbedMarks_scalar_zero (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (ω₁ ω₂ : ℤˣ) (f₁ f₂ : (ℤ × ℤ) → ℂ) :
    let A := packet7C3WardAbsorbedMarks D g L ω₁ ω₂ f₁ f₂ 0
    scalarPart A.1 = 0 ∧ scalarPart A.2.1 = 0 ∧ scalarPart A.2.2 = 0 := by
  intro A
  let W (N : ℤ) := packet7C3WardUVWeight D g L N ω₁ ω₂ f₁ f₂
  have hM (N : ℤ) : scalarPart ((W N).normalizedMarks.2.2) = 0 := by
    unfold Packet7C3MarkedWeight.normalizedMarks
    rw [map_sub, scalarPart_algebraMap, sub_self]
  simp only [A, packet7C3WardAbsorbedMarks]
  exact ⟨uvMarkLimit_scalar_zero (fun N => (W N).normalizedMarks.1)
      (fun N => scalarPart_gmt20NativeLogInsertion (W N).ordinary (W N).left),
    uvMarkLimit_scalar_zero (fun N => (W N).normalizedMarks.2.1)
      (fun N => scalarPart_gmt20NativeLogInsertion (W N).ordinary (W N).right),
    uvMarkLimit_scalar_zero (fun N => (W N).normalizedMarks.2.2) hM⟩

/-- On one chart the labelled Ward scalar is the actual signed derivative
at every fixed shell. All tests and depths use the same coupling disc. -/
theorem packet8Ward_signedShell_eventually_eq_on_disc (D : AdaptedInfraredCutoffData)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R > (0 : ℝ), ∀ (g r : ℝ), |g| < R →
      (∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) →
      ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
        Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
        let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
        ∀ j, packet9ShellScalarAt D g J j =ᶠ[atTop] fun L =>
          packet7C3WardTestedShellScalar D (g : ℂ) L
            (packet8ChiralitySign a) (packet8ChiralitySign b)
            (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁))
            (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)) j := by
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  have hp : 0 < c / 2 := (packet7C3_selectedTopCarrier D).1
  obtain ⟨Rg, hRg, hGerm⟩ := packet8WardUV_retainedGerm_on_compact hp P.discriminant_pos
    ε hε hsmall (packet9UV_compactSmoothedPairBound (Icc (c/2) (c/2))
      isCompact_Icc (fun _ h => hp.trans_le h.1) ε hε hsmall)
  obtain ⟨R₁, hR₁, hSingle⟩ := packet8WardUV_singletonRestart_on_disc D ε hε hsmall
  obtain ⟨R₂, hR₂, hDouble⟩ := packet8WardUV_mixedRestart_on_disc D ε hε hsmall
  obtain ⟨Ra, hRa, hAnalytic⟩ :=
    packet9ShellScalarFun_eventually_analyticAt_of_supportedProfiles D ε hε hsmall
  refine ⟨min (min R₁ R₂) (min (Rg : ℝ) (Ra : ℝ)),
    lt_min (lt_min hR₁ hR₂) (lt_min (NNReal.coe_pos.mpr hRg) (NNReal.coe_pos.mpr hRa)), ?_⟩
  intro g r hg hVac a b ψ J₁ J₂ hTests J j
  have hg₁ := (hg.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hg₂ := (hg.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hgR : ‖(g : ℂ)‖₊ < Rg := by
    exact NNReal.coe_lt_coe.mp (by
      simpa only [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs] using
        (hg.trans_le (min_le_right _ _)).trans_le (min_le_left _ _))
  have hgA : ‖(g : ℂ)‖₊ < Ra := by
    exact NNReal.coe_lt_coe.mp (by
      simpa only [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs] using
        (hg.trans_le (min_le_right _ _)).trans_le (min_le_right _ _))
  have hJ : Packet9FourierSupportedIn r J :=
    packet9FourierSupportedIn_labelled (packet8TestPairs_subset_fourierSupportedPairs r ⟨ψ, hTests⟩) a b
  have hVacPrefix : ∀ᶠ L : ℝ in atTop, ∀ k ∈ Finset.range (j + 1),
      nativeReceivingVacuum D (g : ℂ) L k ≠ 0 :=
    (eventually_all_finset _).mpr fun k _ => hVac k
  filter_upwards [eventual_admissible_period D, hVacPrefix,
    hSingle g r hg₁ a b ψ J₁ J₂ hTests, hDouble g r hg₂ a b ψ J₁ J₂ hTests,
    hAnalytic g hgA hVac hJ j] with L hL hVacs hS hM hAnal
  obtain ⟨hV, hScalar⟩ := hGerm D ⟨le_rfl, le_rfl⟩ le_rfl hL.1 hL.2 J
    (packet9InitialDensity D g) (g : ℂ) hgR
  let V := gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian (g : ℂ)
    (packet9BareProfileFourier J (packet9InitialDensity D g)) L
  let A := packet7C3WardAbsorbedMarks D (g : ℂ) L (packet8ChiralitySign a)
    (packet8ChiralitySign b) (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁))
    (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)) 0
  have hJets := packet8Ward_derivatives_of_coordinateValues V A.1 A.2.1 A.2.2 hV (by
    intro S
    dsimp only
    by_cases hS₀ : S = ∅
    · subst S
      obtain ⟨h₁, h₂, h₃⟩ := uvAbsorbedMarks_scalar_zero D (g : ℂ) L (packet8ChiralitySign a)
        (packet8ChiralitySign b) (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁))
        (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂))
      have hVec₁ (s : ℂ) : (Pi.single (0 : Fin 2) s) = ![s, 0] := by
        ext i
        fin_cases i <;> simp
      have hVec₂ (s : ℂ) : (Pi.single (1 : Fin 2) s) = ![0, s] := by
        ext i
        fin_cases i <;> simp
      have hLine₁ : Tendsto (fun s : ℂ => ![s, 0]) (𝓝 0) (𝓝 0) := by
        simp only [← hVec₁]
        let T := ContinuousLinearMap.single ℂ (fun _ : Fin 2 => ℂ) (0 : Fin 2)
        have h := (T.continuous.continuousAt (x := (0 : ℂ))).tendsto
        rw [map_zero] at h
        exact h
      have hLine₂ : Tendsto (fun s : ℂ => ![0, s]) (𝓝 0) (𝓝 0) := by
        simp only [← hVec₂]
        let T := ContinuousLinearMap.single ℂ (fun _ : Fin 2 => ℂ) (1 : Fin 2)
        have h := (T.continuous.continuousAt (x := (0 : ℂ))).tendsto
        rw [map_zero] at h
        exact h
      change deriv (fun s => scalarPart (V ![s, 0])) 0 = scalarPart A.1 ∧
        deriv (fun t => scalarPart (V ![0, t])) 0 = scalarPart A.2.1 ∧
        gmt20MixedDerivative (fun v => scalarPart (V v)) = scalarPart A.2.2
      have hz₁ : (fun s => scalarPart (V ![s, 0])) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := hLine₁.eventually hScalar
      have hz₂ : (fun t => scalarPart (V ![0, t])) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := hLine₂.eventually hScalar
      have hz₃ : (fun v => scalarPart (V v)) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := hScalar
      rw [h₁, h₂, h₃, hz₁.deriv_eq, hz₂.deriv_eq, deriv_const]
      refine ⟨rfl, rfl, ?_⟩
      rw [gmt20MixedDerivative, (hz₃.iteratedFDeriv ℂ 2).self_of_nhds,
        iteratedFDeriv_const_of_ne (by decide)]
      rfl
    · have h₁ := hS 0 S (Finset.nonempty_iff_ne_empty.mpr hS₀)
      have h₂ := hS 1 S (Finset.nonempty_iff_ne_empty.mpr hS₀)
      have hVec₁ (s : ℂ) : (Pi.single (0 : Fin 2) s) = ![s, 0] := by
        ext i
        fin_cases i <;> simp
      have hVec₂ (s : ℂ) : (Pi.single (1 : Fin 2) s) = ![0, s] := by
        ext i
        fin_cases i <;> simp
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [hVec₁, hVec₂, ite_eq_right hne] at h₁ h₂
      exact ⟨h₁, h₂, hM S (Finset.nonempty_iff_ne_empty.mpr hS₀)⟩)
  exact packet8Ward_signedShell_eq_of_uvDerivatives D g hL.1 j a b J₁ J₂ hV hScalar
    hJets.1 hJets.2.1 hJets.2.2 (fun k hk => hVacs k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) hAnal

end TiltedIsing.Impl.RG.Weak51
