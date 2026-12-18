-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardUVSingletonCutoff
public import TiltedIsing.Impl.RG.WardUVNormalizedTransport
public import TiltedIsing.Impl.RG.WardUVCutoffTransport
public import TiltedIsing.Impl.Reference.C3WardAbsorbed
import TiltedIsing.Impl.RG.ReferenceTerminalTailSmall
import all TiltedIsing.Impl.RG.TracedFourSourceFromUniformUV
import TiltedIsing.Impl.RG.ReferenceTerminalTailClause
import TiltedIsing.Impl.Reference.C3WardUVDiscGuard

/-! # The singleton retained UV restart on the signed Ward profiles -/

public section

open Filter
open scoped NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

/-- Both singleton derivatives of a nonempty coordinate of the signed UV
restart agree with the corresponding depth-zero Ward marks. -/
theorem packet8WardUV_singletonRestart_on_disc (D : AdaptedInfraredCutoffData)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R > (0 : ℝ), ∀ (g r : ℝ), |g| < R →
      ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
        Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
        ∀ᶠ L : ℝ in atTop,
          let P := packet7C3Parameters D
          let c := packet7InitialRadius D
          let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
          let F := packet9BareProfileFourier J (packet9InitialDensity D g)
          let f₁ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
          let f₂ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
          let A := packet7C3WardAbsorbedMarks D (g : ℂ) L
            (packet8ChiralitySign a) (packet8ChiralitySign b) f₁ f₂ 0
          ∀ (i : Fin 2) (S : Finset (Fin (4 * irDim c L))), S.Nonempty →
            deriv (fun s => (basis _).coord S
              (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian (g : ℂ) F L
                (Pi.single i s))) 0 =
            (basis _).coord S (if i = 0 then A.1 else A.2.1) := by
  obtain ⟨Ru, hRu, hCutoff⟩ := packet8WardUV_coord_singletonDerivative_tendsto_on_disc D ε hε hsmall
  obtain ⟨Rv, hRv, L₀, N₀, hGuard⟩ := packet7C3WardUVVacuum_ne_zero_on_disc D
  let c := packet7InitialRadius D
  refine ⟨min (Ru : ℝ) Rv, lt_min (NNReal.coe_pos.mpr hRu) hRv, ?_⟩
  intro g r hg a b ψ J₁ J₂ hTests
  have hu : ‖(g : ℂ)‖₊ < Ru := NNReal.coe_lt_coe.mp (by
    rw [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs]
    exact hg.trans_le (min_le_left _ _))
  have hv : (g : ℂ) ∈ Metric.ball (0 : ℂ) Rv := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact hg.trans_le (min_le_right _ _)
  filter_upwards [eventually_ge_atTop L₀, eventual_admissible_period D] with L hL hPeriod
  intro P c' J F f₁ f₂ A i S hS
  obtain ⟨hPos, hSide⟩ := hPeriod
  let X (N : ℤ) := gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
    (g : ℂ) F L N
  let W (N : ℤ) := packet7C3WardUVWeight D (g : ℂ) L N
    (packet8ChiralitySign a) (packet8ChiralitySign b) f₁ f₂
  let E := (basis (irDim c L)).coord S
  let mark (N : ℤ) := if i = 0 then (W N).normalizedMarks.1 else (W N).normalizedMarks.2.1
  have hEq : (fun N => deriv (fun s => E (logNormalized (X N (Pi.single i s)))) 0) =ᶠ[atTop]
      (fun N => E (mark N)) := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hW : scalarPart (W N).ordinary ≠ 0 := hGuard L hL N hN g hv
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
  have hLimit := (hCutoff hPos hSide hSupp (packet9InitialDensity D g)
    (g : ℂ) hu i S hS.ne_empty).congr' hEq
  have hMark : (if i = 0 then A.1 else A.2.1) = packet7C3UVMarkLimit mark := by
    change (if i = 0 then A.1 else A.2.1) =
      packet7C3UVMarkLimit (fun N =>
        if i = 0 then (W N).normalizedMarks.1 else (W N).normalizedMarks.2.1)
    by_cases hi : i = 0
    · simp only [ite_eq_left hi]
      rfl
    · simp only [ite_eq_right hi]
      rfl
  rw [hMark]
  change _ = E (packet7C3UVMarkLimit mark)
  unfold packet7C3UVMarkLimit
  rw [map_sum, Finset.sum_eq_single S]
  · simpa only [E, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] using hLimit.limUnder_eq.symm
  · intro T _ hTS
    simp [E, Module.Basis.coord_apply, Ne.symm hTS]
  · simp

end TiltedIsing.Impl.RG.Weak51
