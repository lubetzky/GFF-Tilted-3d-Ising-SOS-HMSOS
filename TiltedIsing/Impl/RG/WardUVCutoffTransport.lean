-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardUVLogTransport
public import TiltedIsing.Impl.RG.ReferenceTerminalTailDefs
import TiltedIsing.Impl.Reference.C3WardUVDiscGuard
import TiltedIsing.Impl.RG.TracedFourSourceFromUniformUV
import TiltedIsing.Impl.RG.ReferenceTerminalTailSmall

/-! # UV-first mixed Ward limits on a common disc -/

public section

open Filter Set
open scoped NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

/-- The marked Ward scalar has the signed UV mixed derivative as its cutoff
limit. The coupling disc is chosen before either test profile, and the
natural cutoffs used in the Ward volume limit give the same limit. -/
theorem packet8WardUV_cutoff_tendsto_on_disc (D : AdaptedInfraredCutoffData)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R : ℝ, 0 < R ∧ ∀ (g r : ℝ), |g| < R →
      ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
        Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
        ∀ᶠ L : ℝ in atTop,
          let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
          let W (N : ℤ) := packet7C3WardUVWeight D (g : ℂ) L N
            (packet8ChiralitySign a) (packet8ChiralitySign b)
            (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁))
            (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂))
          Tendsto (fun N : ℤ => scalarPart (W N).mixedLog) atTop
            (𝓝 (packet9UVScalarAt D g J L)) ∧
          limUnder atTop (fun N : ℕ => scalarPart (W N).mixedLog) =
            packet9UVScalarAt D g J L := by
  obtain ⟨Ru, hRu, hUV⟩ := packet8UV_interchange_of_supportedTestPairs D ε hε hsmall
  obtain ⟨Rv, hRv, L₀, N₀, hVac⟩ := packet7C3WardUVVacuum_ne_zero_on_disc D
  refine ⟨min (Ru : ℝ) Rv, lt_min (NNReal.coe_pos.mpr hRu) hRv, ?_⟩
  intro g r hg a b ψ J₁ J₂ hPair
  have hu : ‖(g : ℂ)‖₊ < Ru := NNReal.coe_lt_coe.mp (by
    rw [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs]
    exact hg.trans_le (min_le_left _ _))
  have hv : (g : ℂ) ∈ Metric.ball (0 : ℂ) Rv := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact hg.trans_le (min_le_right _ _)
  filter_upwards [hUV g r hu (packet8TestPairs_subset_fourierSupportedPairs r) a b ψ J₁ J₂ hPair,
    eventually_ge_atTop (max 1 L₀)] with L hLuv hL
  intro J W
  have hLpos : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have heq : (fun N : ℤ => gmt20MixedDerivative (packet8UVScalarN D (g : ℂ)
      (packet9BareProfileFourier J (packet9InitialDensity D g)) L N)) =ᶠ[atTop]
      fun N => scalarPart (W N).mixedLog := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    exact packet8WardUV_mixedDerivative_eq_of_nonzeroVacuum D g L hLpos N a b J₁ J₂
      (hVac L ((le_max_right _ _).trans hL) N hN g hv)
  have hlim : Tendsto (fun N : ℤ => scalarPart (W N).mixedLog) atTop
      (𝓝 (packet9UVScalarAt D g J L)) := hLuv.congr' heq
  exact ⟨hlim, (hlim.comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun N : ℕ => (N : ℤ)) atTop atTop)).limUnder_eq⟩

end TiltedIsing.Impl.RG.Weak51
