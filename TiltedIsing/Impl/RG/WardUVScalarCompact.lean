-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardUVCutoffTransport
import TiltedIsing.Impl.RG.UVScalarSupportedCompact
import TiltedIsing.Impl.RG.UVCompactSmoothedPairBound
import TiltedIsing.Impl.RG.ReferenceTerminalTailSmall
import all TiltedIsing.Impl.RG.TracedFourSourceFromUniformUV
import TiltedIsing.Impl.RG.UVPhysicalCompactBall

/-! # The tested Ward UV derivative on compact chart families -/

public section

open Filter Set
open scoped NNReal ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

/-- The marked Ward scalar has the signed UV mixed derivative as its cutoff
limit. The coupling disc is chosen before either test profile, and the
natural cutoffs used in the Ward volume limit give the same limit. -/
theorem packet8WardUV_cutoff_tendsto_on_compact
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ (D : AdaptedInfraredCutoffData),
      packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
      ∀ (g r : ℝ), ‖(g : ℂ)‖₊ < R →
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
  have hSmooth := packet9UV_compactSmoothedPairBound (Icc lo hi) isCompact_Icc
    (fun _ h => hlo.trans_le h.1) ε hε hsmall
  obtain ⟨Rv, hRv, hVac⟩ := packet9UV_physicalRescaledBall_on_compact hlo hd₀ ε hε hsmall hSmooth
  obtain ⟨Ru, hRu, hUV⟩ := packet9UVScalar_supported_on_compact (hi := hi) hlo hd₀ ε hε hsmall
  refine ⟨min Ru Rv, lt_min hRu hRv, ?_⟩
  intro D hWidth hDisc g r hg a b ψ J₁ J₂ hPair
  let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
  have hSupport : Packet9FourierSupportedIn r J :=
    packet9FourierSupportedIn_labelled (packet8TestPairs_subset_fourierSupportedPairs r ⟨ψ, hPair⟩) a b
  filter_upwards [(hUV D hWidth hDisc hSupport g (hg.trans_le (min_le_left _ _))),
    eventual_admissible_period D] with L hLuv hL
  intro J' W
  have hLpos : 0 < L := hL.1
  obtain ⟨δ, _, B, hV, _⟩ := hVac D hWidth hDisc hLpos hL.2
    (fun _ : Fin 1 => (1 : ℤˣ)) (fun _ => (0, 0))
  have hgV : ((g : ℂ), (0 : Fin 1 → ℂ)) ∈ Metric.eball 0 (Rv : ℝ≥0∞) := by
    apply mem_eball_zero_iff.mpr
    rw [enorm_eq_nnnorm, ENNReal.coe_lt_coe, Prod.nnnorm_def, nnnorm_zero, max_eq_left zero_le]
    exact hg.trans_le (min_le_right _ _)
  have heq : (fun N : ℤ => gmt20MixedDerivative (packet8UVScalarN D (g : ℂ)
      (packet9BareProfileFourier J' (packet9InitialDensity D g)) L N)) =ᶠ[atTop]
      fun N => scalarPart (W N).mixedLog := by
    filter_upwards [hV] with N hN
    have hOrd := hN _ hgV
    rw [smul_zero, gmt20SignedUVWeight_zero] at hOrd
    exact packet8WardUV_mixedDerivative_eq_of_nonzeroVacuum D g L hLpos N a b J₁ J₂
      hOrd
  have hlim : Tendsto (fun N : ℤ => scalarPart (W N).mixedLog) atTop
      (𝓝 (packet9UVScalarAt D g J' L)) := hLuv.2.congr' heq
  exact ⟨hlim, (hlim.comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun N : ℕ => (N : ℤ)) atTop atTop)).limUnder_eq⟩

end TiltedIsing.Impl.RG.Weak51
