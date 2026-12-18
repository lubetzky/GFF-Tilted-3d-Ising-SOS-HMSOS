-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedFirstHigherTest
public import TiltedIsing.Impl.RG.RouteBProjectedOriginBilinearMass

/-! # The first smeared singleton on the physical run -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The shell-one singleton tests agree at every field degree from the
physical incoming disc and shell caps. Only the bilinear sector invokes
the bound, using the pinned mass of the untrimmed ordered field. -/
theorem packet8RouteBProjected_firstSingletonTest_of_discMass :
    ∃ κ₀ > (0 : ℝ), ∀ {F : Family} {β x y d : ℝ}
      {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
      (T : Packet8NativeTrajectoryAt hb hx w d), T.IsMatched →
      ∀ {κ ρ c₁ cΓ : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < ρ → 50 * Real.sqrt cΓ ≤ ρ →
      ∀ t : Fin 3,
      let D := physicalKernelChart (movingNativeChart T.outer) false
      let Y := packet8NativeRunYPhysical T
      let X := Y.toPrimitive
      let s := infraredScale D.shell 0
      JetKernelTreeShellControl (X.paired 0) κ s c₁ cΓ →
      ‖(1 + KernelChart.z (X.state 1).1)⁻¹‖ ≤ 17 / 16 →
      ∀ B : JetKernel D.p, X.sourcePrepared 0 [] = B.value →
      B.FiniteAt κ ρ s → c₁ / cΓ * (B.normAt κ ρ s).toReal ≤ 1 / 2 →
      (Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ s 0 z *
          ‖X.sourcePrepared 0 [(0,t)] z.1 z.2.1 z.2.2‖) →
      ∀ (r R : ℝ) (A : Pt → ℂ), RouteBBandProfile r A →
        r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8 →
      ∀ n, RouteBTestedEq R {q | momentumNorm ((movingNativeChart T.native).A (q.re, q.im)) ≤
          2 * infraredScale (movingNativeChart T.native).shell 0} n
        (routeBSmear₁ A t (X.sourcePrepared 1))
        (routeBSmear₁ A t (Y.withoutLocalMass.toPrimitive.sourcePrepared 1)) := by
  obtain ⟨κ₀, hκ₀, hBilinear⟩ := packet8RouteBProjected_firstBilinearTest_of_originMass
  refine ⟨κ₀, hκ₀, ?_⟩
  intro F β x y d hb hx w T hT κ ρ c₁ cΓ hκ hcap hρ hPrice t D Y X s G hInv
    B hOrd hB hSmall hDisc r R A hA hr n
  let ζ := 1 + KernelChart.z (X.state 1).1
  have hFrac : Real.sqrt cΓ / ρ ≤ 1 / 50 := (div_le_iff₀ hρ).mpr (by linarith)
  have hReserve (z : ℂ) (hz : ‖z⁻¹‖ ≤ 17 / 16) :
      Real.sqrt (‖z⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 ∧
      Real.sqrt (‖z⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    have hBound : Real.sqrt (‖z⁻¹‖ / 2) ≤ 3 / 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hz]⟩
    constructor <;> linarith only [hFrac, hBound]
  by_cases hn : n = 2
  · subst n
    obtain ⟨hSelf, hBranch⟩ := hReserve 1 (by norm_num)
    have hMass := orderedSingleton_originBilinearMass_of_discMass X 0 t G hρ hSelf hBranch
      B hOrd hB hSmall hDisc
    exact hBilinear T hT hκ hcap t hMass r R A hA hr
  · obtain ⟨hSelf, hBranch⟩ := hReserve ζ hInv
    have hHalf := X.orderedField_singleton_halfDiscMass_of_discMass 0 t G hκ hρ ζ
      (by linarith only [hInv]) hSelf hBranch B hOrd hB hSmall hDisc
    exact packet8RouteBProjected_firstNonbilinearTest_of_discMass T hT t hκ.le hρ
      (half_pos G.scale_pos) A hA.1 _ n hn hHalf

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
