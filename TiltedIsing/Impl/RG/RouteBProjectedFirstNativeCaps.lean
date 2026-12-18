-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedFirstSingletonTest

/-! # Shell-one tests in the native shell and field units -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The physical singleton base in the receiving region consumed by the
next native shell. The incoming disc is on the actual corrected word. -/
theorem packet8RouteBProjected_firstSingletonTest_of_nativeCaps :
    ∃ κ₀ > (0 : ℝ), ∀ {F : Family} {β x y d : ℝ}
      {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
      (T : Packet8NativeTrajectoryAt hb hx w d), T.IsMatched →
      ∀ {κ ρ c₁ cΓ : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < ρ → 50 * Real.sqrt cΓ ≤ ρ →
      SourceRGShellBounds T.native 0 κ c₁ cΓ (T.shells 0) →
      ‖(T.prescription.normalization 0)⁻¹‖ ≤ 17 / 16 →
      T.compensated.FiniteAt κ ρ (infraredScale T.native.shell 0) →
      c₁ / cΓ * (T.compensated.normAt κ ρ (infraredScale T.native.shell 0)).toReal ≤ 1 / 2 →
      ∀ t : Fin 3,
      (Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (infraredScale T.native.shell 0) 0 z *
          ‖T.correctedSource [(0,t)] z.1 z.2.1 z.2.2‖) →
      ∀ (r R : ℝ) (A : Pt → ℂ), RouteBBandProfile r A →
        r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8 →
      ∀ n, let Y := packet8NativeRunYPhysical T
      RouteBTestedEq R (jetAdaptedLowRegion T.native 1) n
        (routeBSmear₁ A t (Y.toPrimitive.sourcePrepared 1))
        (routeBSmear₁ A t (Y.withoutLocalMass.toPrimitive.sourcePrepared 1)) := by
  obtain ⟨κ₀, hκ₀, hBase⟩ := packet8RouteBProjected_firstSingletonTest_of_discMass
  refine ⟨κ₀, hκ₀, ?_⟩
  intro F β x y d hb hx w T hT κ ρ c₁ cΓ hκ hcap hρ hPrice hShell hInv hOrd hSmall
    t hDisc r R A hA hr n Y
  let X := Y.toPrimitive
  have hPair := (p8YPhysical_state_of_isMatched T hT 0).2
  obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl (X.paired 0) κ
      (infraredScale T.native.shell 0) c₁ cΓ) := hPair.symm ▸ hShell.1.2
  have hZ : ‖(1 + KernelChart.z (X.state 1).1)⁻¹‖ ≤ 17 / 16 := by
    rw [(p8YPhysical_state_of_isMatched T hT 1).1, T.nativeState_ratio_eq hT 1]
    exact hInv
  have hU : X.sourcePrepared 0 [] = T.compensated.value :=
    packet8NativeRunYPhysical_prepared_zero T hT []
  have hSeed : Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale T.native.shell 0) 0 z *
        ‖X.sourcePrepared 0 [(0,t)] z.1 z.2.1 z.2.2‖) := by
    simpa only [X, Y, packet8NativeRunYPhysical_prepared_zero T hT] using hDisc
  have h := hBase T hT hκ hcap hρ hPrice t G hZ T.compensated hU hOrd hSmall hSeed r R A hA hr n
  have hScale : infraredScale (movingNativeChart T.native).shell 0 =
      infraredScale T.native.shell 1 := by
    change (T.native.shell.dStar.val / 2) / (2 : ℝ)^0 =
      T.native.shell.dStar.val / (2 : ℝ)^1
    norm_num
  have hAchart : (movingNativeChart T.native).A = T.native.A := rfl
  simpa only [hScale, hAchart, jetAdaptedLowRegion] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
