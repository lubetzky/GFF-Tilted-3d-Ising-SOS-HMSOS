-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusTrack
import Mathlib.Tactic

/-! # Torus track bounds: bookkeeping

`NativePositionTorusTrackBoundsAt` is antitone in the step constants: it
gets weaker as the activity constant `θ` and the Gram constant `Γ` decrease
and as the spatial cap `κ₀` increases. This lets the bounds produced with
the constants of one step theorem feed a step theorem with other constants.
-/

public section

open Filter
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- **Monotonicity of the torus bounds in the step constants.** -/
theorem NativePositionTorusTrackBoundsAt.mono
    {base : Σ I : Fin 2 → Type, NativePositionWordLabels I}
    {D : AdaptedInfraredCutoffData} {g : ℂ} {θ θ' Γ Γ' κ₀ κ₀' : ℝ} {j₀ j : ℕ}
    {U : ℝ → NativePositionWords (nativePositionTrackLabels base j).2}
    (hθθ : θ ≤ θ') (hΓΓ : Γ ≤ Γ') (hκκ : κ₀' ≤ κ₀)
    (h : NativePositionTorusTrackBoundsAt base D g θ' Γ' κ₀' j₀ j U) :
    NativePositionTorusTrackBoundsAt base D g θ Γ κ₀ j₀ j U := by
  obtain ⟨hz, hEv⟩ := h
  refine ⟨hz, ?_⟩
  filter_upwards [hEv] with L hL
  obtain ⟨hL0, hL⟩ := hL
  refine ⟨hL0, ?_⟩
  intro i1 i2 i3
  obtain ⟨hT, hUV, hVac, hLog, κ, a₀, A, ρ, ρ', hκ, hκc, ha₀, hA, hRes, hGram, hRes', hρ, hρ',
    hSpatial, hPrice, hSmall, hInc, hOut⟩ := @hL i1 i2 i3
  refine ⟨hT, hUV, hVac, hLog, κ, a₀, A, ρ, ρ', hκ, hκc.trans hκκ, ha₀, hA, hRes,
    hΓΓ.trans hGram, ?_, hρ, hρ', hSpatial, hPrice, ?_, hInc, hOut⟩
  · have := Real.sqrt_le_sqrt hΓΓ
    linarith only [hRes', this]
  · refine le_trans ?_ hSmall
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hθθ) le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
