-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedSelector

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge

/-- Raise the cold threshold without making a new choice of the prepared
member, the support radii or the finite-size floors. -/
@[expose] def PacketFiveCanonicalPreparedSelector.withColdThreshold
    {L : Type} {l : Filter L} {F : TemperatureIndexedFamily (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {H εP Buv rate : ℝ} {Nseed : ℝ → ℕ}
    (S : PacketFiveCanonicalPreparedSelector l F W H εP Buv rate Nseed)
    (β₀ : ℝ) : PacketFiveCanonicalPreparedSelector l F W H εP Buv rate Nseed where
  lower := S.lower
  upper := S.upper
  responseConstant := S.responseConstant
  sourceScale := S.sourceScale
  radius := S.radius
  radius_pos := S.radius_pos
  cold := ⟨max S.cold.val β₀, S.cold.property.trans_le (le_max_left ..)⟩
  size β hβ hb := S.size β ((le_max_left _ _).trans hβ) hb
  selected β hβ hb ξ w sites := S.selected β ((le_max_left _ _).trans hβ) hb ξ w sites

/-- Absorb the eventual temperature clause of the receiving-window export
into the selector. The original size floor must already cover the window
export at each admitted temperature. -/
theorem PacketFiveCanonicalPreparedSelector.windows_of_eventually
    {L : Type} {l : Filter L} {F : TemperatureIndexedFamily (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {H εP Buv rate : ℝ} {Nseed : ℝ → ℕ}
    (S : PacketFiveCanonicalPreparedSelector l F W H εP Buv rate Nseed)
    (sites : ℕ ≃ HexCoord)
    (hWindows : ∀ᶠ β : ℝ in atTop, ∀ hβ hb,
      (∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ (F.slice β).tori) ∧
        Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop) →
      ∀ ξ w, (S.selected β hβ hb ξ w sites).HasWindows) :
    ∃ β₀ : ℝ, let S' := S.withColdThreshold β₀
      ∀ β hβ hb,
        (∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ (F.slice β).tori) ∧
          Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop) →
        ∀ ξ w, (S'.selected β hβ hb ξ w sites).HasWindows := by
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.mp hWindows
  refine ⟨β₀, ?_⟩
  intro S' β hβ hb hCofinal ξ w
  exact hβ₀ β ((le_max_right _ _).trans hβ) ((le_max_left _ _).trans hβ) hb hCofinal ξ w

end TiltedIsing.Impl.RG.Packet3
