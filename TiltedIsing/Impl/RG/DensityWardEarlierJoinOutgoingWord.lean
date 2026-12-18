-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPlanePriceLimit
import all TiltedIsing.Impl.Reference.PositionTorusSmallDiscCarry

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference.Packet7R1

/-- A signed word limit at the incoming scale keeps its comparison at
the outgoing half-scale. An eventual outgoing torus price bounds the
plane word there, so it can serve as input to the next shell. -/
theorem earlierJoinPlaneWord_at_halfScale
    {X I : Type*} {l : Filter X} [l.NeBot] [l.IsCountablyGenerated] [Fintype I] [Nonempty I]
    (T : X → Ioi (0 : ℝ)) (hT : Tendsto (fun x => (T x).val) l atTop)
    (R κ : ℝ) (hR : 0 < R) (hκ : 0 ≤ κ)
    (U : X → VectorMeasure (I → ℝ × ℝ) ℂ) (V : VectorMeasure (I → ℝ × ℝ) ℂ)
    (B : ℝ≥0∞) (hB : B < ⊤) :
    let mass (r : ℝ) (hr : 0 < r) (x : X) (μ : VectorMeasure (I → ℝ × ℝ) ℂ) :=
      let : Fact (0 < r*(T x).val) := ⟨mul_pos hr (T x).property⟩
      ∫⁻ y, referenceUV_torusSteinerWeight (r*(T x).val) κ (r • y) ∂μ.variation
    let half := R/2
    let hhalf := half_pos hR
    Tendsto (fun x => mass R hR x (U x - V)) l (𝓝 0) →
    (∀ᶠ x in l, mass half hhalf x (U x) ≤ B) →
    Tendsto (fun x => mass half hhalf x (U x - V)) l (𝓝 0) ∧
      (∫⁻ y, referencePlanar_steinerWeight κ (half • y) ∂V.variation) < ⊤ ∧
      ∀ᶠ x in l, mass half hhalf x (U x) ≤ B ∧ mass half hhalf x V ≤ B := by
  intro mass half hhalf hLim hPrice
  have hHalfLim : Tendsto (fun x => mass half hhalf x (U x - V)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => bot_le) ?_
    intro x
    let : Fact (0 < half*(T x).val) := ⟨mul_pos hhalf (T x).property⟩
    let : Fact (0 < R*(T x).val) := ⟨mul_pos hR (T x).property⟩
    apply lintegral_mono
    intro y
    have h := torusSteinerWeight_half_le (half*(T x).val) (R*(T x).val) κ
      (by dsimp [half]; ring) hκ (half • y)
    simpa only [smul_smul, show (2 : ℝ) ^ (1 : ℕ) * half = R by dsimp [half]; ring] using h
  have hVariation : Tendsto (fun x => (V - U x).variation univ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hHalfLim (fun _ => bot_le) ?_
    intro x
    let : Fact (0 < half*(T x).val) := ⟨mul_pos hhalf (T x).property⟩
    change (V - U x).variation univ ≤ mass half hhalf x (U x - V)
    rw [← VectorMeasure.variation_neg (V - U x), neg_sub, ← lintegral_one]
    exact lintegral_mono fun y => referenceUV_torusSteinerWeight_one_le _ κ hκ (half • y)
  have hPlane := finiteWindowPlaneSteiner_mass_le_of_periodVariation T hT half κ hhalf hκ
    U V hVariation B hPrice
  refine ⟨hHalfLim, hPlane.trans_lt hB, hPrice.mono fun x hx => ⟨hx, ?_⟩⟩
  let : Fact (0 < half*(T x).val) := ⟨mul_pos hhalf (T x).property⟩
  exact (lintegral_mono fun y => referencePlanar_torusSteinerWeight_le_planar _ κ hκ (half • y)).trans hPlane

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
