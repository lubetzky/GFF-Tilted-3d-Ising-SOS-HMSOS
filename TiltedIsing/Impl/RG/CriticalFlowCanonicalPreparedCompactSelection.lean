-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedSelector

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Weak51

/-- Canonical preparation restricted to the compact slopes in Theorem 5.1.
Both cutoffs are fixed before the slope and weight. -/
structure PacketFiveCanonicalPreparedCompactSelection {L : Type} (l : Filter L)
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet)
    (H εP Buv rate : ℝ) (Nseed : ℝ → ℕ) where
  lower : {v : ℝ // 0 < v}
  upper : {v : ℝ // 0 < v}
  responseConstant : {v : ℝ // 0 < v}
  sourceScale : {v : ℝ // 0 < v}
  radius : Finset CoefficientRgEdge → ℝ
  radius_pos : ∀ E, 0 < radius E
  cold : {v : ℝ // 0 < v}
  size : ∀ β : ℝ, cold.val ≤ β → β ∈ (F.D.slice β).betaRange → ℕ
  selected : ∀ (β : ℝ) (hβ : cold.val ≤ β) (hb : β ∈ (F.D.slice β).betaRange)
    (ξ : F.K) (w : W.weights),
    PacketFiveCanonicalPreparedAt l hb ⟨ξ.val, F.range ξ.property⟩ w.val H εP Buv rate
      (Nseed β) (size β hβ hb) lower.val upper.val responseConstant.val sourceScale.val radius

/-- Select one prepared witness whose receiving windows and stopped estimate
are both available. The support floors may vary with temperature. -/
theorem physicalPacketFive_compactPreparation_of_jointReadouts
    {L : Type} {l : Filter L} {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {H εP Buv rate : ℝ} {Nseed : ℝ → ℕ}
    (lower upper responseConstant sourceScale : {v : ℝ // 0 < v})
    (radius error : Finset CoefficientRgEdge → ℝ) (hRadius : ∀ E, 0 < radius E)
    (hPrepare : ∀ᶠ β : ℝ in atTop, ∀ (hb : β ∈ (F.D.slice β).betaRange),
      ∃ floor : Finset CoefficientRgEdge → ℕ, ∀ (ξ : F.K) (w : W.weights),
        ∃ A : PacketFiveCanonicalPreparedAt l hb ⟨ξ.val, F.range ξ.property⟩ w.val H εP Buv rate
          (Nseed β) (floor ∅) lower.val upper.val responseConstant.val sourceScale.val radius,
          A.HasWindows ∧ A.HasSourceEstimate error floor) :
    ∃ P : PacketFiveCanonicalPreparedCompactSelection l F W H εP Buv rate Nseed,
      ∀ β hβ hb, ∃ floor : Finset CoefficientRgEdge → ℕ, P.size β hβ hb = floor ∅ ∧
        ∀ ξ w, (P.selected β hβ hb ξ w).HasWindows ∧
          (P.selected β hβ hb ξ w).HasSourceEstimate error floor := by
  classical
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.mp hPrepare
  let cold : {v : ℝ // 0 < v} := ⟨max 1 β₀, one_pos.trans_le (le_max_left ..)⟩
  have hAt (β : ℝ) (hc : cold.val ≤ β) (hb : β ∈ (F.D.slice β).betaRange) :=
    hβ₀ β ((le_max_right 1 β₀).trans hc) hb
  let floor β hc hb := (hAt β hc hb).choose
  let point β hc hb ξ w := (hAt β hc hb).choose_spec ξ w
  let P : PacketFiveCanonicalPreparedCompactSelection l F W H εP Buv rate Nseed :=
    ⟨lower, upper, responseConstant, sourceScale, radius, hRadius, cold,
      (fun β hc hb => floor β hc hb ∅), fun β hc hb ξ w => (point β hc hb ξ w).choose⟩
  exact ⟨P, fun β hc hb => ⟨floor β hc hb, rfl, fun ξ w => (point β hc hb ξ w).choose_spec⟩⟩

end TiltedIsing.Impl.RG.Packet3
