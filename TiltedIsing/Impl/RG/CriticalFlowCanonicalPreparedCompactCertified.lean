-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedCompactSelection

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Weak51

/-- Retain a member certificate alongside the windows and stopped estimate
when making the compact prepared selection. -/
theorem physicalPacketFive_compactPreparation_of_certifiedReadouts
    {L : Type} {l : Filter L} {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {H εP Buv rate : ℝ} {Nseed : ℝ → ℕ}
    (lower upper responseConstant sourceScale : {v : ℝ // 0 < v})
    (radius error : Finset CoefficientRgEdge → ℝ) (hRadius : ∀ E, 0 < radius E)
    (certifies : ∀ {β : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {ξ : F.K} {w : W.weights} {NP : ℕ} {c C₀ Cr s₀ : ℝ}
      {r : Finset CoefficientRgEdge → ℝ},
      PacketFiveCanonicalPreparedAt l hb ⟨ξ.val, F.range ξ.property⟩ w.val H εP Buv rate
        (Nseed β) NP c C₀ Cr s₀ r → Prop)
    (hPrepare : ∀ᶠ β : ℝ in atTop, ∀ (hb : β ∈ (F.D.slice β).betaRange),
      ∃ floor : Finset CoefficientRgEdge → ℕ, ∀ (ξ : F.K) (w : W.weights),
        ∃ A : PacketFiveCanonicalPreparedAt l hb ⟨ξ.val, F.range ξ.property⟩ w.val H εP Buv rate
          (Nseed β) (floor ∅) lower.val upper.val responseConstant.val sourceScale.val radius,
          A.HasWindows ∧ A.HasSourceEstimate error floor ∧ certifies A) :
    ∃ P : PacketFiveCanonicalPreparedCompactSelection l F W H εP Buv rate Nseed,
      ∀ β hβ hb, ∃ floor : Finset CoefficientRgEdge → ℕ, P.size β hβ hb = floor ∅ ∧
        ∀ ξ w, (P.selected β hβ hb ξ w).HasWindows ∧
          (P.selected β hβ hb ξ w).HasSourceEstimate error floor ∧
          certifies (P.selected β hβ hb ξ w) := by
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
