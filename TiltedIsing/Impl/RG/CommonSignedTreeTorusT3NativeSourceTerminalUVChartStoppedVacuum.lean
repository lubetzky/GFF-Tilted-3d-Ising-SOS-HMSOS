-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeTrajectory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVConnectedScalar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVTaylorRowsUniformE
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Grassmann Lozenge Packet3 Transfer
open scoped Classical Topology

/-- The absolute vacuum log-order bound on the stopped prefix's source
disc, at the frame attached to the selected outer chart. -/
theorem physicalT3_nativeUV_cutoffZeroDiscMass_on_alignedMember_of_cap
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support : ℝ} (hSupport : 0 < support) :
    ∃ cap > (0 : ℝ), ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      ∃ Cmin : ℝ, 0 < Cmin ∧
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
        ∀ (hβ : β ∈ D.betaRange), ∃ N : ℕ,
        ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ D.parameterRange)
          (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (i : W.weights) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
        ∀ (G : CoefficientRgSampledPhysicalGrid T), G.twist 0 = 1 →
          ‖G.twist 1‖ = 1 → ‖G.twist 2‖ = 1 →
        ∀ (S : LastModeMovingCoordinates T G.twist) (hS : S.family = P.fast i)
          (r : ℝ), r ≠ 0 →
        ∀ (z : DressedSourceParameter s.val b),
          (show DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar from hS ▸ S.member) = z →
        ∀ (E : Finset CoefficientRgEdge), E.Nonempty →
        ∀ Cw : ℝ, Cmin ≤ Cw →
          let vac (Y : CoefficientRgFiniteSource E) :=
            physicalTorusUVSiteLogOrder D β ξ hT G S (P.O i z) (P.cut i) r G.sites Y 0
          ∃ Bvac ≥ 0, ∀ Y, ‖Y‖ ≤ 1 / (2 * ((E.card : ℝ) + 1) * Cw) →
            Summable (fun k => ‖vac Y k‖) ∧ (∑' k, ‖vac Y k‖) ≤ Bvac := by
  obtain ⟨cap, hCap, hOrders⟩ :=
    physicalT3_nativeUV_cutoffZeroDiscMass_of_memberCaps_uniformE F W hexistence hparity hSupport
  refine ⟨cap, hCap, ?_⟩
  intro s b P hs
  obtain ⟨R₀, hR₀, hOrders⟩ := hOrders P hs
  refine ⟨(2 * R₀)⁻¹, inv_pos.mpr (mul_pos zero_lt_two hR₀), ?_⟩
  refine hOrders.mono (fun β hβ => ?_)
  intro D hb
  obtain ⟨N, hN⟩ := hβ hb
  refine ⟨N, ?_⟩
  intro ξ hξ Q i T hT hSize G h₀ h₁ h₂ S hS r hr z hz E hE Cw hCw
  have hDiscRadius : 1 / (2 * ((E.card : ℝ) + 1) * Cw) ≤ R₀ / ((E.card : ℝ) + 1) := by
    have hCw₀ : 0 < Cw := (inv_pos.mpr (mul_pos zero_lt_two hR₀)).trans_le hCw
    have hCard : 0 < (E.card : ℝ) + 1 := by positivity
    have hRadius : (2 * Cw)⁻¹ ≤ R₀ := by
      have hh := (inv_le_comm₀ (mul_pos zero_lt_two hR₀) hCw₀).1 hCw
      rw [mul_inv_rev]
      calc
        Cw⁻¹ * (2 : ℝ)⁻¹ ≤ (2 * R₀) * 2⁻¹ :=
          mul_le_mul_of_nonneg_right hh (by positivity)
        _ = R₀ := by ring
    calc
      1 / (2 * ((E.card : ℝ) + 1) * Cw) = (2 * Cw)⁻¹ / ((E.card : ℝ) + 1) := by
        rw [one_div, div_eq_mul_inv, ← mul_inv_rev]
        congr 1
        ring
      _ ≤ R₀ / ((E.card : ℝ) + 1) := div_le_div_of_nonneg_right hRadius hCard.le
  obtain ⟨e, he⟩ := hE
  cases S with
  | mk family member discarded order J q scale hScale =>
    change family = P.fast i at hS
    subst family
    change member = z at hz
    subst member
    let frame : LastModeMovingCoordinates T G.twist :=
      ⟨P.fast i, z, discarded, order, J, q, scale, hScale⟩
    obtain ⟨B, hB, hDisc⟩ := hN ξ hξ Q i T hT hSize G h₀ h₁ h₂ frame rfl r hr E ⟨e, he⟩
    exact ⟨B, hB, fun Y hY => hDisc Y (hY.trans hDiscRadius)⟩

end TiltedIsing.Impl.RG.Weak51
