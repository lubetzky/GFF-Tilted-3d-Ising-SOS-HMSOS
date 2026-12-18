-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteChildMass
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedFibers
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedFibers
import Mathlib.Tactic

/-! # The common mass for resolved and prepared second-shell children -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ENNReal

/-- The absolute mass of the prepared point fibres at an ordered word. -/
noncomputable def secondPreparedPointEnvelope (a : ℝ) : PlaneKernel :=
  fun d v => ((∑' p, ‖secondPreparedPointCoefficient a d v p‖ₑ).toReal : ℂ)

private theorem secondPreparedPointEnvelope_eq (a : ℝ) :
    secondPreparedPointEnvelope a = secondPreparedEnvelope a := by
  funext d v
  simp only [secondPreparedPointEnvelope, secondPreparedEnvelope,
    secondPreparedPointCoefficient_enorm]

/-- A parent may contain resolved and prepared children simultaneously.
The sum of their pinned activities bounds each mixed choice under the
same connected Pfaffian estimate from GMT17 (6.58), p. 58. -/
theorem secondMixedChildEnvelope_wickMass_finite :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ n d : ℕ, d ≤ 1 →
        (∑' i, planeSecondWickMass
          (secondCompleteChildEnvelope a w z + secondPreparedPointEnvelope a)
          (z : ℂ) n d i) < ⊤ := by
  obtain ⟨R, hR, M, hM, hM₀, H⟩ := planeSecondWickMass_order_le_resolved
  let b := R * Real.exp 1
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le hR (Real.one_le_exp zero_le_one)
  obtain ⟨r₁, C₁, hr₁, _, H₁⟩ := secondCompleteChildEnvelope_pinned_le b hb 1
  obtain ⟨r₂, C₂, hr₂, _, H₂⟩ := secondPreparedEnvelope_pinned_le b hb 1
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun a w ha _ z hz n d hd => ?_⟩
  rw [secondPreparedPointEnvelope_eq]
  let K := secondCompleteChildEnvelope a w z
  let L := secondPreparedEnvelope a
  let δ₁ := ENNReal.ofReal (C₁ * |bareCoordinate a|) +
    ENNReal.ofReal ((2 * b) ^ 4) * ‖(w : ℂ)‖ₑ
  let δ₂ := ENNReal.ofReal (C₂ * |bareCoordinate a|)
  have hpin (g : Leg) :
      (∑' S : {S : Finset Leg // g ∈ S}, planeMomentSupportActivity (K + L) b 1 S.val) ≤
        δ₁ + δ₂ := by
    calc
      _ ≤ ∑' S : {S : Finset Leg // g ∈ S},
          (planeMomentSupportActivity K b 1 S.val + planeMomentSupportActivity L b 1 S.val) :=
        ENNReal.tsum_le_tsum fun S => planeMomentSupportActivity_add_le K L b 1 S.val
      _ ≤ _ := by
        rw [ENNReal.tsum_add]
        exact add_le_add (H₁ a (ha.trans (min_le_left _ _)) w z hz g)
          ((H₂ a (ha.trans (min_le_right _ _))).2 g)
  have hδ₁ : δ₁ < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top⟩
  have hδ : δ₁ + δ₂ < ⊤ := ENNReal.add_lt_top.mpr ⟨hδ₁, ENNReal.ofReal_lt_top⟩
  have hOrder := (H (K + L) z hz n d hd).trans
    (planeMarkedOrder_le_of_pinned (K + L) R (zero_le_one.trans hR) 1 n M hM hM₀
      (δ₁ + δ₂) hpin)
  exact hOrder.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hδ)
    (ENNReal.pow_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hδ))))

end TiltedIsing.Impl.Reference.GMT17Printed
