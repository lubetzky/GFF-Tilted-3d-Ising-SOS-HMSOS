-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4ActualMarkedSeed
import TiltedIsing.Impl.Reference.W4MarkedPlaneMassUniform

/-! # Both marked UV columns on a common native disc -/

public section

open Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- The calibrated UV word mass is finite at the same prices in either
native source chirality. -/
theorem routeB_selectedMarkedUVSeed_mass_lt_top_at_chirality
    (P : VacuumPacketOneMember W support s b) (w : ℤˣ) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ κ₀ d : ℝ, 0 < κ₀ ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ ≤ d →
      ∀ κ : ℝ, κ ≤ κ₀ →
        nativeJetPlaneFamilyMass (m := 1)
          ((markedUVPositionLabels (packet7C3SelectedChart P i) w).degree 1) κ ρ 1 1
          ((markedUVPositionLabels (packet7C3SelectedChart P i) w).directions 1)
          (selectedMarkedUVPositionSeed (packet7C3SelectedChart P i) g w 1) < ⊤ := by
  let K : Set ℝ := Icc (s.val / (4 * (1 + b * s.val))) (1 / 2)
  have hpos : K ⊆ Ioi 0 := fun _ hw => (div_pos s.property
      (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg P.hb.le s.property.le)))).trans_le hw.1
  obtain ⟨κ, d, C, hκ, hd, hC, H⟩ := markedUVOrders_jointPlaneMass_degreePriced_uniform
    K isCompact_Icc hpos w ρ hρ
  have hs2 : 0 < s.val ^ 2 := pow_pos s.property 2
  refine ⟨κ / 2, d * s.val ^ 2, half_pos hκ, mul_pos hd hs2, ?_⟩
  intro i g hg κ' hκ'
  have hdisc := packet7W4_selectedChart_discriminant_ge P i
  have hΔ : 0 < (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant :=
    hs2.trans_le hdisc
  have hu : ‖g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)‖ ≤ d := by
    rw [norm_div, Complex.norm_of_nonneg hΔ.le, div_le_iff₀ hΔ]
    calc ‖g‖ ≤ d * s.val ^ 2 := hg
      _ ≤ d * (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant :=
        mul_le_mul_of_nonneg_left hdisc hd.le
  exact selectedMarkedUVPositionSeed_planeMass_lt_top_of_series (packet7C3SelectedChart P i) g w
    κ' κ ρ C hκ' (H _ (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2 _ hu)

/-- One seed mass reserve and coupling radius serve both incoming
native columns on the selected family. -/
theorem routeB_selectedMarkedUVSeed_mass_lt_top
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ κ₀ d : ℝ, 0 < κ₀ ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ ≤ d →
      ∀ (w : ℤˣ) (κ : ℝ), κ ≤ κ₀ →
        let D := packet7C3SelectedChart P i
        let L := markedUVPositionLabels D w
        nativeJetPlaneFamilyMass (m := 1) (L.degree 1) κ ρ 1 1 (L.directions 1)
          (selectedMarkedUVPositionSeed D g w 1) < ⊤ := by
  obtain ⟨κ₁, d₁, hκ₁, hd₁, h₁⟩ := routeB_selectedMarkedUVSeed_mass_lt_top_at_chirality P 1 ρ hρ
  obtain ⟨κ₂, d₂, hκ₂, hd₂, h₂⟩ := routeB_selectedMarkedUVSeed_mass_lt_top_at_chirality P (-1) ρ hρ
  refine ⟨min κ₁ κ₂, min d₁ d₂, lt_min hκ₁ hκ₂, lt_min hd₁ hd₂, ?_⟩
  intro i g hg w κ hκ
  rcases Int.units_eq_one_or w with rfl | rfl
  · exact h₁ i g (hg.trans (min_le_left ..)) κ (hκ.trans (min_le_left ..))
  · exact h₂ i g (hg.trans (min_le_right ..)) κ (hκ.trans (min_le_right ..))

end TiltedIsing.Impl.Reference.Packet7R1
