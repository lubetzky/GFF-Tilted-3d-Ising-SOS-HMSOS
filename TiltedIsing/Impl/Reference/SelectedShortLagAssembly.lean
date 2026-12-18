-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedSignedLagAssembly
import TiltedIsing.Impl.Reference.SelectedVolumeLagShiftLong
import Mathlib.Tactic

/-! # The selected complex disc from the short-lag birth comparison -/

public section

open Filter Finset Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A shifted comparison for the short birth columns suffices on the
selected member. The individual path estimates cover the longer lags. -/
theorem packet7C3NativeOneSourceComplexDisc_of_proposition10_and_shortLagShift
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      let k i (w : ℤˣ) (j t : ℕ) (g : ℂ) :=
        limUnder atTop (fun L : ℝ => nativeBirthColumn (D i) g w L j t)
      (∃ d A : ℝ, 0 < d ∧ 0 < A ∧ ∀ i w j l, 5*l < 4*j → ∀ g ∈ ball (0 : ℂ) d,
        ‖k i w (j+1) (j+1-l) g - k i w j (j-l) g‖ ≤ A * ‖g‖ * decay (1/8)^l *
          (decay (5/8)^j + ∑ h ∈ range (j+1), decay (5/8)^(j-h) * decay (1/2)^h)) →
      ∃ r rho, Packet7C3NativeOneSourceComplexDisc D r rho := by
  obtain ⟨S₁, hS₁, hConsumer⟩ :=
    packet7C3NativeOneSourceComplexDisc_of_proposition10_and_interiorLagShift support hsupport hPrinted
  obtain ⟨S₂, hS₂, hLong⟩ := selectedNativeLagShift_long_le_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W b s P hs D k hShort
  apply hConsumer P (hs.trans (min_le_left _ _))
  obtain ⟨d₁, A₁, hd₁, hA₁, hShort⟩ := hShort
  obtain ⟨d₂, A₂, hd₂, _, hLong⟩ := hLong P (hs.trans (min_le_right _ _))
  refine ⟨min d₁ d₂, max A₁ A₂, lt_min hd₁ hd₂, hA₁.trans_le (le_max_left _ _), ?_⟩
  intro i w j l hl g hg
  let F := decay (5/8)^j + ∑ h ∈ range (j+1), decay (5/8)^(j-h) * decay (1/2)^h
  have hF : 0 ≤ F := add_nonneg (pow_nonneg (decay_pos _).le _) (sum_nonneg fun _ _ =>
    mul_nonneg (pow_nonneg (decay_pos _).le _) (pow_nonneg (decay_pos _).le _))
  have hMon (A : ℝ) (hA : A ≤ max A₁ A₂) :
      A * ‖g‖ * decay (1/8)^l * F ≤ max A₁ A₂ * ‖g‖ * decay (1/8)^l * F :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
        (pow_nonneg (decay_pos _).le _)) hF
  rcases lt_or_ge (5*l) (4*j) with hlt | hge
  · have h := hShort i w j l hlt g (ball_subset_ball (min_le_left _ _) hg)
    have hnext : l ≠ j+1 := (hl.trans (Nat.lt_succ_self _)).ne
    simpa only [ite_eq_right hl.ne, ite_eq_right hnext, add_zero] using
      h.trans (hMon A₁ (le_max_left _ _))
  · exact (hLong i w j l hl.le hge g (ball_subset_ball (min_le_right _ _) hg)).trans
      (hMon A₂ (le_max_right _ _))

end TiltedIsing.Impl.Reference.Packet7R1
