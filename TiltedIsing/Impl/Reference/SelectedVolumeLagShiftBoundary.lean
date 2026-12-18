-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedVolumeLagPath
import Mathlib.Tactic

/-! # The maximal lag in the shifted signed comparison -/

public section

open Filter Finset Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The maximal-lag shifted difference is paid by the two source-path
bounds. The term at depth `j` includes the signed UV column. -/
theorem selectedNativeLagShift_maximal_le_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      let K i (w : ℤˣ) (j l : ℕ) (g : ℂ) := limUnder atTop (fun L : ℝ =>
        nativeBirthColumn (D i) g w L j (j-l) + if l = j then nativeInitialColumn (D i) g w L j else 0)
      ∃ d A : ℝ, 0 < d ∧ 0 < A ∧ ∀ i w j g, g ∈ ball (0 : ℂ) d →
        ‖K i w (j+1) j g - K i w j j g‖ ≤ A * ‖g‖ * decay (1/8)^j *
          (decay (5/8)^j + ∑ h ∈ range (j+1), decay (5/8)^(j-h) * decay (1/2)^h) := by
  obtain ⟨S, hS, hPath⟩ := selectedNativeLagPath_le_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs D K
  obtain ⟨d, A, hd, hA, hBound⟩ := hPath P hs
  refine ⟨d, 2*A, hd, by positivity, ?_⟩
  intro i w j g hg
  have hσ : decay (3/4) = decay (1/8) * decay (5/8) := by
    unfold decay
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    norm_num
  have hSum : 0 ≤ ∑ h ∈ range (j+1), decay (5/8)^(j-h) * decay (1/2)^h :=
    sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (decay_pos _).le _) (pow_nonneg (decay_pos _).le _)
  calc
    _ ≤ ‖K i w (j+1) j g‖ + ‖K i w j j g‖ := norm_sub_le _ _
    _ ≤ A * ‖g‖ * decay (3/4)^j + A * ‖g‖ * decay (3/4)^j :=
      add_le_add (hBound i w (j+1) j (Nat.le_succ _) g hg) (hBound i w j j le_rfl g hg)
    _ = 2*A * ‖g‖ * decay (1/8)^j * decay (5/8)^j := by rw [hσ, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hSum)
      (by positivity [decay_pos (1/8)])

end TiltedIsing.Impl.Reference.Packet7R1
