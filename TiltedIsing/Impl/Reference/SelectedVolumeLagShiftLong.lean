-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedVolumeLagPath
import Mathlib.Tactic

/-! # Same-lag shift for columns with long source paths -/

public section

open Filter Finset Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- When the source path spans at least four fifths of the depth, the
individual path bounds pay for the same-lag shift. This includes strict
interior lags satisfying that inequality and the maximal lag. -/
theorem selectedNativeLagShift_long_le_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      let K i (w : ℤˣ) (j l : ℕ) (g : ℂ) := limUnder atTop (fun L : ℝ =>
        nativeBirthColumn (D i) g w L j (j-l) + if l = j then nativeInitialColumn (D i) g w L j else 0)
      ∃ d A : ℝ, 0 < d ∧ 0 < A ∧
        ∀ i w j l, l ≤ j → 4*j ≤ 5*l → ∀ g ∈ ball (0 : ℂ) d,
          ‖K i w (j+1) l g - K i w j l g‖ ≤ A * ‖g‖ * decay (1/8)^l *
            (decay (5/8)^j + ∑ h ∈ range (j+1), decay (5/8)^(j-h) * decay (1/2)^h) := by
  obtain ⟨S, hS, hPath⟩ := selectedNativeLagPath_le_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs D K
  obtain ⟨d, A, hd, hA, hBound⟩ := hPath P hs
  refine ⟨d, 2*A, hd, by positivity, ?_⟩
  intro i w j l hl hLong g hg
  have he : (4 : ℝ) * j ≤ 5 * l := by exact_mod_cast hLong
  have hRate : decay (3/4)^l ≤ decay (1/8)^l * decay (1/2)^j := by
    rw [decay_pow, decay_pow, decay_pow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hSum : decay (1/2)^j ≤
      ∑ h ∈ range (j+1), decay (5/8)^(j-h) * decay (1/2)^h := by
    have h := single_le_sum (f := fun h => decay (5/8)^(j-h) * decay (1/2)^h)
      (fun _ _ => mul_nonneg (pow_nonneg (decay_pos _).le _) (pow_nonneg (decay_pos _).le _))
      (mem_range.mpr (Nat.lt_succ_self j))
    simpa only [Nat.sub_self, pow_zero, one_mul] using h
  calc
    _ ≤ ‖K i w (j+1) l g‖ + ‖K i w j l g‖ := norm_sub_le _ _
    _ ≤ A * ‖g‖ * decay (3/4)^l + A * ‖g‖ * decay (3/4)^l :=
      add_le_add (hBound i w (j+1) l (hl.trans (Nat.le_succ _)) g hg) (hBound i w j l hl g hg)
    _ = (2*A*‖g‖) * decay (3/4)^l := by ring
    _ ≤ (2*A*‖g‖) * (decay (1/8)^l * decay (1/2)^j) :=
      mul_le_mul_of_nonneg_left hRate (by positivity)
    _ = 2*A*‖g‖ * decay (1/8)^l * decay (1/2)^j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hSum.trans (le_add_of_nonneg_left (pow_nonneg (decay_pos _).le _)))
      (by positivity [decay_pos (1/8)])

end TiltedIsing.Impl.Reference.Packet7R1
