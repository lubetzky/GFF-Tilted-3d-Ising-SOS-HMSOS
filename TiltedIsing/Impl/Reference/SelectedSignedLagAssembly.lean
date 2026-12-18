-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedVolumeLagShiftBoundary
public import TiltedIsing.Impl.Reference.NativeComplexDiscUV
import TiltedIsing.Impl.Reference.SelectedVolumeLagReflection
import TiltedIsing.Impl.Reference.SelectedSignedRows
import Mathlib.Tactic

/-! # The common selected disc with the interior shifted comparison as input -/

public section

open Filter Finset Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The interior same-lag comparison supplies the last input to the
signed-lag complex-disc consumer on the selected member. -/
theorem packet7C3NativeOneSourceComplexDisc_of_proposition10_and_interiorLagShift
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      let K i (w : ℤˣ) (j l : ℕ) (g : ℂ) := limUnder atTop (fun L : ℝ =>
        nativeBirthColumn (D i) g w L j (j-l) + if l = j then nativeInitialColumn (D i) g w L j else 0)
      (∃ d A : ℝ, 0 < d ∧ 0 < A ∧ ∀ i w j l, l < j → ∀ g ∈ ball (0 : ℂ) d,
        ‖K i w (j+1) l g - K i w j l g‖ ≤ A * ‖g‖ * decay (1/8)^l *
          (decay (5/8)^j + ∑ h ∈ range (j+1), decay (5/8)^(j-h) * decay (1/2)^h)) →
      ∃ r rho, Packet7C3NativeOneSourceComplexDisc D r rho := by
  obtain ⟨S₁, hS₁, hSigned⟩ := selectedNativeSignedRows_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂, hS₂, hHolomorphic⟩ := selectedNativeLagHolomorphic_of_proposition10 support hsupport hPrinted
  obtain ⟨S₃, hS₃, hPath⟩ := selectedNativeLagPath_le_of_proposition10 support hsupport hPrinted
  obtain ⟨S₄, hS₄, hBoundary⟩ := selectedNativeLagShift_maximal_le_of_proposition10 support hsupport hPrinted
  obtain ⟨S₅, hS₅, hReflect⟩ := selectedNativeLagReflection_of_proposition10 support hsupport hPrinted
  let S := min S₁ (min S₂ (min S₃ (min S₄ S₅)))
  refine ⟨S, lt_min hS₁ (lt_min hS₂ (lt_min hS₃ (lt_min hS₄ hS₅))), ?_⟩
  intro W b s P hs D K hShift
  obtain ⟨d₁, A₁, hd₁, hA₁, hOrd, k, u, hk, hu, hRec⟩ := hSigned P (hs.trans (by dsimp [S]; simp))
  obtain ⟨d₂, hd₂, hHol⟩ := hHolomorphic P (hs.trans (by dsimp [S]; simp))
  obtain ⟨d₃, A₃, hd₃, hA₃, hLagBound⟩ := hPath P (hs.trans (by dsimp [S]; simp))
  obtain ⟨d₄, A₄, hd₄, hA₄, hLagBoundary⟩ := hBoundary P (hs.trans (by dsimp [S]; simp))
  obtain ⟨d₅, hd₅, hReality⟩ := hReflect P (hs.trans (by dsimp [S]; simp))
  obtain ⟨d₆, A₆, hd₆, hA₆, hLagShift⟩ := hShift
  let d := min d₁ (min d₂ (min d₃ (min d₄ (min d₅ d₆))))
  let A := max A₁ (max A₃ (max A₄ A₆))
  have hd : 0 < d := lt_min hd₁ (lt_min hd₂ (lt_min hd₃ (lt_min hd₄ (lt_min hd₅ hd₆))))
  have hA : 0 < A := hA₁.trans_le (le_max_left ..)
  have h₁ : d ≤ d₁ := min_le_left ..
  have hScale (a : ℝ) (ha : a ≤ A) (g : ℂ) : a*‖g‖ ≤ A*‖g‖ :=
    mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  have hK i w j l (hl : l ≤ j) g (hg : g ∈ ball (0 : ℂ) d) :
      K i w j l g = k i w j (j-l) g + if l = j then u i w j g else 0 := by
    have hg₁ := ball_subset_ball h₁ hg
    have hLimit : Tendsto (fun L : ℝ => nativeBirthColumn (D i) g w L j (j-l) +
      if l = j then nativeInitialColumn (D i) g w L j else 0)
      atTop (𝓝 (k i w j (j-l) g + if l = j then u i w j g else 0)) := by
        apply (hk i w g hg₁ j (j-l) (Nat.sub_le ..)).add
        split_ifs
        · exact hu i w g hg₁ j
        · exact tendsto_const_nhds
    exact hLimit.limUnder_eq
  refine (fun ⟨r, rho, _, h⟩ => ⟨r, rho, h⟩)
    (packet7C3NativeOneSourceComplexDisc_of_selected_signed_lags P K hd hA
    (fun i => ⟨fun g hg => (hOrd i).1 g (hg.trans_le h₁), fun j => ((hOrd i).2.1 j).mono
      (ball_subset_ball h₁), fun j g hg =>
        let ⟨hNear, hRate⟩ := (hOrd i).2.2 j g (ball_subset_ball h₁ hg)
        ⟨hNear.trans (hScale A₁ (le_max_left ..) g),
          hRate.trans (mul_le_mul_of_nonneg_right (hScale A₁ (le_max_left ..) g)
            (pow_nonneg (decay_pos _).le _))⟩⟩) ?_ ?_ ?_ ?_ ?_)
  · intro i w g hg j
    rw [hRec i w g (ball_subset_ball h₁ hg) j]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    rw [hK i w j l (mem_range_succ_iff.mp hl) g hg]
  · intro i w j l hl
    exact (hHol i w j l hl).mono (ball_subset_ball (by dsimp [d]; simp))
  · intro i w j l hl g hg
    exact (hLagBound i w j l hl g (ball_subset_ball (by dsimp [d]; simp) hg)).trans
      (mul_le_mul_of_nonneg_right (hScale A₃ (by dsimp [A]; simp) g) (pow_nonneg (decay_pos _).le _))
  · intro i w j l hl g hg
    let F := decay (5/8)^j + ∑ h ∈ range (j+1), decay (5/8)^(j-h) * decay (1/2)^h
    have hF : 0 ≤ F := add_nonneg (pow_nonneg (decay_pos _).le _) (sum_nonneg fun _ _ =>
      mul_nonneg (pow_nonneg (decay_pos _).le _) (pow_nonneg (decay_pos _).le _))
    have hMon (a : ℝ) (ha : a ≤ A) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hScale a ha g) (pow_nonneg (decay_pos (1/8)).le l)) hF
    rcases hl.lt_or_eq with hlt | heq
    · exact (hLagShift i w j l hlt g (ball_subset_ball (by dsimp [d]; simp) hg)).trans
        (hMon A₆ (by dsimp [A]; simp))
    · subst l
      exact (hLagBoundary i w j g (ball_subset_ball (by dsimp [d]; simp) hg)).trans
        (hMon A₄ (by dsimp [A]; simp))
  · intro i w j l hl g hg
    exact hReality i w j l hl g (hg.trans_le (by dsimp [d]; simp))

end TiltedIsing.Impl.Reference.Packet7R1
