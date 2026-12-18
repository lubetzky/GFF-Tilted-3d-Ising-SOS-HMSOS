-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartReanchor
import all TiltedIsing.Impl.RG.DefsAnalytic
import TiltedIsing.Impl.Reference.GMT17NativeCutoffs
import Mathlib.Tactic

/-! # Cutoff checks for the parity-aware native chart

The common chart's engineering shell and the native multiplier serve
different purposes. The first inner native band cannot literally be
the engineering shell cutoff. At the top band, restricting plane waves
to a charge sublattice identifies two modes with nonzero cutoff.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG GMT17NativeShell

private theorem chartEngineeringRadius_lt (D : InfraredShellData) : D.dStar.1 < 1 / 8 := by
  have hb : sSup (shellLocalRadiusSet D.toShellDispersionData 0) ≤ 1 :=
    csSup_le (shellLocalRadiusSet_nonempty _ _) fun _ hr => hr.2
  have h := D.dStar_small 0
  unfold shellLocalRadius at h
  linarith

/-- An explicit point of the first inner (C.3) band lies outside the
support of any common engineering cutoff at that index. The native
line of the chart must therefore come through the independent multiplier
field. -/
theorem chartInnerBand_ne_engineeringCutoff (D : InfraredShellData) :
    let q : ℝ × ℝ := (Real.pi / 6, Real.pi / 6)
    shellLift 1 (chartCellMomentum q) = 1 ∧ infraredShellCutoff D 1 q = 0 := by
  dsimp only
  have hp : chartCellMomentum (Real.pi / 6, Real.pi / 6) = (Real.pi / 6, 0) := by
    apply Prod.ext <;> dsimp [chartCellMomentum] <;> ring
  have hn : momentumNorm (Real.pi / 6, 0) = Real.pi / 6 := by
    simp [momentumNorm, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 6)]
  constructor
  · rw [hp, shellLift]
    change GMT17NativeShell.cutoff 1 (Real.pi / 6, 0) -
      GMT17NativeShell.cutoff 2 (Real.pi / 6, 0) = 1
    unfold GMT17NativeShell.cutoff
    rw [hn]
    have h₁ : theta width ((2 : ℝ) ^ 1 * (Real.pi / 6)) = 1 :=
      (theta_one_iff width_pos width_le_half_pi (by positivity)).2
        (by unfold width; ring_nf; exact le_rfl)
    have h₂ : theta width ((2 : ℝ) ^ 2 * (Real.pi / 6)) = 0 :=
      theta_zero width_pos width_le_half_pi (by unfold width; ring_nf; exact le_rfl)
    rw [h₁, h₂, sub_zero]
  · apply infraredShellCutoff_eq_zero_above
    have he : 2 * infraredScale D 1 = D.dStar.1 := by unfold infraredScale; ring
    rw [he]
    have h : Real.pi / 6 ≤ momentumNorm (Real.pi / 6, Real.pi / 6) := by
      simpa [abs_of_nonneg (by positivity : 0 ≤ Real.pi / 6)] using
        (coord_le_momentumNorm (Real.pi / 6, Real.pi / 6)).1
    exact (chartEngineeringRadius_lt D).trans_le
      ((by linarith [Real.pi_gt_three] : (1 : ℝ) / 8 ≤ Real.pi / 6).trans h)

private theorem chartTopOverlap_shell (p : ℝ × ℝ)
    (h₁ : |p.1| = Real.pi / 2) (h₂ : |p.2| = Real.pi / 2) : shellLift 0 p = 1 / 4 := by
  have hf (x : ℝ) (hx : |x| = Real.pi / 2) : topFactor x = 1 / 2 := by
    have he : topFactor |x| = topFactor x := by
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, topFactor_even]
    rw [← he, hx]
    exact theta_middle width_pos width_le_half_pi
  have hi : cutoffLift 1 p = 0 := by
    have hn := (coord_le_momentumNorm p).1
    rw [h₁] at hn
    change theta width ((2 : ℝ) ^ 1 * momentumNorm p) = 0
    apply theta_zero width_pos width_le_half_pi
    unfold width
    norm_num
    linarith [Real.pi_pos]
  rw [shellLift, hi, sub_zero, cutoffLift, topLift, hf _ h₁, hf _ h₂]
  norm_num

/-- At the two opposite physical momenta identified by a checkerboard
charge sublattice, the product top shell has weight one quarter. The
black restrictions agree and the white restrictions have opposite signs. -/
theorem chartTopShell_mode_alias :
    let p : ℝ × ℝ := (Real.pi / 2, Real.pi / 2)
    shellLift 0 p = 1 / 4 ∧ shellLift 0 (-p) = 1 / 4 ∧
      ∀ (γ : Fin 4) (y : Position),
        positionCharacter p (chartCellSite γ y) =
          positionCharacter (-p) (chartCellSite γ y) *
            (if γ.val % 2 = 0 then 1 else -1) := by
  dsimp only
  have hπ : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  refine ⟨chartTopOverlap_shell _ (abs_of_nonneg hπ) (abs_of_nonneg hπ),
    chartTopOverlap_shell _ (by simp [abs_of_nonneg hπ]) (by simp [abs_of_nonneg hπ]), ?_⟩
  intro γ y
  have hphase :
      positionCharacter (Real.pi / 2, Real.pi / 2) (chartCellSite γ y) =
        positionCharacter (-(Real.pi / 2, Real.pi / 2)) (chartCellSite γ y) *
          (Complex.exp ((y.1 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) *
           Complex.exp (((γ.val % 2 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I)) := by
    unfold positionCharacter chartCellSite chartCellDisplacement
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    fin_cases γ <;> norm_num <;> ring
  rw [hphase, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  fin_cases γ <;> norm_num [Complex.exp_pi_mul_I]

end TiltedIsing.Impl.Reference.GMT17Native
