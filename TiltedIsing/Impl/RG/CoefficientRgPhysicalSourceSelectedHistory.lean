-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAxisRows
import Mathlib.Tactic

/-! # Selected history rows summed with the source first moment -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators ContDiff

private theorem sourceDisplacement_abs_sign_le_one (z : ℤ) : |(z.sign : ℝ)| ≤ 1 := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · rw [Int.sign_eq_neg_one_of_neg h]
    norm_num
  · norm_num [Int.sign]
  · rw [Int.sign_eq_one_of_pos h]
    norm_num

private theorem sourceDisplacement_axis_step_le_one (z : ℤ) :
    ‖rgIntegerDisplacement (z.sign, 0)‖ ≤ 1 ∧
      ‖rgIntegerDisplacement (0, z.sign)‖ ≤ 1 := by
  have h := sourceDisplacement_abs_sign_le_one z
  constructor
  · change ‖((z.sign : ℝ), ((0 : ℤ) : ℝ))‖ ≤ 1
    simpa [Prod.norm_def, Real.norm_eq_abs] using h
  · change ‖(((0 : ℤ) : ℝ), (z.sign : ℝ))‖ ≤ 1
    simpa [Prod.norm_def, Real.norm_eq_abs] using h

/-- The complete displaced selected row is summed in its actual parent
coordinate, using the line weight at each intermediate site of the path.
The two signed axis directions cover black or white moves by the
corresponding choice of displacement. The cost is a single dimensionless
first moment multiplying the ordinary selected-row scale factor
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceShellSelectedAxisRows_of_rescaledJets
    (D : AdaptedInfraredCutoffData) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ) (w : Fin 2),
        ContDiff ℝ ∞ (G w) →
        Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j →
        ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B →
        ∀ (m n : JetMultiIndex) {κ : ℝ}, κ ≤ c / 2 →
        ∀ (u offset : ℤ × ℤ) (reverse : Bool),
          let s := infraredScale D.shell j
          let J := jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (G v)) m n w
          let line (base step t : ℤ × ℤ) :=
            let y := (if reverse then -t else t) + offset + base
            s ^ 2 * jetKernelOneStepLineWeight κ s y * ‖J (y + step) - J y‖
          let row (t : ℤ × ℤ) :=
            (∑ k ∈ Finset.range u.1.natAbs, line (sourceDisplacementHorizontal u k) (u.1.sign, 0) t) +
              ∑ k ∈ Finset.range u.2.natAbs, line (sourceDisplacementVertical u k) (0, u.2.sign) t
          Summable row ∧ (∑' t, row t) ≤
            C * s ^ (1 + m.order + n.order) * (s * ‖rgIntegerDisplacement u‖) := by
  obtain ⟨C, c, hC, hc, hrow⟩ := sourceShellUnitDisplacedRow_of_rescaledJets D A B hA hB
  refine ⟨2 * C, c, by positivity, hc, ?_⟩
  intro j G w hG hsupp hj m n κ hκ u offset reverse s J line row
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hr (base step : ℤ × ℤ) (hstep : ‖rgIntegerDisplacement step‖ ≤ 1) :
      Summable (line base step) ∧
        (∑' t, line base step t) ≤ C * s ^ (2 + m.order + n.order) := by
    simpa only [line, add_assoc] using hrow j G w hG hsupp hj m n hκ step (offset + base) reverse hstep
  have hH (k : ℕ) := hr (sourceDisplacementHorizontal u k) (u.1.sign, 0)
    (sourceDisplacement_axis_step_le_one u.1).1
  have hV (k : ℕ) := hr (sourceDisplacementVertical u k) (0, u.2.sign)
    (sourceDisplacement_axis_step_le_one u.2).2
  have hHs := summable_sum (s := Finset.range u.1.natAbs) (fun k _ => (hH k).1)
  have hVs := summable_sum (s := Finset.range u.2.natAbs) (fun k _ => (hV k).1)
  refine ⟨hHs.add hVs, ?_⟩
  change (∑' t, ((∑ k ∈ Finset.range u.1.natAbs, line (sourceDisplacementHorizontal u k)
    (u.1.sign, 0) t) + ∑ k ∈ Finset.range u.2.natAbs, line (sourceDisplacementVertical u k)
      (0, u.2.sign) t)) ≤ _
  rw [hHs.tsum_add hVs, Summable.tsum_finsetSum (fun k _ => (hH k).1),
    Summable.tsum_finsetSum (fun k _ => (hV k).1)]
  calc
    _ ≤ (∑ _k ∈ Finset.range u.1.natAbs, C * s ^ (2 + m.order + n.order)) +
        ∑ _k ∈ Finset.range u.2.natAbs, C * s ^ (2 + m.order + n.order) :=
      add_le_add (Finset.sum_le_sum fun k _ => (hH k).2) (Finset.sum_le_sum fun k _ => (hV k).2)
    _ = ((u.1.natAbs + u.2.natAbs : ℕ) : ℝ) * (C * s ^ (2 + m.order + n.order)) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add]
      ring
    _ ≤ (2 * ‖rgIntegerDisplacement u‖) * (C * s ^ (2 + m.order + n.order)) :=
      mul_le_mul_of_nonneg_right (sourceDisplacementAxis_length_le u) (by positivity)
    _ = _ := by
      simp only [Nat.add_assoc, pow_add]
      ring

end TiltedIsing.Impl.RG
