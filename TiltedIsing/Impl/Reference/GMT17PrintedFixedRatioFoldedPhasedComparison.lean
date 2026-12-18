-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioPrintedScalar
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioScheduleQuartic
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineComparisonUniform
import Mathlib.Tactic

/-! # Fixed-ratio bounds with the quartic phase paired to the folded line -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem foldedPhased_error_add {x y z t : ℂ} {A B C m : ℝ}
    (h₁ : ‖x - y‖ ≤ A * m) (h₂ : ‖y - z‖ ≤ B * m) (h₃ : ‖z - t‖ ≤ C * m) :
    ‖x - t‖ ≤ (A + B + C) * m := by
  calc
    _ ≤ ‖x - y‖ + ‖y - t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ A * m + (B * m + C * m) :=
      add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub y z t).trans (add_le_add h₂ h₃))
    _ = _ := by ring

/-- Compare at the same prescribed ratios with the zero-bare folded
Taylor schedule that keeps the white-site phase on both local quartic
occurrences. Only the top endpoint, line and quadratic projection
are changed along this path (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedFixedRatioFoldedPhased_rawReadout_comparison_uniform (E : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (D : InfraredShellData) (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
        ∀ d : ℕ,
          let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
          let P := (printedFixedRatioSchedule D a w z).rawReadout D ζ d
          let T := (printedFixedRatioFoldedProjectionCut D 0 w z false 1 (d + 2) (d + 2)).rawReadout D ζ d
          (∀ ω i, ‖T.slope ω i - P.slope ω i‖ ≤ A * η * memory (1 / 2) (d + 1) 0) ∧
            ‖T.quartic - P.quartic‖ ≤ Q * η ^ 2 * memory (1 / 2) (d + 1) 0 := by
  obtain ⟨ε₁, A₁, Q₁, hε₁, hA₁, hQ₁, H₁⟩ := printedFixedRatioFoldedLine_rawReadout_comparison_uniform E
  obtain ⟨ε₂, A₂, Q₂, hε₂, hA₂, hQ₂, H₂⟩ := printedFixedRatioUpperEndpoint_rawReadout_comparison_uniform E
  obtain ⟨ε₃, A₃, Q₃, hε₃, hA₃, hQ₃, H₃⟩ := printedFixedRatioFoldedProjection_rawReadout_comparison_uniform E
  refine ⟨min ε₁ (min ε₂ ε₃), A₃ + 2 * A₂ + A₁, Q₃ + 2 * Q₂ + Q₁,
    lt_min hε₁ (lt_min hε₂ hε₃), by positivity, by positivity, ?_⟩
  intro D η hη hε a w z ha hw hz d ζ P T
  let M := (printedFixedRatioFoldedLineCut D a w z 1 (d + 2)).rawReadout D ζ d
  let N := (printedFixedRatioFoldedLineCut D 0 w z 1 (d + 2)).rawReadout D ζ d
  have h₁ := H₁ D η hη (hε.trans (min_le_left _ _)) a w z ha hw hz 1 d
  dsimp only at h₁
  rw [printedFixedRatioFoldedLineCut_one_rawReadout, printedFixedRatioFreshCut_one_rawReadout] at h₁
  have hε' := hε.trans (min_le_right _ _)
  have h₂ := H₂ D η hη (hε'.trans (min_le_left _ _)) a w z ha hw hz 1 (d + 2) d
  have h₀ : |(0 : ℝ)| ≤ η := by simpa only [abs_zero] using hη
  have h₃ := H₃ D η hη (hε'.trans (min_le_right _ _)) 0 w z h₀ hw hz false 1 (d + 2) d
  have hm₃ : memory (3 / 4) (d + 1) 0 ≤ memory (1 / 2) (d + 1) 0 := by
    unfold memory
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [Nat.cast_nonneg (α := ℝ) (d + 1 - 0)]
  have hm₂ : memory (3 / 4) (d + 1) 1 ≤ 2 * memory (1 / 2) (d + 1) 0 := by
    unfold memory
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (2 : ℝ) ^ (1 + (-(1 / 2 : ℝ)) * (↑d + 1)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [Nat.cast_nonneg (α := ℝ) d]
      _ = _ := by rw [Real.rpow_add (by norm_num : 0 < (2 : ℝ)), Real.rpow_one]
  have hS₂ (ω i : Fin 2) : ‖N.slope ω i - M.slope ω i‖ ≤
      2 * A₂ * η * memory (1 / 2) (d + 1) 0 := by
    rw [norm_sub_rev]
    exact (h₂.1 ω i).trans ((mul_le_mul_of_nonneg_left hm₂ (by positivity)).trans_eq (by ring))
  have hQ₂' : ‖N.quartic - M.quartic‖ ≤ 2 * Q₂ * η ^ 2 * memory (1 / 2) (d + 1) 0 := by
    rw [norm_sub_rev]
    exact h₂.2.trans ((mul_le_mul_of_nonneg_left hm₂ (by positivity)).trans_eq (by ring))
  refine ⟨fun ω i => ?_, ?_⟩
  · exact (foldedPhased_error_add
      ((h₃.1 ω i).trans (mul_le_mul_of_nonneg_left hm₃ (by positivity))) (hS₂ ω i)
      (h₁.1 ω i)).trans_eq (by ring)
  · exact (foldedPhased_error_add
      (h₃.2.trans (mul_le_mul_of_nonneg_left hm₃ (by positivity))) hQ₂' h₁.2).trans_eq (by ring)

/-- The phase-compatible folded schedule bounds the actual printed jets.
For the scalar, the physical horizontal derivative pulls back to the
sum of both cell slopes. The quartic conversion is per physical site. -/
theorem printedFixedRatioFoldedPhased_jets_of_step_uniform (E : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (η : ℝ) (j : ℕ),
        0 ≤ η → η ≤ ε → |a| ≤ η → w 0 = bareCoordinate a → z 0 = 0 →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
        ∀ (V : Action (j + 2)) (ell Z : ℝ),
          Functional.Step a (j + 1) (fun i => (w i, z i)) V →
          Jets (j + 2) V ell Z →
          let T := (printedFixedRatioFoldedProjectionCut D 0 w z false 1 (j + 2) (j + 2)).rawReadout
            D (fun k => 1 + (z k : ℂ)) j
          ‖(T.slope 0 0 + T.slope 0 1) / (2 * Complex.I) - (Z : ℂ)‖ ≤
            A * η * memory (1 / 2) (j + 1) 0 ∧
          ‖T.quartic / 2 - (ell : ℂ) / 4‖ ≤ Q * η ^ 2 * memory (1 / 2) (j + 1) 0 := by
  obtain ⟨ε₁, κ, b, hε₁, hκ, hb, H₁⟩ := printedFixedRatioSchedule_rawOutput_of_step_uniform E
  obtain ⟨ε₂, A, Q, hε₂, hA, hQ, H₂⟩ := printedFixedRatioFoldedPhased_rawReadout_comparison_uniform E
  refine ⟨min ε₁ ε₂, A, Q / 2, lt_min hε₁ hε₂, hA, half_pos hQ, ?_⟩
  intro D a w z η j hη hε ha hw₀ hz₀ hw hz V ell Z hstep hjets T
  let S := printedFixedRatioSchedule D a w z
  let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
  let P := S.rawReadout D ζ j
  let K := JetKernel.tsum ((S.input ζ j).contract (S.pair (j + 1))).term
  let s := infraredScale E (j + 2)
  have hs : 0 < s := div_pos E.dStar.property (by positivity)
  obtain ⟨hK, hp⟩ := H₁ D a w z η j hη (hε.trans (min_le_left _ _)) ha hw₀ hz₀ hw hz V hstep
  have hscalar : (P.slope 0 0 + P.slope 0 1) / (2 * Complex.I) = (Z : ℂ) :=
    printedScalar_eq_cellReadout_of_chargeForm D hstep K hκ (zero_lt_one.trans_le hb) hs hK (hp 0) hjets
  have hquartic : P.quartic / 2 = (ell : ℂ) / 4 :=
    printedQuartic_eq_cellReadout_of_chargeForm D hstep K hκ.le (zero_lt_one.trans_le hb) hs hK (hp 1) hjets
  obtain ⟨hS, hQ'⟩ := H₂ D η hη (hε.trans (min_le_right _ _)) a w z ha hw hz j
  constructor
  · rw [← hscalar, ← sub_div, show T.slope 0 0 + T.slope 0 1 - (P.slope 0 0 + P.slope 0 1) =
        (T.slope 0 0 - P.slope 0 0) + (T.slope 0 1 - P.slope 0 1) by ring,
      norm_div, norm_mul, Complex.norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (hS 0 0) (hS 0 1)))
      (by norm_num)).trans_eq (by ring)
  · rw [← hquartic, ← sub_div, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (div_le_div_of_nonneg_right hQ' (by norm_num)).trans_eq (by ring)

end TiltedIsing.Impl.Reference.GMT17Printed
