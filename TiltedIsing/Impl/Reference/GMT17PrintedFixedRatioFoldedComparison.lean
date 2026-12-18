-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjectionUniform
import Mathlib.Tactic

/-! # Fixed-ratio comparison along the folded replacement schedules -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Center the fresh quartic, replace the positive lines with their
residual cofactors, remove the printed product-top seed, and change the
projection and inherited quartic subtraction. The successive schedules
give separate scalar and raw-quartic estimates at the positive observation
shell `d + 1`, on every auxiliary receiver datum and its resizes. -/
theorem printedFixedRatioFolded_rawReadout_comparison_uniform (E : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (D : InfraredShellData) (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
        ∀ d : ℕ,
          let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
          let P := (printedFixedRatioSchedule D a w z).rawReadout D ζ d
          let T := (printedFixedRatioFoldedProjectionCut D 0 w z true (d + 2) (d + 2) (d + 2)).rawReadout D ζ d
          (∀ ω i, ‖T.slope ω i - P.slope ω i‖ ≤ A * η * memory (1 / 2) (d + 1) 0) ∧
            ‖T.quartic - P.quartic‖ ≤ Q * η ^ 2 * memory (1 / 2) (d + 1) 0 := by
  obtain ⟨ε₁, A₁, Q₁, hε₁, hA₁, hQ₁, H₁⟩ :=
    printedFixedRatioFoldedLineFreshUpper_rawReadout_comparison_uniform E
  obtain ⟨ε₂, A₂, Q₂, hε₂, hA₂, hQ₂, H₂⟩ :=
    printedFixedRatioFoldedProjection_rawReadout_comparison_uniform E
  refine ⟨min ε₁ ε₂, 2 * A₁ + A₂, 2 * Q₁ + Q₂, lt_min hε₁ hε₂, by positivity, by positivity, ?_⟩
  intro D η hη hε a w z ha hw hz d ζ P T
  let M := (printedFixedRatioFoldedLineCut D 0 w z (d + 2) (d + 2)).rawReadout D ζ d
  have h₁ := H₁ D η hη (hε.trans (min_le_left _ _)) a w z ha hw hz d
  have h0 : |(0 : ℝ)| ≤ η := by simpa only [abs_zero] using hη
  have h₂ := H₂ D η hη (hε.trans (min_le_right _ _)) 0 w z h0 hw hz true (d + 2) (d + 2) d
  have hMem : memory (3 / 4) (d + 1) 0 ≤ memory (1 / 2) (d + 1) 0 := by
    unfold memory
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [Nat.cast_nonneg (α := ℝ) (d + 1 - 0)]
  have hShift : memory (1 / 2) d 0 ≤ 2 * memory (1 / 2) (d + 1) 0 := by
    unfold memory
    simp only [Nat.sub_zero, Nat.cast_add, Nat.cast_one]
    rw [show -(1 / 2 : ℝ) * ↑d = -(1 / 2 : ℝ) * (↑d + 1) + 1 / 2 by ring,
      Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
    have h : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) (by norm_num : (1 / 2 : ℝ) ≤ 1))
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_comm _ _)
  have hSlope (ω i : Fin 2) : ‖M.slope ω i - P.slope ω i‖ ≤
      2 * A₁ * η * memory (1 / 2) (d + 1) 0 :=
    (h₁.1 ω i).trans ((mul_le_mul_of_nonneg_left hShift (by positivity : 0 ≤ A₁ * η)).trans_eq (by ring))
  have hQuartic : ‖M.quartic - P.quartic‖ ≤
      2 * Q₁ * η ^ 2 * memory (1 / 2) (d + 1) 0 :=
    h₁.2.trans ((mul_le_mul_of_nonneg_left hShift (by positivity : 0 ≤ Q₁ * η ^ 2)).trans_eq (by ring))
  constructor
  · intro ω i
    calc
      _ ≤ ‖T.slope ω i - M.slope ω i‖ + ‖M.slope ω i - P.slope ω i‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ A₂ * η * memory (1 / 2) (d + 1) 0 + 2 * A₁ * η * memory (1 / 2) (d + 1) 0 :=
        add_le_add ((h₂.1 ω i).trans (mul_le_mul_of_nonneg_left hMem (by positivity))) (hSlope ω i)
      _ = _ := by ring
  · calc
      _ ≤ ‖T.quartic - M.quartic‖ + ‖M.quartic - P.quartic‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Q₂ * η ^ 2 * memory (1 / 2) (d + 1) 0 + 2 * Q₁ * η ^ 2 * memory (1 / 2) (d + 1) 0 :=
        add_le_add (h₂.2.trans (mul_le_mul_of_nonneg_left hMem (by positivity))) hQuartic
      _ = _ := by ring

/-- The folded comparison in two-start scalar units and per-site
raw-quartic units. The quartic is read before its outgoing field division. -/
theorem printedFixedRatioFolded_scalarQuartic_comparison_uniform (E : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (D : InfraredShellData) (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
        ∀ d : ℕ,
          let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
          let P := (printedFixedRatioSchedule D a w z).rawReadout D ζ d
          let T := (printedFixedRatioFoldedProjectionCut D 0 w z true (d + 2) (d + 2) (d + 2)).rawReadout D ζ d
          let u := (chartTwoStartUnitCandidate D).unitJet 0 0
          ‖T.slope 0 0 / u - P.slope 0 0 / u‖ ≤ A * η * memory (1 / 2) (d + 1) 0 ∧
            ‖T.quartic / 2 - P.quartic / 2‖ ≤ Q * η ^ 2 * memory (1 / 2) (d + 1) 0 := by
  obtain ⟨ε, A, Q, hε, hA, hQ, H⟩ := printedFixedRatioFolded_rawReadout_comparison_uniform E
  let u : ℂ := 2 * chartCellUnit 0 0
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (mul_ne_zero (by norm_num) chartCellUnit_ne)
  refine ⟨ε, A / ‖u‖, Q / 2, hε, div_pos hA hu, half_pos hQ, ?_⟩
  intro D η hη hηε a w z ha hw hz d ζ P T v
  obtain ⟨hS, hQ⟩ := H D η hη hηε a w z ha hw hz d
  change ‖T.slope 0 0 / u - P.slope 0 0 / u‖ ≤ A / ‖u‖ * η * _ ∧
    ‖T.quartic / 2 - P.quartic / 2‖ ≤ Q / 2 * η ^ 2 * _
  constructor
  · rw [← sub_div, norm_div]
    exact (div_le_div_of_nonneg_right (hS 0 0) hu.le).trans_eq (by ring)
  · rw [← sub_div, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (div_le_div_of_nonneg_right hQ (by norm_num)).trans_eq (by ring)

end TiltedIsing.Impl.Reference.GMT17Printed
